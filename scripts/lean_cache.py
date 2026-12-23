#!/usr/bin/env python3
"""构建、打包和恢复与当前源码及工具链精确匹配的 Lean 缓存。仅使用 Python 标准库。"""

from __future__ import annotations

import argparse
from collections.abc import Iterator
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import urllib.error
import urllib.request


ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "lanxinge/YesMetaZFC"
FORMAT = 1
NATIVE_TARGETS = ["YesMetaZFC:static", "YesMetaZFC:shared"]
SOURCE_CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]


def run(root: Path, *args: str, capture: bool = False) -> str:
    result = subprocess.run(
        args, cwd=root, check=True, text=True, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None,
        env={**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4")},
    )
    return result.stdout.strip() if capture else ""


def sources(root: Path) -> list[Path]:
    modules = sorted((root / "YesMetaZFC").rglob("*.lean"),
                     key=lambda p: p.relative_to(root).as_posix())
    return [root / "YesMetaZFC.lean", *modules]


def build_all(root: Path, kind: str, *, no_build: bool = False,
              reuse: bool = False, scope: str | None = None) -> None:
    targets = ["+" + p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
               for p in sources(root)]
    if scope:
        prefix = "+" + scope
        targets = [m for m in targets if m == prefix or m.startswith(prefix + ".")]
        if not targets:
            raise ValueError(f"找不到模块或子模块：{scope}")
    options = ["--wfail", *(["--no-build"] if no_build else []), "build"]
    print(f"{'验证缓存' if no_build else '构建'}：{len(targets)} 个 Lean 模块", flush=True)
    # 对象目标已经依赖本模块的 leanArts；静态库和共享库仍使用原来的库入口。
    if kind == "full":
        targets = [*([] if scope else NATIVE_TARGETS), *(f"{m}:o" for m in targets)]
    if reuse:
        if no_build:
            raise ValueError("只读检查不应启动批量编译器")
        if __package__:
            from .lean_reuse import run_batch
        else:
            from lean_reuse import run_batch
        run(root, "lake", "--dir=tools/LeanBatch", "--wfail", "build")
        run_batch(root, targets)
        return
    # 同一 Lake 进程共享依赖图。Windows 为 elan 转发后的命令留出空间；
    # Unix 的 ARG_MAX 则由参数和环境共同占用。
    if os.name == "nt":
        budget = 30_000
        overhead = 3  # 分隔符及可能的双引号
    else:
        env_size = sum(len(k) + len(v) + 10 for k, v in os.environb.items())
        budget = os.sysconf("SC_ARG_MAX") - env_size - 8192
        overhead = 9  # 终止符和参数指针
    batch = []
    size = 0
    for target in targets:
        # UTF-8 字节数也是 Windows 命令行所需 UTF-16 单元数的上界。
        cost = len(os.fsencode(target)) + overhead
        if batch and size + cost > budget:
            run(root, "lake", *options, *batch)
            batch, size = [], 0
        batch.append(target)
        size += cost
    run(root, "lake", *options, *batch)


def identity(root: Path) -> dict:
    version = run(root, "lean", "--version", capture=True)
    # Darwin 的目标串可能包含系统版本，例如 arm64-apple-darwin24.6.0。
    match = re.search(r"\(version [^,]+, ([\w.-]+), commit ", version)
    if not match:
        raise ValueError(f"无法识别 Lean 平台：{version}")
    revision = run(root, "git", "rev-parse", "HEAD", capture=True)
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("无法识别当前 Git 提交")
    fingerprint = hashlib.sha256()
    for path in [*(root / name for name in SOURCE_CONFIG), *sources(root)]:
        # 同一文本在 Git 的 LF/CRLF 转换后具有相同源码指纹。
        fingerprint.update(path.relative_to(root).as_posix().encode() + b"\0")
        fingerprint.update(hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).digest())
    return {
        "format": FORMAT, "revision": revision, "target": match[1],
        "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lean_version": version, "source_sha256": fingerprint.hexdigest(),
    }


def archive_name(info: dict, kind: str) -> str:
    # 完整包遵循 Lake 的默认 buildArchive 命名，可直接由 Lake 下载和 unpack。
    suffix = "-lean" if kind == "lean" else ""
    return f"YesMetaZFC-{info['target']}{suffix}.tar.gz"


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def confined(path: Path, root: Path) -> Path:
    resolved = path.resolve()
    base = root.resolve()
    if not resolved.is_relative_to(base) or resolved == base:
        raise ValueError(f"路径超出工作区：{path}")
    return resolved


def refresh_libs(root: Path) -> None:
    """只刷新 ProofSearch 的精确模块清单，避免把同目录下的下游证明并入共享库。"""
    roots = ["YesMetaZFC.Tactic.Core", "YesMetaZFC.Tactic.Chase"]
    output = run(root, "lake", "--wfail", "--json", "query",
                 *(f"+{n}:transImports" for n in roots), capture=True)
    deps = [json.loads(line) for line in output.splitlines()]
    modules = sorted(set(roots).union(*deps))
    if len(deps) != len(roots) or any(not m.startswith("YesMetaZFC.Tactic.") for m in modules):
        raise ValueError("检索层依赖发生变化，请检查 Core 和 Chase 的导入边界")
    path = root / "lakefile.toml"
    text = path.read_text(encoding="utf-8")
    start = text.index("globs = [\n", text.index('name = "ProofSearch"')) + len("globs = [\n")
    end = text.index("\n]", start)
    updated = text[:start] + "\n".join(f'  "{m}",' for m in modules) + text[end:]
    if updated != text:
        path.write_text(updated, encoding="utf-8", newline="\n")
    print(f"ProofSearch：{len(modules)} 个模块")


def precompiled_files(root: Path, build: Path) -> set[PurePosixPath]:
    """由 Lake 确定预编译库的对象、库内导入的插件和跨库导入的共享库。"""
    config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))

    def query(*targets: str) -> list:
        output = run(root, "lake", "--no-build", "--json", "query", *targets, capture=True)
        return [json.loads(line) for line in output.splitlines()]

    files = set()
    for lib in config.get("lean_lib", []):
        per_module = lib.get("precompileModules", False)
        if not (per_module or lib.get("precompileLibrary", False)):
            continue
        name = lib["name"]
        # 库级预编译只在跨库导入时加载整库。本层内部不依赖逐模块动态库。
        roots = lib.get("roots", [name]) if per_module else []
        modules, *imports = query(f"{name}:modules", *(f"+{m}:precompileImports" for m in roots))
        plugins = set(modules) & {m for group in imports for m in group}
        for file in query(f"{name}:shared", *(f"+{m}:o.export" for m in modules),
                          *(f"+{m}:dynlib" for m in sorted(plugins))):
            path = (root / file).relative_to(build).as_posix()
            files.update(PurePosixPath(path + ext) for ext in ("", ".hash", ".trace"))
    return files


def selected(path: PurePosixPath, kind: str) -> bool:
    if kind == "full":
        return path.parts[0] in {"lib", "ir", "bin", "share"}
    if path.parts[:2] in {("lib", "lean"), ("share", "YesMetaZFC")}:
        return True
    # Lake 的默认 leanArts 还需要生成的 C/LLVM 文件及其记录，不能只分发 olean。
    return path.parts[0] == "ir" and path.name.endswith(
        (".c", ".c.hash", ".bc", ".bc.hash", ".setup.json")
    )


def pack_cache(root: Path, output: Path, kind: str, *, allow_dirty: bool = False) -> Path:
    info = identity(root)
    changed = run(root, "git", "-c", "core.safecrlf=false", "status", "--porcelain", "--untracked-files=all", "--",
                  *SOURCE_CONFIG, "YesMetaZFC.lean", "YesMetaZFC", capture=True)
    if changed and not allow_dirty:
        raise ValueError("构建源码尚未提交；本地试验可使用 --allow-dirty，CI 发布必须使用干净源码")
    build_all(root, kind, no_build=True)
    build = confined(root / ".lake/build", root)
    notices = confined(build / "share/YesMetaZFC", root)
    notices.mkdir(parents=True, exist_ok=True)
    for name in ("LICENSE", "NOTICE"):
        shutil.copyfile(root / name, notices / name)
    # 原生工具链接 Lean 的运行库，随包保留发行工具链附带的第三方许可。
    toolchain = Path(run(root, "lean", "--print-prefix", capture=True))
    third_party = notices / "third-party/lean4"
    third_party.mkdir(parents=True, exist_ok=True)
    for name in ("LICENSE", "LICENSES"):
        if not (toolchain / name).is_file():
            raise ValueError(f"工具链缺少随附许可文件：{toolchain / name}")
        shutil.copyfile(toolchain / name, third_party / name)
    output = output.resolve()
    if output.is_relative_to(build):
        raise ValueError("压缩包不能输出到被打包的构建目录内")
    output.mkdir(parents=True, exist_ok=True)
    archive = output / archive_name(info, kind)
    active = {p.relative_to(root).with_suffix("").as_posix() for p in sources(root)}
    native = precompiled_files(root, build)
    paths = []
    for path in sorted(build.rglob("*")):
        relative = PurePosixPath(path.relative_to(build).as_posix())
        if not path.is_file():
            continue
        # 模块插件的文件名由 Lake 编码，不能按源码路径过滤。
        if relative in native:
            paths.append(path)
            continue
        if not selected(relative, kind):
            continue
        # 增量目录可能残留已删除或迁移的模块，公开包只保留当前模块的产物。
        parts = relative.parts
        module = PurePosixPath(*parts[2:]) if parts[:2] == ("lib", "lean") else (
            PurePosixPath(*parts[1:]) if parts[0] == "ir" else None)
        if module and module.with_name(module.name.split(".", 1)[0]).as_posix() not in active:
            continue
        paths.append(path)
    print(f"打包 {kind}：{len(paths)} 个文件 → {archive}", flush=True)
    # 先在新目录完成归档与清单，失败不覆盖之前成功生成的缓存。
    with tempfile.TemporaryDirectory(prefix=".cache-pack-", dir=output) as temporary:
        stage = confined(Path(temporary), output)
        pending = stage / archive.name
        # 将 Lake 链接到全局缓存的产物物化成普通文件，不分发链接。
        with tarfile.open(pending, "w:gz", compresslevel=6, dereference=True) as bundle:
            for path in paths:
                bundle.add(path, arcname=path.relative_to(build).as_posix(), recursive=False)
            unpacked_bytes = sum(member.size for member in bundle.getmembers())
        if identity(root) != info:
            raise ValueError("打包期间源码或工具链发生变化，不能发布此压缩包")
        if pending.stat().st_size >= 2 * 1024**3:
            raise ValueError("压缩包超过 GitHub 单个 Release 资产的 2 GiB 限制")
        metadata = {
            **info, "kind": kind, "dirty": bool(changed), "archive": archive.name,
            "sha256": sha256(pending), "bytes": pending.stat().st_size,
            "files": len(paths), "unpacked_bytes": unpacked_bytes,
        }
        manifest = stage / (archive.name + ".json")
        manifest.write_text(json.dumps(metadata, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        os.replace(pending, archive)
        os.replace(manifest, Path(str(archive) + ".json"))
    print(f"SHA-256：{metadata['sha256']}", flush=True)
    return archive


def validate_metadata(info: dict, metadata: dict, kind: str) -> None:
    if not isinstance(metadata, dict):
        raise ValueError("缓存清单必须是 JSON 对象")
    for key, expected in {**info, "kind": kind, "archive": archive_name(info, kind)}.items():
        if metadata.get(key) != expected:
            raise ValueError(f"缓存不匹配：{key}，需要 {expected!r}，收到 {metadata.get(key)!r}")
    for key in ("bytes", "files", "unpacked_bytes"):
        if type(metadata.get(key)) is not int or metadata[key] <= 0:
            raise ValueError(f"缓存清单字段无效：{key}")
    if not re.fullmatch(r"[0-9a-f]{64}", str(metadata.get("sha256", ""))):
        raise ValueError("缓存清单缺少有效 SHA-256")
    if type(metadata.get("dirty")) is not bool:
        raise ValueError("缓存清单缺少源码状态")


def precompiled_path(path: PurePosixPath) -> bool:
    # 恢复前尚无可查询的构建目录，仅允许原生目标及其 Lake 记录。
    file = path.with_suffix("") if path.suffix in {".hash", ".trace"} else path
    return (file.parts[0] == "ir" and file.name.endswith((".c.o.export", ".bc.o"))
            or file.parent == PurePosixPath("lib") and file.suffix in {".so", ".dylib", ".dll"})


def safe_members(bundle: tarfile.TarFile, kind: str) -> Iterator[tarfile.TarInfo]:
    names: set[str] = set()
    for member in bundle:
        path = PurePosixPath(member.name)
        if (path.is_absolute() or ".." in path.parts or ":" in member.name
                or "\\" in member.name or not path.parts
                or not (selected(path, kind) or precompiled_path(path)) or not member.isfile()):
            raise ValueError(f"缓存包含不允许的路径或文件类型：{member.name}")
        name = path.as_posix().casefold() if os.name == "nt" else path.as_posix()
        if name in names:
            raise ValueError(f"缓存包含重复路径：{member.name}")
        names.add(name)
        yield member


def restore_cache(root: Path, archive: Path, metadata: dict, kind: str) -> None:
    validate_metadata(identity(root), metadata, kind)
    if archive.stat().st_size != metadata["bytes"] or sha256(archive) != metadata["sha256"]:
        raise ValueError("缓存文件大小或 SHA-256 校验失败")
    lake = confined(root / ".lake", root)
    lake.mkdir(exist_ok=True)
    build = confined(lake / "build", root)
    if (lake / "build").is_symlink():
        raise ValueError("构建目录是符号链接，不能替换")
    # 按 tar 顺序校验并解到独立目录，避免为枚举成员额外解压一遍 gzip。
    with tempfile.TemporaryDirectory(prefix="cache-restore-", dir=lake) as temporary:
        stage = confined(Path(temporary), root)
        incoming, backup = stage / "incoming", stage / "previous"
        incoming.mkdir()
        files = unpacked_bytes = 0
        directories: set[Path] = set()
        with tarfile.open(archive, "r:gz") as bundle:
            for member in safe_members(bundle, kind):
                files += 1
                unpacked_bytes += member.size
                if files > metadata["files"] or unpacked_bytes > metadata["unpacked_bytes"]:
                    raise ValueError("缓存文件清单与归档内容不一致")
                path = confined(incoming / member.name, incoming)
                parent = path.parent
                if parent not in directories:
                    parent.mkdir(parents=True, exist_ok=True)
                    directories.add(parent)
                with bundle.extractfile(member) as source, path.open("wb") as destination:
                    shutil.copyfileobj(source, destination)
                path.chmod(member.mode & 0o777)
                os.utime(path, (member.mtime, member.mtime))
        if (files, unpacked_bytes) != (metadata["files"], metadata["unpacked_bytes"]):
            raise ValueError("缓存文件清单与归档内容不一致")
        existed = build.exists()
        if existed:
            os.replace(confined(build, root), confined(backup, root))
        try:
            os.replace(confined(incoming, root), confined(build, root))
            build_all(root, kind, no_build=True)
        except BaseException:
            if build.exists():
                os.replace(confined(build, root), confined(stage / "rejected", root))
            if existed:
                os.replace(confined(backup, root), confined(build, root))
            raise
    print(f"已恢复 {kind} 缓存；全部对应目标均通过 --no-build 验证", flush=True)


def download(url: str, destination: Path) -> None:
    request = urllib.request.Request(url, headers={"User-Agent": "YesMetaZFC-cache/1"})
    with urllib.request.urlopen(request, timeout=60) as response, destination.open("wb") as out:
        shutil.copyfileobj(response, out)


def get_cache(root: Path, kind: str, repository: str) -> None:
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repository):
        raise ValueError("仓库名必须是 owner/name")
    info = identity(root)
    name = archive_name(info, kind)
    url = f"https://github.com/{repository}/releases/download/cache-{info['revision']}/{name}"
    lake = confined(root / ".lake", root)
    lake.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cache-download-", dir=lake) as temporary:
        stage = confined(Path(temporary), root)
        manifest = stage / (name + ".json")
        try:
            download(url + ".json", manifest)
        except urllib.error.HTTPError as error:
            if error.code == 404:
                raise ValueError(f"此提交/平台的 {kind} 缓存尚未发布：{url}") from error
            raise
        metadata = json.loads(manifest.read_text(encoding="utf-8"))
        validate_metadata(info, metadata, kind)
        if metadata["dirty"]:
            raise ValueError("公开缓存不能来自未提交的源码")
        print(f"下载 {name}（{metadata['bytes'] / 1024**2:.1f} MiB）", flush=True)
        archive = stage / name
        download(url, archive)
        restore_cache(root, archive, metadata, kind)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="项目根目录")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("info", help="显示当前缓存标识")
    commands.add_parser("refresh-libs", help="根据当前导入刷新检索层共享库")
    build = commands.add_parser("build", help="检查全部独立模块")
    build.add_argument("--native", action="store_true", help="编译原生对象，全源时另构建静态库与共享库")
    build.add_argument("--scope", metavar="MODULE", help="只选择此模块及同一名称前缀下的子模块")
    mode = build.add_mutually_exclusive_group()
    mode.add_argument("--reuse", action="store_true", help="在同一轮 Lake 构建内复用有序导入前缀")
    mode.add_argument("--no-build", action="store_true", help="只验证目标已存在，不允许重编译")
    for command in ("pack", "get", "restore"):
        subparser = commands.add_parser(command)
        subparser.add_argument("--kind", choices=("lean", "full"), default="lean")
        if command == "pack":
            subparser.add_argument("--output", type=Path, help="默认输出到项目的 tmp/lean-cache")
            subparser.add_argument("--allow-dirty", action="store_true", help="仅供本地缓存试验")
        elif command == "get":
            subparser.add_argument("--repo", default=REPOSITORY)
        else:
            subparser.add_argument("archive", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.command == "info":
        print(json.dumps(identity(root), ensure_ascii=False, indent=2))
    elif args.command == "refresh-libs":
        refresh_libs(root)
    elif args.command == "build":
        kind = "full" if args.native else "lean"
        build_all(root, kind, no_build=args.no_build, reuse=args.reuse, scope=args.scope)
    elif args.command == "pack":
        pack_cache(root, args.output or root / "tmp/lean-cache", args.kind, allow_dirty=args.allow_dirty)
    elif args.command == "get":
        get_cache(root, args.kind, args.repo)
    else:
        manifest = Path(str(args.archive) + ".json")
        metadata = json.loads(manifest.read_text(encoding="utf-8"))
        restore_cache(root, args.archive.resolve(), metadata, args.kind)


if __name__ == "__main__":
    if sys.version_info < (3, 11):
        sys.exit("需要 Python 3.11 或以上")
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError, tarfile.TarError) as error:
        print(f"错误：{error}", file=sys.stderr)
        sys.exit(1)
