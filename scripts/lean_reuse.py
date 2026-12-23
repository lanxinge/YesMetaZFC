"""以当前 Lake 构建为边界，在普通数学模块之间复用有序导入前缀。"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from threading import Lock, Timer
import time
import tomllib

# 持久命令与扩展注册留给独立进程。最终顺序仍由批量前端按 .olean 重放。
EFFECT = re.compile(
    r"(?m)^\s*(?:#[A-Za-z]|(?:builtin_)?initialize\b|run_cmd\b|"
    r"(?:local )?(?:elab|macro|syntax|elab_rules|macro_rules)\b)"
)


class Project:
    def __init__(self, root: Path, graph: Path):
        self.root = root
        self.graph = graph
        self.headers = None
        self.graph_lock = Lock()
        config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
        self.native = {m: lib["name"] for lib in config["lean_lib"] if lib.get("precompileLibrary")
                       for m in lib.get("globs", [])}
        self.orders = lru_cache(maxsize=None)(self._order)

    def _order(self, name: str) -> tuple[str, ...]:
        deps = {}
        for n in self.headers[name]:
            if n == "Init":
                continue
            if n.startswith("YesMetaZFC."):
                deps.update(dict.fromkeys(self.orders(n)))
            deps[n] = None
        return tuple(deps)

    def plan(self, src: Path):
        name = ".".join(src.relative_to(self.root).with_suffix("").parts)
        if (not name.startswith("YesMetaZFC.") or name in self.native or
                name == "YesMetaZFC.Tactic" or name.startswith("YesMetaZFC.Tactic.") or
                EFFECT.search(src.read_text(encoding="utf-8-sig"))):
            return None
        if self.headers is None:
            with self.graph_lock:
                if self.headers is None:
                    self.headers = dict(json.loads(self.graph.read_bytes()))
        order = self.orders(name)
        libs = tuple(dict.fromkeys(self.native[m] for m in order if m in self.native))
        syntax = tuple(m for m in order if m.startswith("YesMetaZFC.Tactic.") or not m.startswith("YesMetaZFC."))
        # 标准库入口也要保留在原位置，否则项目模块前的外部导入会被误排到末尾。
        return (libs, syntax), order, self.headers[name]


def common(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))


class Worker:
    def __init__(self, key, order, args, env, root):
        self.key, self.order = key, order
        self.header = None
        self.count = 0
        self.loaded = 0
        self.proc = subprocess.Popen(args, cwd=root, env=env, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def run(self, src, setup, order, target):
        job = dict(file=src, setup=setup, ordered=order, target=str(target))
        self.proc.stdin.write((json.dumps(job) + "\n").encode())
        self.proc.stdin.flush()
        timer = Timer(60, self.proc.kill)
        timer.start()
        try:
            line = self.proc.stdout.readline()
        finally:
            timer.cancel()
        match = re.fullmatch(rb"done (\d+) (\d+)\s*", line)
        if not match:
            raise ValueError(line.decode("utf-8", "replace").strip()[:280])
        self.count += 1
        self.order = order
        self.loaded += int(match[2])
        return int(match[1])

    def close(self):
        try:
            self.proc.stdin.close()
        except BrokenPipeError:
            pass
        try:
            self.proc.wait(timeout=1)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
        self.proc.stdout.close()


class Pool:
    def __init__(self, root, graph, args, env, jobs):
        self.project = Project(root, graph)
        self.args, self.env, self.jobs = args, env, jobs
        self.lock = Lock()
        self.idle = []
        self.active = 0
        self.stats = Counter()

    def take(self, key, order):
        # 锁内只转移槽位所有权。启动和回收进程均可能等待操作系统，放到锁外处理。
        retiring = None
        with self.lock:
            match = max((w for w in self.idle if w.key == key),
                        key=lambda w: common(w.order, order), default=None)
            self.active += 1
            if match is not None:
                self.idle.remove(match)
                return match
            if len(self.idle) + self.active > self.jobs:
                retiring = self.idle.pop(0)
        try:
            if retiring is not None:
                retiring.close()
            return Worker(key, order, self.args, self.env, self.project.root)
        except BaseException:
            with self.lock:
                self.active -= 1
            raise

    def release(self, worker, ok):
        # 结束进程时统一回收压缩区。达到任一上限就不再接收下一份源码。
        reuse = ok and worker.count < 6 and worker.loaded < 2 * 1024**3
        try:
            if not reuse:
                worker.close()
        finally:
            with self.lock:
                self.active -= 1
                if reuse:
                    self.idle.append(worker)

    def serve(self, request):
        worker = None
        outcome = "single"
        try:
            src, setup = request.read_text(encoding="utf-8").split("\n")
            request.unlink()
            plan = self.project.plan(Path(src))
            if plan is not None:
                key, order, header = plan
                worker = self.take(key, order)
                n = worker.run(src, setup, order, request.with_suffix(""))
                outcome = ("exact" if worker.header == header else "prefix") if n else "fresh"
                worker.header = header
        except (OSError, ValueError, RecursionError, KeyError) as e:
            outcome = "retry"
            if os.environ.get("YMZFC_TRACE_REUSE"):
                print(f"独立重试 {src if worker else request}：{e}", flush=True)
        finally:
            ok = outcome in ("fresh", "prefix", "exact")
            if worker:
                self.release(worker, ok)
            tmp = request.with_suffix(".answer")
            tmp.write_bytes(b"ok" if ok else b"single")
            tmp.replace(request.with_suffix(".reply"))
            with self.lock:
                self.stats[outcome] += 1

    def close(self):
        for worker in self.idle:
            worker.close()


def run_batch(root: Path, targets: list[str]) -> None:
    """保留同一 Lake 作业图。所有请求、待交付产物和进程仅存在于这一轮构建中。"""
    jobs = max(1, int(os.environ.get("LEAN_NUM_THREADS", "4")))
    bin_dir = root / "tools/LeanBatch/.lake/build/bin"
    ext = ".exe" if os.name == "nt" else ""
    driver = bin_dir / ("batchBuild" + ext)
    client = bin_dir / ("batchClient" + ext)
    worker = bin_dir / ("batchLean" + ext)
    (root / ".lake").mkdir(exist_ok=True)
    tc = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, encoding="utf-8").strip())
    lean = tc / "bin" / ("lean" + ext)
    with tempfile.TemporaryDirectory(prefix="batch-", dir=root / ".lake") as tmp:
        tmp = Path(tmp)
        queue = tmp / "queue"
        queue.mkdir()
        manifest = tmp / "targets"
        manifest.write_text("\n".join(targets) + "\n", encoding="utf-8")
        env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), YMZFC_LEAN=str(lean), YMZFC_BATCH=str(queue),
                   PATH=str(tc / "bin") + os.pathsep + os.environ["PATH"])
        if os.name != "nt":
            var = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
            paths = [str(tc / "lib/lean"), str(tc / "lib"), str(root / ".lake/build/lib")]
            if env.get(var):
                paths.append(env[var])
            env[var] = os.pathsep.join(paths)
        graph = tmp / "headers.json"
        pool = Pool(root, graph, [worker, tc],
                    dict(env, LEAN_PATH=str(root / ".lake/build/lib/lean")), jobs)
        cmd = [driver, tc, client, manifest, graph]
        with subprocess.Popen(cmd, cwd=root, env=env) as lake:
            try:
                with ThreadPoolExecutor(max_workers=jobs) as executor:
                    pending = set()
                    while lake.poll() is None:
                        for path in queue.glob("*.request"):
                            issued = path.with_suffix(".job")
                            path.rename(issued)
                            pending.add(executor.submit(pool.serve, issued))
                        for f in list(pending):
                            if f.done():
                                f.result()
                                pending.remove(f)
                        time.sleep(0.006)
                    for f in pending:
                        f.result()
            finally:
                pool.close()
                if lake.poll() is None:
                    lake.terminate()
            s = pool.stats
            print(f"首次导入 {s['fresh']}，同头复用 {s['exact']}，跨头复用 {s['prefix']}，"
                  f"独立编译 {s['single']}，回退 {s['retry']}", flush=True)
            if lake.returncode:
                raise subprocess.CalledProcessError(lake.returncode, cmd)
