# Lean 构建缓存

CI 在 Linux x86-64 和 ARM64 上为指定提交和 Lean 工具链分别生成 `lean` 和 `full` 两类缓存。
下载、校验及恢复使用 Python 3.11 或以上的标准库，无须安装额外 Python 包。

## 缓存内容

| 类型 | 内容 | 适用场景 |
| --- | --- | --- |
| `lean`（默认） | 全部模块的 `.olean`、`.ilean`、C/LLVM 文件和 Lake 记录，以及检索层所需的导出对象文件和共享库 | 编辑器、阅读证明、继续形式化开发 |
| `full` | `lean` 的内容，加全库的原生对象文件、静态库和共享库 | 原生链接及完整开发环境 |

两个类型都包含本项目的 `LICENSE` 和 `NOTICE`，以及 `share/YesMetaZFC/third-party/lean4/`
下的工具链 `LICENSE`、`LICENSES`，保留相应第三方组件的许可说明。
不包含 Lean 工具链本体、Git 历史或研究资料。
完整包使用 Lake 默认的 `YesMetaZFC-<target>.tar.gz` 名称；轻量包增加 `-lean` 后缀。

| 平台 | CI 构建环境 | Lean 目标 |
| --- | --- | --- |
| Linux x86-64 | Ubuntu 22.04 | `x86_64-unknown-linux-gnu` |
| Linux ARM64 | Ubuntu 22.04 ARM | `aarch64-unknown-linux-gnu` |

缓存文件名包含 `lean --version` 报告的完整目标串。下载和恢复要求目标串及 Lean 版本匹配。
原生库还需要兼容的系统运行库。

## 一条命令获取

安装 Git、Python 3.11+ 和 Lean 工具链管理器 elan，克隆仓库并切换到需要的提交后运行：

```bash
python scripts/lean_cache.py get
```

需要扫描程序、静态库和共享库时：

```bash
python scripts/lean_cache.py get --kind full
```

如果系统的 Python 命令名为 `python3`，将示例中的 `python` 替换为 `python3`。
首次调用 Lean 时，elan 按 `lean-toolchain` 安装工具链；缓存不替代这一步。
应在开始修改 Lean 源码或 Lake 配置之前取缓存。

脚本按照当前 Git 提交访问公开 Release `cache-<完整提交 SHA>`，不需要 GitHub 登录。
它先核对源码指纹、Lean 完整版本、目标平台与清单格式，再下载归档并验证 SHA-256。
解包在工作区内的临时目录完成，随后替换 `.lake/build`，以 `lake --no-build` 核对全部
相应目标均已就绪；核对失败会恢复原有构建目录。该检查确认无需重编译，不是重新验证所有证明。

如果当前提交和架构的缓存尚未发布，下载命令会报告缺失。
可以等待对应的 [Lean CI](https://github.com/lanxinge/YesMetaZFC/actions/workflows/lean_action_ci.yml)
完成，或运行普通 `lake build` 从源码构建。分支和 PR 的成功构建包也可在对应 Actions 页面下载。

## 离线恢复

从同一次构建下载所需 `.tar.gz` 和同名 `.tar.gz.json`，放在同一目录，再运行：

```bash
python scripts/lean_cache.py restore --kind lean /path/to/YesMetaZFC-<target>-lean.tar.gz
python scripts/lean_cache.py restore --kind full /path/to/YesMetaZFC-<target>.tar.gz
```

源码仍须与清单一致。恢复后使用 `lake --no-build build YesMetaZFC:static YesMetaZFC:shared`
检查完整包中的原生库。

`lakefile.toml` 已配置 `releaseRepo` 和 `preferReleaseBuild`。其他项目将本库作为依赖时，
如果对应提交的缓存标签在本地可见，Lake 可以按其原生 Release 机制获取完整包；例如依赖
`cache-<完整提交 SHA>` 标签。仓库根项目的显式下载仍使用上面的 `get` 命令。

预编译对象和共享库的路径由 Lake 查询。两类缓存都包含 `ProofSearch` 的导出对象和链接结果。
批量前端仅在本地显式选择 `--reuse` 时构建，不随数学库缓存分发。

## CI 与长期存放

`.github/workflows/lean_action_ci.yml` 在推送、PR 和手动运行时构建 Linux x86-64 和 ARM64。

1. 检查缓存脚本，按 Linux 架构、工具链和 Lake 配置恢复 Actions 增量缓存。
2. 使用 `lake --wfail build` 构建全部独立模块的对象文件及原生静态库和共享库。
   Lake 在构建对象时一并检查 Lean 源码，脚本按系统命令行长度合并目标，使它们共享依赖图。
3. 立即保存成功构建的增量缓存；缓存服务故障不影响后续真实打包和恢复验证。
4. 生成两类归档和 JSON 清单，分别实际恢复，并通过 `--no-build` 检查。
5. 上传保留 30 天的 Actions 下载包。
6. 原仓库 `main` 的两种 Linux 架构均通过后，将四个归档、对应清单及 `SHA256SUMS` 发布到同一
   `cache-<提交 SHA>` Release。上传先在草稿中完成，成功后公开；已经公开的同名快照不覆盖。

CI 增量缓存可能被 GitHub 淘汰，Actions 下载包有保留期限。公开 Release 是长期下载入口，
不会因为 Actions 包到期而自动过期。当前配置不会自动清理历史缓存 Release。
只有主分支的发布任务拥有 `contents: write` 权限，PR 构建不会发布缓存。

同一分支的新提交会取消旧运行，修复提交无需排队等待过时配置。
每个 Linux 构建任务的 180 分钟时限涵盖编译、打包和恢复。
Lean 源码直接决定构建范围；旧的静态模块清单、公理白名单及配套审计测试已移除。
缓存读写测试只验证构建工具自身的行为，数学证明由正常 Lean 内核构建检查。

新配置需要提交并推送后才会在 GitHub 生效；本地构建不会自动启动远端工作流。

## 本地构建与制作缓存

```bash
# 全部独立模块，与原 check-all.sh 的默认范围一致。
python scripts/lean_cache.py build

# 加上静态库和共享库。
python scripts/lean_cache.py build --native

# 在干净源码上生成可发布的归档；默认输出到 tmp/lean-cache。
python scripts/lean_cache.py pack --kind lean
python scripts/lean_cache.py pack --kind full
```

`bash scripts/check-all.sh` 仍是全源检查入口，调用同一实现；支持
`--native` 和 `--no-build`。默认 `LEAN_NUM_THREADS=4`，可以显式覆盖。

在未提交的开发副本中试验本地打包，可额外传入 `--allow-dirty`。这样的包会标记源码未提交，
可以在相同源码副本中离线恢复，但公开下载和 CI 发布均拒绝它。打包期间若源码变化，同样失败。

脚本测试：`python -m unittest discover -s scripts/tests -v`。测试覆盖版本错配、归档损坏、
路径越界、特殊文件、恢复失败回滚以及两个 Linux 架构的发布集合完整性。
