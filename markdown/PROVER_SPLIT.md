# 轻量证明策略与模块职责边界

主项目的轻量证明自动化统一由 `YesMetaZFC.Tactic` 导出，提供对象逻辑命题演算推导、多变量全称概括闭包、公式自由变量闭合性生成、理论包含搜索以及有限公理基的模型满足性装配。各策略的具体调用方式与参数说明见 [ENGINEERING.md（轻量证明派生）](ENGINEERING.md#轻量证明派生)。

---

## 1. 相关模块职责划分

| 目录或模块路径 | 职责说明 |
| --- | --- |
| [`YesMetaZFC/Tactic.lean`](../YesMetaZFC/Tactic.lean) 及 `YesMetaZFC/Tactic/` | [数学 DSL 与证明策略](../YesMetaZFC/Tactic/README.md) 的统一入口，数学对象保留各领域的命名空间 |
| `YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/` | 对象理论算术化、内部证明轨迹、语法/证明正反射与对角化不动点构造 |
| [`QuineEncoding/Induction.lean`](../YesMetaZFC/Logic/FirstOrder/FormalSystem/QuineEncoding/Induction.lean) | Quotation 语法构造封闭性归纳 |
| [`Logic/FirstOrder/FunctionFreeDelta0.lean`](../YesMetaZFC/Logic/FirstOrder/FunctionFreeDelta0.lean) | 无函数符号的 $\Delta_0$ 公式片段 |
| [`Model/FirstOrder/FormulaBinderSemantics.lean`](../YesMetaZFC/Model/FirstOrder/FormulaBinderSemantics.lean) | 抽象公式联结词与量词 binder 的语义外壳引理 |

- **历史架构拆分说明**：早期实验性的重型通用搜索证明器（含证明搜索调度器、属性注册表、证书回放运行时与独立可执行扫描器）已从主项目中剥离并独立归档，主项目仅保留高确定性、低开销的内核级轻量策略，不保留旧路径的兼容转发层。

---

## 2. 构建与验证边界

- 日常验证使用 `lake --wfail build` 构建默认入口，使用 `python scripts/lean_cache.py build`（或 `--native`）编译并核验仓库中全部独立 Lean 模块。
- 构建、预编译缓存与 CI 完全基于当前仓库源码自包含运行，不依赖已剥离的外部搜索证明器归档。关于 Lean 内核公理与数据构造的边界见 [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md#当前-lean-公理边界)。
