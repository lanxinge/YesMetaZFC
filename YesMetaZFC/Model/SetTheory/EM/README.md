# Ehrenfeucht–Mostowski（EM）项模型、不可分辨集与蓝图商

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md)

本目录（公开汇总入口 [EM.lean](../EM.lean)）在 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 下形式化基于模型内部弱 Skolem 函数的 **Ehrenfeucht–Mostowski（EM）项模型**、由可测基数超滤导出的 **不可分辨序数集（indiscernibles）** 以及**蓝图（blueprint）商模型**。

这套设施同时维护**模型内部的集合项商**（用于在传递工作模型内部执行集合论构造）与**宿主的有限嵌套项商**（用于跨模型的有限项搬运与外部良基性传递），并在 [`SetTheory/Stationary/CountableLimitEM.lean`](../../../SetTheory/Stationary/CountableLimitEM.lean) 中与相对 Jensen 层对接。

---

## 核心设计：无选择的唯一值弱 Skolem 图（`WeakSkolem`）

为了在不依赖外部选择函数的前提下构造确定性的项求值图，本层复用 [`Reflection/WeakSkolem.lean`](../Reflection/WeakSkolem.lean)：
- 对任意内部公式码与参数，若存在**唯一**元素满足该公式，则弱 Skolem 函数取该唯一见证；否则统一返回预设的默认基点常元。
- 由此生成的取值图在纯 $\mathrm{ZF}$ 中存在且唯一，且沿任意完整内部初等嵌入精确保持（[`WeakSkolemTransport.lean`](../Reflection/WeakSkolemTransport.lean)）。

---

## 模块职责与阅读顺序

### 1. 弱 Skolem 项域、有限嵌套项与取值商结构

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Realization.lean](Realization.lean) | 由内部公式池与有限种子参数组成的平坦项域、弱 Skolem 求值图及其模型内部集合商结构。 |
| [TermQuotient.lean](TermQuotient.lean) | 按“求值相等”取等价类商，构造单射商求值图，证明商上隶属关系的双向保持以及内部/外部良基性的传递（`wt_membership_exists_l`）。 |
| [FiniteTerm.lean](FiniteTerm.lean) | 任意深度的有限嵌套项语法、$\mathrm{KP}$ 中的有限值列编码、关系式求值的存在唯一性、有限序数支撑与变量代换。 |
| [FiniteTermTransport.lean](FiniteTermTransport.lean) | 沿一般内部初等映射（无需满射）搬运有限嵌套项的求值结果。 |
| [FiniteQuotient.lean](FiniteQuotient.lean) & [FiniteMap.lean](FiniteMap.lean) | 外部有限嵌套项商结构、最小有限闭包与外部良基性；证明两端求值相等核相同时，语法恒等映射诱导出两个项壳之间的隶属同构双射。 |
| [StandardSkolem.lean](StandardSkolem.lean)、[StandardTerm.lean](StandardTerm.lean)、[ParameterReading.lean](ParameterReading.lean) | 将宿主有限嵌套项直接编译为不含外部求值图的纯源公式，将等号与隶属原子模板对接到内部满足关系 `Mc_truth`。 |

### 2. 公式着色、可测基数不可分辨集与 EM 蓝图（Blueprints）

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [FormulaColoring.lean](FormulaColoring.lean) | 对全体内部公式码、任意内部有限元数及基集参数构造有限序数子集上的真值着色族，并给出索引大小界与完整赋值解释。 |
| [Indiscernibles.lean](Indiscernibles.lean) | 利用可测基数 $\kappa$ 上 $\kappa$-完备非主超滤对有限维齐化表的可数/小交集封闭性，构造测度为 $1$ 的公共**不可分辨序数集**，使其递增元组对全体内部公式同时保持真值。 |
| [Blueprint.lean](Blueprint.lean) & [FiniteSupport.lean](FiniteSupport.lean) | 从不可分辨集上的公式真值分离出 **EM 蓝图（blueprint）集合**；证明可测基数见证同时生成主蓝图与长度为 $\kappa$ 的严格递增不可分辨枚举，并支持两项公共递增序数支撑上的无判定重索引。 |
| [BlueprintAtoms.lean](BlueprintAtoms.lean) & [BlueprintQuotient.lean](BlueprintQuotient.lean) | 直接由蓝图成员关系定义项之间的等号与隶属原子，构造**蓝图商结构**，并证明其与标准项在原模型中的求值像同构且保持外部良基性。 |
| [InitialSegment.lean](InitialSegment.lean) & [OrdinalRealization.lean](OrdinalRealization.lean) | **`bp_ordinal_family_l`**：对同一主蓝图 $D$，沿不可分辨枚举 $e$ 的任意序数初段 $\alpha \le \kappa$ 构造生成集 $L_\alpha = e[\alpha]$ 上的蓝图商模型及初段嵌入。 |
| [BlueprintComparison.lean](BlueprintComparison.lean) & [ClubComparison.lean](ClubComparison.lean) | 在公共递增不可分辨序列或两个 club 的交集（含内部 $\omega$-长递增列）上逐公式码比较两个蓝图，证明蓝图唯一性与逐码相等。 |
