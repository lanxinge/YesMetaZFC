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
| [Realization.lean](Realization.lean) | 由内部公式池与有限种子参数组成的平坦项域、弱 Skolem 求值图及其模型内部集合商结构。按“求值相等”取等价类商，构造单射商求值图，证明商上隶属关系的双向保持以及内部/外部良基性的传递（`wt_membership_exists_l`）。 |
| [FiniteTerm.lean](FiniteTerm.lean) | 任意深度的有限嵌套项语法、$\mathrm{KP}$ 中的有限值列编码、关系式求值的存在唯一性、有限序数支撑与变量代换。 |
| [FiniteMap.lean](FiniteMap.lean) | 沿一般内部初等映射（无需满射）搬运有限嵌套项的求值结果。 |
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

## 长蓝图、移位与坍塌

### 蓝图、支撑与实现在模型间的传输

| 模块 | 数学内容 |
| --- | --- |
| [BlueprintImage](BlueprintImage.lean) | 蓝图沿满成员嵌入的绝对性 |
| [BlueprintLong](BlueprintLong.lean) | 任意序数长度的带标记项与实际下降秩 |
| [BlueprintLongQuotient](BlueprintLongQuotient.lean) | 原蓝图成员原子沿实际全长秩图下降 |
| [BlueprintLongStandard](BlueprintLongStandard.lean) | 标准嵌套项进入实际全长度秩图 |
| [BlueprintPacked](BlueprintPacked.lean) | sharp 的单实参数编译 |
| [BlueprintTailSupport](BlueprintTailSupport.lean) | 极限指标前的标准有限项支撑 |
| [BlueprintTransport](BlueprintTransport.lean) | 从源模型到同一传递层的实际蓝图运输 |
| [RealizationCollapse](RealizationCollapse.lean) | 同一实际项商的传递坍塌 |
| [ReverseRealization](ReverseRealization.lean) | 外部嵌套项在实际内部平坦项域中的同值实现 |
| [TermSupport](TermSupport.lean) | 实际弱 Skolem 项的有限序数支撑 |

### 内部项与尾段

| 模块 | 数学内容 |
| --- | --- |
| [InternalOrdinalChart](InternalOrdinalChart.lean) | 内部项值的序数截口及其一阶证书 |
| [InternalOrdinalHeight](InternalOrdinalHeight.lean) | 枚举在实际序数值域的坍塌中连续 |
| [InternalOrdinalPrefix](InternalOrdinalPrefix.lean) | 实际项模型的序数值域及其大小 |
| [InternalParameters](InternalParameters.lean) | 内部有限项的带标记参数模板 |
| [InternalTailCertificate](InternalTailCertificate.lean) | 内部尾部齐性的单一一阶证书 |
| [InternalTailHomogeneity](InternalTailHomogeneity.lean) | 内部项的回归与同值着色 |
| [InternalTailShift](InternalTailShift.lean) | 内部尾列的序数运算 |
| [InternalTermSupport](InternalTermSupport.lean) | 实际内部项的 SH30 支撑下降 |
| [OrdinalColors](OrdinalColors.lean) | 把全部公式着色放入同一个秩层的子集 |
| [OrdinalColorsImage](OrdinalColorsImage.lean) | 有限元组的全池和齐次颜色的绝对性 |
| [StandardDecode](StandardDecode.lean) | 标准根行的内部公式反编译 |
| [TailIndependence](TailIndependence.lean) | 标准项在相隔尾列上的回归独立性 |
| [TailRegression](TailRegression.lean) | 实际不可分辨集的标准有限坐标真值 |

### 移位及相对层

| 模块 | 数学内容 |
| --- | --- |
| [CollapseRealSeed](CollapseRealSeed.lean) | 实际项模型的坍塌固定完整实数种子 |
| [CollapseRelativeLayer](CollapseRelativeLayer.lean) | 传递项模型的确切相对层 |
| [ElementaryShifts](ElementaryShifts.lean) | 由单点移动得到全元数不可分辨性 |
| [ElementaryTruth](ElementaryTruth.lean) | 内部初等映射对不可分辨元公式的作用 |
| [RelativePointLayer](RelativePointLayer.lean) | 沿同一坍塌图反映不可分辨点上的实际相对层 |
| [RelativeWitness](RelativeWitness.lean) | 相对构造层的存在见证保持原序数支撑 |
| [ShiftAlgebra](ShiftAlgebra.lean) | 移位不变关系对布尔运算和关系复合的封闭性 |
| [ShiftClubTruth](ShiftClubTruth.lean) | 可编码集在临界点列上的成员真值 |
| [ShiftCount](ShiftCount.lean) | 指定一组指标后的有限支撑计数 |
| [ShiftLayer](ShiftLayer.lean) | 有限支撑层的有界公式与可编码关系 |
| [ShiftSupports](ShiftSupports.lean) | 有限支撑上的移位与最小见证 |
| [ShiftTerms](ShiftTerms.lean) | 用临界点列上的有限元函数给出支撑 |
| [ShiftWitness](ShiftWitness.lean) | 在共同不动点处将存在见证送回移位的值域 |
