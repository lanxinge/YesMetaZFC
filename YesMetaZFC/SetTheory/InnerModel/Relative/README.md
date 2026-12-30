# 相对 Jensen 构造、规范内模型 $L(A,\mathbb R)$ 与博弈收益集呈示

[返回内模型总览](../README.md)

本目录在 $\mathrm{KPi}$ 与 $\mathrm{ZF}$ 背景下形式化以任意传递集合 $S$ 为起层的相对 Jensen 层级 $J_\alpha(S)$ 及其并类 $L(S) = \bigcup_{\alpha \in \mathrm{Ord}} J_\alpha(S)$。特别地，在任意 $\mathrm{ZF}$ 模型中取内部 Baire 空间（全体集合函数 $\omega \to \omega$）$B = \mathbb{R}^{\mathcal{M}}$ 及传递闭包种子 $S = \mathrm{TC}(\{B\})$，即唯一确定规范内模型 **`lr_model_l`（$L(\mathbb{R})$）**。

- **`lr_model_zf_l`**：仅需背景满足 $\mathrm{ZF}$（无需选择公理或大基数假设），证明 $L(\mathbb{R})$ 满足完整的 $\mathrm{ZF}$ 公理与公理模式，且保留背景模型的全部序数与全部实数（`lr_real_l`）。
- 在同一背景下，`lar_model_l hZF A` 使用包含 $A$ 和 $B$ 的最小传递集。`lar_model_zf_l` 给出 ZF，`lar_model_empty_eq_l` 在 $A=\varnothing$ 时给出与 `lr_model_l` 的结构等式。
- `lar_ad_sat_l` 解释带参数的 AD 公式，`lr_ad_axiom_sat_l` 解释原闭句。`lar_assert_sat_l` 对任意闭句解释相同的相对化，[加强决定性的形式化](../../LargeCardinal/Determinacy/LarPlus.lean) 将它用于 `Axioms.ad_plus_dc`，一次将 AD⁺ 与完整 DC 相对化到同一个模型。泛 Baire 条件和大基数假设在[决定性证明](../../LargeCardinal/Determinacy/README.md)中引入。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Hierarchy.lean](Hierarchy.lean) | 以传递集 $S$ 为零层 $J_0(S) = S$、后继层 $J_{\alpha+1}(S) = \mathop{\mathrm{rud}}\nolimits(J_\alpha(S) \cup \{J_\alpha(S)\})$、极限层取并的相对 Jensen 层级 `Ja_d S α Y`；在 $\mathrm{KPi}$ 下证明存在唯一性、三条层级方程与累积传递性。 |
| [TruthSyntax.lean](TruthSyntax.lean) | 定义相对并类 `La_d S`、统一层界与有界 $\Delta_0$ 分离；在 $\mathrm{ZF}$ 下结合有限公式 Lévy 反射证明相对并类满足完整 $\mathrm{ZF}$（`la_model_zf_l`），并实例化到 $S = \mathrm{TC}(\{\mathbb{R}\})$ 得到 **`lr_model_l`** 与 **`lr_model_zf_l`**。 |
| [TransitiveRecognition.lean](TransitiveRecognition.lean) | 相对 Jensen 层级在传递坍塌与包含相同实数基集的模型之间的绝对识别引理（若两个模型拥有相同的传递种子 $S$，则它们在共同序数高度上计算出字面相同的相对 Jensen 层 $J_\alpha(S)$）。 |
| [OrdinalSupport.lean](OrdinalSupport.lean) | 相对 Jensen 层中对象由基底传递集 $S$ 的有限参数序列与序数参数生成的支撑刻画。 |
| [TruthImage.lean](TruthImage.lean) | 实数集 $\mathbb{R}$ 及其传递闭包种子 $\mathrm{TC}(\{\mathbb{R}\})$ 沿隶属满单射嵌入的保持性质，以及派生相对 Jensen 模型中的有界断言向目标模型的传输。 |
| [PayoffLayer.lean](PayoffLayer.lean) | 相对内模型 $L(\mathbb{R})$ 中任意博弈收益集 $A \subseteq \omega^\omega$ 所在较低相对 Jensen 层的提取与有界化。 |
| [LarSeed.lean](LarSeed.lean) | 两参数种子、规范模型、ZF、空谓词特例和并类内部的种子识别 |
| [LarAssertion.lean](LarAssertion.lean) | `lar_assert_sat_l` 和 `lr_assert_sat_l` 分别给出带参数与无参的相对化语义 |
| [LarChoice.lean](LarChoice.lean) | `lar_dc_iff_real_l` 在给定实数集参数下把实数依赖选择提升到完整 DC。`lar_native_dc_l` 可直接用于种子对应的相对并类 |
| [LarDC.lean](LarDC.lean) | `lar_dc_internal_d` 给出 ZF 下逐个参数的内部等价。`lar_dc_d` 在 ZFC 下推导所有 $L(A,\mathbb R)$ 满足完整 DC |
| [LarDCExact.lean](LarDCExact.lean) | `dcr_iff_lar_dc_d` 在 ZF 中证明，背景的实数依赖选择恰好等价于所有实数集参数的相对模型都满足完整 DC |
| [BasisMinimum.lean](BasisMinimum.lean)、[BasisCertificate.lean](BasisCertificate.lean) | 为带实数参数的查询选取最小坏码及其证书 |
| [DualQuery.lean](DualQuery.lean)、[BasisQuery.lean](BasisQuery.lean) | `bg_dual_l` 将同一最小坏码的成员和非成员判定交给有界矩阵 |
| [LarParameters.lean](LarParameters.lean) | 在固定种子下，以有限实数参数和序数码呈示相对层元素 |
| [PayoffImage.lean](PayoffImage.lean) | 在共同的相对 Jensen 层上恢复同一个收益集 |
| [PayoffModelMinimum.lean](PayoffModelMinimum.lean) | 固定种子、二值实数参数和序数码，呈示 $L(A,\mathbb R)$ 中的博弈收益集，并对固定参数选取唯一最小坏码 |
| [PayoffQuerySound.lean](PayoffQuerySound.lean) | `lar_ad_sat_l`、`lar_counterexample_data_l`、正负成员查询及传递见证的有界核验 |
| [LarTruth.lean](LarTruth.lean) | 在种子相同的共同层上传带谓词的真值见证 |

## 为什么要区分两种等价

固定 $A\subseteq\mathbb R$ 时，`lar_dc_iff_real_l` 的两侧都在 $L(A,\mathbb R)$ 中解释。每个后继可以用种子、一个实数和一个序数码定义。给定实参数后，取能产生合法后继的最小序数码。实数依赖选择应用于有限历史的编码，就给出任意集合上的链。

若量化所有 $A$，在背景 ZF 中还有
$$
 \mathrm{DC}_{\mathbb R}\ \longleftrightarrow\
 \forall A\subseteq\mathbb R\ \bigl(L(A,\mathbb R)\models\mathrm{DC}\bigr).
$$

正向用同实数模型间的[实数序列下传](../../../Model/SetTheory/Images/RealSequencePull.lean)。逆向给定实数子集 $X$ 上处处有后继的关系，把有效边的两个端点交织成实数，令 $A$ 收集所有这些码。$L(A,\mathbb R)$ 解出边集后，取第一坐标投影就能恢复 $X$。于是该模型中的链也满足背景中的要求。这里的 $A$ 可以依赖于待处理的关系。

单独构建这两项等价与 ZFC 推论可运行 `lake --wfail build +YesMetaZFC.SetTheory.InnerModel.Relative.LarDCExact`。

## 带实数参数的层与序数编码

### 实数种子与模板

| 模块 | 数学内容 |
| --- | --- |
| [AnalyticDiagonal](AnalyticDiagonal.lean) | 相对构造类中的实际非解析高度检验 |
| [RealCapture](RealCapture.lean) | 用实际小壳压低相对构造层号 |
| [RealSeed](RealSeed.lean) | 实数基集传递闭包的四步刻画 |
| [RealTemplateSet](RealTemplateSet.lean) | 全部有限模板共用的实际查询谓词 |
| [RealTemplateSyntax](RealTemplateSyntax.lean) | 带集合参数的有限实数量词模板 |
| [SeedAbsoluteness](SeedAbsoluteness.lean) | 相对构造类中的种子与规范层 |

### 有序层与定义码

| 模块 | 数学内容 |
| --- | --- |
| [OrderedHierarchy](OrderedHierarchy.lean) | 从给定良序种子出发的有序 Jensen 微层级 |
| [OrderedLevels](OrderedLevels.lean) | 相对 Jensen 宏层的有序微层识别 |
| [OrderedMinimum](OrderedMinimum.lean) | 相对构造层中的最小候选及共同背景中的识别 |
| [OrderedMinimumCertificate](OrderedMinimumCertificate.lean) | 最小相对构造候选的有界证书 |
| [OrdinalCode](OrdinalCode.lean) | 相对构造类中用序数子集编码传递集 |
| [OrdinalDefinition](OrdinalDefinition.lean) | 相对 Jensen 层的实际序数定义码 |
| [OrdinalWitness](OrdinalWitness.lean) | 相对构造模型的最小序数见证 |
| [SingletonOrdinal](SingletonOrdinal.lean) | 单点实数种子的最小序数见证 |
| [WellOrderedSeed](WellOrderedSeed.lean) | 以内部可良序传递集生成的模型满足选择公理 |

### 可容许性与层内性质

| 模块 | 数学内容 |
| --- | --- |
| [Admissible](Admissible.lean) | 弱背景中的相对构造类收集与 KP |
| [CountableLevel](CountableLevel.lean) | 可数传递种子的实际相对层大小 |
| [MeasurableLayer](MeasurableLayer.lean) | 可测高度处的原相对评价层 |
| [SkolemRecovery](SkolemRecovery.lean) | 相对构造类中的规范壳与传递坍塌 |
