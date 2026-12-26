# 相对 Jensen 构造、规范内模型 $L(A,\mathbb R)$ 与博弈收益集呈示

[返回内模型总览](../README.md)

本目录在 $\mathrm{KPi}$ 与 $\mathrm{ZF}$ 背景下形式化以任意传递集合 $S$ 为起层的相对 Jensen 层级 $J_\alpha(S)$ 及其并类 $L(S) = \bigcup_{\alpha \in \mathrm{Ord}} J_\alpha(S)$。特别地，在任意 $\mathrm{ZF}$ 模型中取内部 Baire 空间（全体集合函数 $\omega \to \omega$）$B = \mathbb{R}^{\mathcal{M}}$ 及传递闭包种子 $S = \mathrm{TC}(\{B\})$，即唯一确定规范内模型 **`lr_model_l`（$L(\mathbb{R})$）**。

- **`lr_model_zf_l`**：仅需背景满足 $\mathrm{ZF}$（无需选择公理或大基数假设），证明 $L(\mathbb{R})$ 满足完整的 $\mathrm{ZF}$ 公理与公理模式，且保留背景模型的全部序数与全部实数（`lr_real_l`）。
- 在同一背景下，`lar_model_l hZF A` 使用包含 $A$ 和 $B$ 的最小传递集。`lar_model_zf_l` 给出 ZF，`lar_model_empty_eq_l` 在 $A=\varnothing$ 时给出与 `lr_model_l` 的结构等式。
- `lar_ad_sat_l` 解释带参数的 AD 公式，`lr_ad_axiom_sat_l` 解释原闭句。`lar_assert_sat_l` 对任意闭句解释相同的相对化，[AD⁺ 证明](../../LargeCardinal/Determinacy/LarPlus.lean) 将它用于 `Axioms.ad_plus`。泛 Baire 条件和大基数假设在[决定性证明](../../LargeCardinal/Determinacy/README.md)中引入。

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
| [LarChoice.lean](LarChoice.lean) | 背景满足 ZFC 且 $A\subseteq\mathbb R$ 时，`lar_native_dc_l` 在相对并类中给出完整 DC |
| [BasisMinimum.lean](BasisMinimum.lean)、[BasisCertificate.lean](BasisCertificate.lean) | 为带实数参数的查询选取最小坏码及其证书 |
| [DualQuery.lean](DualQuery.lean)、[BasisQuery.lean](BasisQuery.lean) | `bg_dual_l` 将同一最小坏码的成员和非成员判定交给有界矩阵 |
| [LarParameters.lean](LarParameters.lean) | 在固定种子下，以有限实数参数和序数码呈示相对层元素 |
| [PayoffImage.lean](PayoffImage.lean) | 在共同的相对 Jensen 层上恢复同一个收益集 |
| [PayoffModelMinimum.lean](PayoffModelMinimum.lean) | 固定种子、二值实数参数和序数码，呈示 $L(A,\mathbb R)$ 中的博弈收益集，并对固定参数选取唯一最小坏码 |
| [PayoffQuerySound.lean](PayoffQuerySound.lean) | `lar_ad_sat_l`、`lar_counterexample_data_l`、正负成员查询及传递见证的有界核验 |
| [LarTruth.lean](LarTruth.lean) | 在种子相同的共同层上传带谓词的真值见证 |
