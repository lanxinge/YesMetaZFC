# 相对 Jensen 构造、规范内模型 $L(\mathbb{R})$ 与博弈收益集呈示

[返回内模型总览](../README.md)

本目录在 $\mathrm{KPi}$ 与 $\mathrm{ZF}$ 背景下形式化以任意传递集合 $S$ 为起层的相对 Jensen 层级 $J_\alpha(S)$ 及其并类 $L(S) = \bigcup_{\alpha \in \mathrm{Ord}} J_\alpha(S)$。特别地，在任意 $\mathrm{ZF}$ 模型中取内部 Baire 空间（全体集合函数 $\omega \to \omega$）$B = \mathbb{R}^{\mathcal{M}}$ 及传递闭包种子 $S = \mathrm{TC}(\{B\})$，即唯一确定规范内模型 **`lr_model_l`（$L(\mathbb{R})$）**。

- **`lr_model_zf_l`**：仅需背景满足 $\mathrm{ZF}$（无需选择公理或大基数假设），证明 $L(\mathbb{R})$ 满足完整的 $\mathrm{ZF}$ 公理与公理模式，且保留背景模型的全部序数与全部实数（`lr_real_l`）。
- **与 $L(\mathbb{R}) \models \mathrm{AD}$ 的衔接**：本目录建立“$L(\mathbb{R})$ 满足决定性公理 $\mathrm{AD}$”的一阶句子 `Axioms.lr_ad` 与内模型语义的等价对应，并提供用单一公式、二值实数参数与序数定义码呈示 $L(\mathbb{R})$ 中全体博弈收益集的规范接口，供大基数层的 [`wd_lr_ad_l`](../../LargeCardinal/Determinacy/LReal.lean) 调用（详见 [LR_AD.md](../../../../markdown/LR_AD.md)）。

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
| [PayoffImage.lean](PayoffImage.lean) | 当两个模型共享同一较低相对 Jensen 层 $J_\alpha(\mathrm{TC}(\{\mathbb{R}^*\}))$ 时，定义在该层上的博弈收益集在两模型间的精确恒等搬运。 |
| [PayoffModelMinimum.lean](PayoffModelMinimum.lean) | **收益集的单参数规范呈示 `Jp_d`**：将 $L(\mathbb{R})$ 中对象的内部有限实数参数序列合并编码为单个二值实数参数 $a \in 2^\omega$，结合固定解码公式与单个序数代码呈示 $L(\mathbb{R})$ 中的任意博弈收益集，支持对“非决定收益”取**唯一最小坏序数码**。 |
| [PayoffQuerySound.lean](PayoffQuerySound.lean) | **`lr_ad_axiom_sat_l`**（一阶句子 `Axioms.lr_ad` 与内模型 `lr_model_l` 满足 $\mathrm{AD}$ 的等价性）；**`lr_counterexample_data_l`**（从 $\neg\mathrm{AD}^{L(\mathbb{R})}$ 提取固定二值实数参数、序数码、反例收益集及 $\Delta_0$ 非决定性证书）；以及有界决定性与完整博弈策略见证的往返验证。 |
