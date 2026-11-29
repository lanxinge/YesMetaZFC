# 内部反射、Skolem 壳与模型证书（`Model/SetTheory/Reflection`）

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md)

本目录在集合论模型内部形式化累积秩层 $V_\alpha$ 的满足关系、内部 Skolem 函数与初等闭包、无选择的唯一值弱 Skolem 图（`WeakSkolem`）以及模型内部的完整 ZFC 理论证书。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [RankAbsolute.lean](RankAbsolute.lean) & [RankLargest.lean](RankLargest.lean) | 极限秩层 $V_\lambda$ 中累积层递归的绝对性，以及在后继秩层 $V_{\nu+1}$ 中通过最大序数 $\nu$ 唯一识别前一秩层 $V_\nu$。 |
| [RankSatisfaction.lean](RankSatisfaction.lean) | **`ft_rank_satisfaction_l`**：在 $\mathrm{ZF}$ 中利用平坦配对真值表，用后继秩层 $V_{\nu+1}$ 中的**单一一阶公式**精确表达前一秩层 $V_\nu$ 上全体内部有限公式的满足关系（无需假设 $V_{\nu+1} \models \mathrm{ZF}$）。 |
| [SkolemSyntax.lean](SkolemSyntax.lean)、[RankSkolem.lean](RankSkolem.lean)、[SkolemImage.lean](SkolemImage.lean)、[SkolemWitnessTree.lean](SkolemWitnessTree.lean) | **`ssk_hull_l`**：在 $\mathrm{ZFC}$ 中构造模型内部的 Skolem 选择函数图及任意可数（或 $\kappa$-小）种子的最小闭包，证明其在隶属满扩张中的保持性，并构造 Skolem 见证树及其可数初等分支。 |
| [WeakSkolem.lean](WeakSkolem.lean) & [WeakSkolemTransport.lean](WeakSkolemTransport.lean) | **无选择的弱 Skolem 图**：在纯 $\mathrm{ZF}$ 中规定“存在唯一见证时取该唯一值，否则取默认基点常元”，构造确定性的弱 Skolem 求值图（供 [EM 项模型](../EM/README.md) 调用），并证明其沿一般内部初等映射保持不变。 |
| [ReflectedSeed.lean](ReflectedSeed.lean) & [ReflectedRankReals.lean](ReflectedRankReals.lean) | 在有限公式反射下固定可数传递种子的测试壳构造；证明反射壳包含全部背景内部有限函数、反坍塌在内部集合结构上保持完整初等性，且返回秩层包含测试壳的全部实数。 |
| [RelativeCountable.lean](RelativeCountable.lean) & [TransitiveSequence.lean](TransitiveSequence.lean) | 相对秩层与任意传递源模型中的序数、自然数、函数、基数、共尾序列及源内可数编号的精确读取。 |
| [ZfcTransfer.lean](ZfcTransfer.lean) | 模型内部编码的完整 ZFC 模型满足性证书、不可达秩段 $V_\kappa$ 上的内部 ZFC 证书实例，以及该证书向隶属满外层模型的传输与宿主语言解码。 |
