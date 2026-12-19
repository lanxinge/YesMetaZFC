# 为什么展开方阵只需一个后继基数截面

本篇把[普通迭代](MS_ORDINARY_ITERATION.md)接到[宽度一篇](MS_WIDTH_ONE.md)。按 [Schimmerling–Zeman 的 89 页稿，简称 SZ](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=59) 取编号。只展开其 Theorem 3.1，不用该文在全类模型上把方阵的失败同大基数对应的反向论证。

## 1　集合计算在哪里做

固定第二个稳定背景 $W$ 及 $\theta=(\kappa^+)^W=(\kappa^+)^V$。$\kappa$ 在外部奇异，下面在 $W$ 中不要求它奇异。令 $M$ 为高至 $\theta$ 的普通 Jensen 翻译。按[索引转换 §1](MS_INDEX_TRANSLATION.md)，它的载体为 $H_\theta^W$。在 $W$ 的更高基数截面内有这份序列本身，以下所有集合计算都在 $W$ 里做。

取[避行 club](MS_INDEX_TRANSLATION.md) $T$。对 $\tau\in T$，$\kappa<\tau<\theta$，$J_\tau^E\prec J_\theta^E$ 且 $E_\tau=\varnothing$。在 $J_\theta^E$ 内有 $\kappa$ 到 $\tau$ 的满射。在 $J_\tau^E$ 的下一层却还没有这样的满射。否则有一个新的 $\kappa$ 子集，由可接受性或将该枚举化成序型 $\tau$ 的良序码得到。该子集可在 $J_\tau^E$ 上用有限公式和参数定义，这一层无顶行，又按初等性有分离，矛盾。此处用 $J_\theta^E$ 在带内部序列的语言下的分离。具体地，$W$ 中可对 $J_\theta^E$ 和其序列求集合满足关系。对本层已有集合所取的子集仍有遗传大小小于 $\theta$，因而回到本层。

故存在 $\tau$ 以上、$\theta$ 以下仍视 $\tau$ 为基数的最长段 $N_\tau$。下一层新出现的良序码在 $N_\tau$ 上可定义，所以
$$
 \omega\rho^\omega_{N_\tau}=\kappa .
$$
上界用真段健全性将有限层公式改写成分型公式，见 Zeman 1.8.15。下界由 $\kappa$ 的基数性及可接受性。若某个更早且仍视 $\tau$ 为基数的段已投射到 $\kappa$，它的下一层便已坍缩 $\tau$。这说明用“投射恰为 $\kappa$”加上“$\tau$ 仍为基数”就可以从这些初段中认出 $N_\tau$。

对固定的一行，求壳、插值、取有限支撑的项模型、取至多 $\tau$ 项的并或直极限，都只用到遗传大小至多 $\kappa$ 的传递数据。项模型的代表是小结构上的有限公式、有限元组和小支撑。若关系良基，坍塌后仍有这个大小。关系码、树和图均可在 $W$ 中处理。对一整列收集答案时才需要 $\theta$ 大小的集合。若需要外部的 Skolem 壳，在 $W$ 内先取容纳这批集合、各行的满足关系和选取函数的较高 $H_\chi^W$。背景最大基数预先远高于 $\theta$，只需 $\theta$ 以上有限个后继。取每一行的可数壳和压低函数均按 $W$ 的共尾度与平稳性作。若一个给定良基结构的真值、某个插值图的保真性或某两个具体结构的初段等式需要在外面核对，则由集合满足关系的绝对性返回。没有将 $V$ 的可数集一概放进 $W$。

## 2　SZ 1.6 的局部来源

Zeman《Inner Models and Large Cardinals》第 333 页定理 9.3.2 的目标只要求**弱可迭代的前鼠**，不要求真类延长。这是 SZ 第 21 页凝聚引理的局部版本。用它时，目标为某个 $N_\tau$ 或其真初段，或已经认作这种段的模型。弱可迭代性由[普通迭代篇 §4](MS_ORDINARY_ITERATION.md)在 $V$ 中取得。普通坚实性和好参数的普遍性分别用 Zeman 9.3.1、9.2.15。源若是新造的鼠，由 9.3.2 本身同时得到其弱可迭代性，不能要求它先在原序列上。

对一个在临界点 $\delta$ 以上健全的源，9.3.2 的第一种可能给出目标在 $\delta$ 上的核心。目标本已健全，若 $\delta$ 不低于其最终投射，则该核心为自身，核心图为恒等。通常的应用中两端局部后继不同，所以这种可能已排除。其余三项是实际真段、内部测度商、在临界点处取行后的商的真段。这里保留凝聚定理要求的同型、保基数及分型保真条件。它们并非任意有界初等图的自动性质。

## 3　后继处的两个超幂例外

以 [SZ 3.7 证明末段，第 71 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=71) 为例。插值获得
$$
 e:\widetilde N\longrightarrow N_\tau,\qquad
 \sigma=\operatorname{crit}e=(\kappa^+)^{\widetilde N}<\tau,\qquad
 \omega\rho^\omega_{\widetilde N}=\kappa .
$$
已由广义坚实性见证和生成性得 $\widetilde N$ 健全。$\sigma\in T$，$\widetilde N$ 与目标在 $\sigma$ 以下一致。

**内部测度商。** 若为 9.3.2(c)，则 $\widetilde N=\operatorname{Ult}_*(P,G)$，其中 $P$ 是目标中仍视 $\sigma$ 为基数的最长段。事实上
$$
 P=N_\sigma\triangleleft N_\tau,\qquad
 (\kappa^+)^P=\sigma,\qquad \omega\rho^\omega_P=\kappa .
$$
因为 $\sigma\in T$，$J_\sigma$ 已对每个 $\kappa<\alpha<\sigma$ 给出从 $\kappa$ 到 $\alpha$ 的满射。又 $N_\tau$ 认为 $\kappa^+=\tau$，已将 $\sigma$ 坍缩。故在其中截取与在整条序列中截取给出同一最长段，投射由 §1 得出。9.3.2(c) 中 $G$ 的唯一生成元就是这个段里 $\sigma$ 的基数前驱，即 $\kappa$。

$P$ 健全且坚实。$G$ 对 $P$ 是 close 的，内部行用集合定义，顶行用顶谓词，弱可顺从性由给定作用段得到。由 Zeman 3.3.1–5，星号图 $j$ 保持标准参数，故 $j(p_P)=p_{\widetilde N}$。于是
$$
 \operatorname{Hull}_{\Sigma^*}^{\widetilde N}
       (\kappa\cup\{p_{\widetilde N}\})\subseteq\operatorname{ran}j .
$$
右边遗漏 $\kappa$，与 $\widetilde N$ 健全矛盾。这里没有假设 $\kappa$ 在 $W$ 中不可测。

**临界点上的行。** 若为 9.3.2(d)，须在目标的 $\sigma$ 位置有行，与 $E_\sigma=\varnothing$ 矛盾。故只剩真段。按 §1，$\widetilde N=N_\sigma$。在其余使用中若临界点本身为源的极限基数，则 (c) 已因没有基数前驱而不适用。若目标并非原序列上的段，就不能仅凭 $\sigma\in T$ 删除 (d)。

## 4　为何原鼠的凝聚也可以局部使用

这里用 SZ 第 2 节的原鼠定理，说明它从周围模型读取哪些资料。不能直接给一个原鼠套 9.3.2。

1. [小段篇](MS_DIVISOR_HULL.md)从 $N=N_\tau$ 的除子取壳，通过低关系截面和一次对角化识别其参数。只对已经知道同型的壳用普通凝聚，认出真实初段。另一只加入全参数的壳只须识别到临界点的后继。
2. 由[完整切点篇](MS_WHOLE_CUT.md)，原序列上的全顶行只有 A 型。SZ 第 22–23 页的 B 型常元和第 31–36 页为它所作的参数替换都不必用到。原鼠或 pluripotent 段仍须用相干结构语言。
3. 对 [SZ 2.19–20](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=49) 的两种目标，[原鼠凝聚篇](MS_PROTO_CONDENSATION.md)先在原序列上取输入段的坍缩段 $R$。其式 (4) 排除了临界点像恰等于 $\mu$ 的活动情形。式 (5)–(6) 只向给定的实际段移位，零次时直接从交换式得到保基数。[公式换算](MS_PROTO_FORMULAS.md)先给投射界，普通凝聚的第一结论给坚实性，然后取得临界点以上的健全性，再用凝聚分类读回原鼠。
4. 强除子的参数判据由小段篇 §5 的参数普遍性给出，低迹判据用[公式换算篇式 (4)](MS_PROTO_FORMULAS.md)和[低函数篇式 (1)](MS_DOMAIN_CLOSURE.md)，对应 SZ 2.24。SZ 2.23 的等长例外要求 B 型，本题不出现。对 SZ 3.10 式 (29)，[低函数篇](MS_DOMAIN_CLOSURE.md)直接以有界批次取上界，再验证插值所用的共尾性。最大选择和两类行的反射见[选取篇](MS_DIVISOR_TAIL.md)，其中[正反判定表](MS_DIVISOR_TESTS.md)只要求一张固定的低函数最终可以取值。

上述各定理的结论只断言给定图、段、参数或集合的性质。对来自 $W$ 的这些对象，应用 §2 的结论后可把等式和给定集合结构上的真值送回 $W$。在 [SZ 3.7–12](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=69) 对无界性、闭性及选择一致性的证明中，普通凝聚仍以某个 $N_\tau$ 或其真段为目标，原鼠凝聚使用上面第 3 项。取闭点时使用 $W$ 中算出的不可数共尾度。所以这一段证明可在 §1 所取的背景上逐行使用，不必在 $W$ 内证明所有外部迭代游戏的胜策存在。

从而[宽度一篇](MS_WIDTH_ONE.md)所需的 SZ 3.5 闭尾结论可以在 $W$ 内使用。缩短序型、补上可数共尾行后，先在 $W$ 内得到全序列，再由[方阵篇 §2](MS_SQUARE.md)上推。这里未使用 SZ 从方阵失败反推序列上强扩张子的后续章节。
