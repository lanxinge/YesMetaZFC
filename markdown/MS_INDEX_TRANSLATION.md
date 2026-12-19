# 从 Mitchell–Steel 索引取出避开活动行的 club

[方阵篇 §2](MS_SQUARE.md) 引用 2001 年的定理直接得到原稿引理 9.3。这里从 [Schimmerling–Zeman 2004，以下简称 SZ](https://doi.org/10.1142/S0219061304000310) 的构造反推所需前提。SZ 使用 Jensen 索引。下面先取出其 Theorem 3.1 所需的 club，再说明怎样对同一截面取到其真段的弱可迭代性。§§3–4 是新推导的入口，仍依赖列明的精细结构定理。仅做 MAD 排程时可直接走[首次坍缩](MS_FIRST_COLLAPSE.md)。

记 [Fuchs，Translating the models](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf) 为 F1，[Translating the iteration strategies](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf) 为 F2，[Schlutzenberg，Background construction for $\lambda$-indexed mice](https://arxiv.org/pdf/2101.00889) 为 S。用 $s(F)$ 表自然长度，$\ell(F)$ 表 Jensen 行号，$\lambda(F)=i_F(\operatorname{crit}F)$。$s^+(F)$ 是在最大延续中取的 $s(F)$ 的后继基数，若不存在则取高度。对 Jensen 活动段，它是该段内的基数或段高。层号按 F1 计，涉及活动行和无穷基数时 $\omega\alpha=\alpha$。

## 1　高度和纯集合不变

设 $\kappa$ 是目标奇异基数，由[局部弱覆盖](MS_LOCAL_COVERING.md)取 $\theta=(\kappa^+)^W=(\kappa^+)^V$，其中 $W$ 为第二只稳定模型。也可直接取方阵篇的 $K_*$ 作背景。按 F2 §7.1，使用星号超幂意义下的、每条行均满足 $s(F)<\lambda(F)$ 的 MS 结构。取 $N=W\parallel\theta$ 的被动截面。它是模型内 $H_\theta$，在带序列语言中满足 KP。按[遮挡篇 §4](MS_EXPOSE_SEGMENT.md)有其可数坍塌上的正规迭代，F2 §7.2 的引理保证各活动段的最大延续良基。由 F1 8.32 得
$$
 M=\Lambda(N),\qquad S(M)=N .
$$
$M$ 是带额外谓词 $D_M$ 的被动 Jensen 结构。

无需先给 $M$ 加一个 KP 假设。F1 4.15(d) 的递归在 $N$ 内给出每个较早的翻译，取并得 $|M|\subseteq|N|$。F1 4.5 又给出
$$
 \theta=\operatorname{otp}D_M\le\operatorname{ht}M\le\theta .
$$
若 $M$ 的活动行共尾，F1 4.15(a) 给出 $|M|=|N|$。没有活动行时直接相等。若行号有非零上界，取其上确界 $\eta$，令 $\eta'=\operatorname{ht}S(M\Vert\eta)$。沿无活动行的尾段，F1 4.15 证明中的式 $(*)$ 给出
$$
 |J_{\eta'+\delta}^{E^N}|\subseteq |J_{\eta+\delta}^{E^M}|
 \subseteq |J_{\eta+\delta+1}^{E^N}|,\qquad 0<\delta<\theta .
$$
在 $\delta$ 上取并即得相等。这里用 $\eta,\eta'<\theta$ 以及 $\theta$ 对序数加法封闭。若需在上层取壳和作替代，先对 $W$ 中更高的正则基数作同一计算。在较高翻译的 $M'$ 中，$\theta$ 是基数，任何更晚的活动段都不能将 $\theta$ 投射到更小的序数。故 $S(M'\Vert\theta)$ 是 $N$ 本身。也可直接用 F1 4.15(d) 证明中被动前段的递归相容性。

## 2　取 club 时只需对可见行使用长度不等式

F1 3.13 定义
$$
 D_M=\{0\}\cup\{\alpha<\theta:\alpha\text{ 是极限，且不存在活动行 }F
                  \text{ 满足 }s^+(F)<\alpha\le\ell(F)\}.
$$
若 $\alpha$ 被遮住，同一个开左闭右区间已排除其下方的一段，故 $D_M$ 闭。两行 $F,G$ 都遮住 $\alpha$ 且 $\ell(F)<\ell(G)$ 时，后一段中 $(s(F),\ell(F)]$ 没有基数，因为前一段投射到不超过 $s(F)$。于是 $s^+(G)\le s(F)<s^+(F)$。故有遮住 $\alpha$ 的最后一行 $F$，且 $\ell(F)+\omega$ 再无遮挡，否则遮住这个点的行也遮住 $\alpha$。这证明无界性，见 F1 3.7、3.16–17。

设 $\alpha\in D_M$ 且 $\alpha$ 上有行 $F$。必有 $s^+(F)=\alpha$。F1 4.3 的末句此时保证 $S(M\Vert\alpha)$ 是 $N$ 的实际初段，故可对该行使用 MS 的 $s<\lambda$。两种编码在临界点的后继以下使用相同底集，生成元相同，取至 $s$ 的最大延续也相同。在延续的被动结构里 $\lambda$ 是基数，由临界点处的基数性经扩张子图得到，且 $\lambda<\ell(F)$。因此
$$
 s^+(F)\le\lambda(F)<\ell(F)=\alpha ,
$$
矛盾。整个推导没有要求被更晚行遮住的初段也是 $N$ 的初段。

在较高的翻译中，对 $J_\theta^{E^M}$ 的一阶 Skolem 函数取闭点，与 $D_M$、$\{\alpha:\omega\alpha=\alpha\}$ 及 $(\kappa,\theta)$ 相交，得 club $T$。于是对 $\tau\in T$，
$$
 J_\tau^{E^M}\prec J_\theta^{E^M},\qquad
 \kappa\text{ 是 }J_\tau^{E^M}\text{ 的最大基数},\qquad E^M_\tau=\varnothing .
$$
这正是[宽度一构造](MS_WIDTH_ONE.md)的行号条件。没有用 $\kappa$ 在模型内奇异。

## 3　怎样从一棵增强树读回一棵普通树

不能把 §1 的结构直接当成 SZ 所说的前鼠。需要分别处理以下三步。

1. [移走遮挡行](MS_EXPOSE_SEGMENT.md)在一棵有限 $s$ 树中取出任意指定的带行真段，再在 MS 一侧作一次真正截短。于是每个指定段的可数坍塌都有增强的单树策略。用[完整切点](MS_WHOLE_CUT.md)将这一结论应用于隐藏行，排除 Zeman 意义下的完整限制，并区分两种内部序列的写法。
2. [可见位置谓词](MS_VISIBLE_PREDICATE.md)处理有最大基数的情形。[交错取约化](MS_ALTERNATING_REDUCTS.md)和[星号代表函数](MS_STAR_FUNCTIONS.md)进一步说明，不论中间各投射是否相等，最终投射和星号超幂的代表总是相同。这足够在同一实际作用段比较超幂。标准参数要到 §4 单独处理。
3. 普通树按 $\lambda$ 选前驱，增强树按 $s$ 选。借鉴 [S §2](https://arxiv.org/pdf/2101.00889#page=3)，用[星号合成](MS_STAR_COMPOSITION.md)处理 $s\le c<\lambda$ 的一次回跳。然后按[展开树](MS_COLUMN_TREE.md)从指定行向上取 $s^+$ 最小的行，用过以后降低行号上界。极限按[反复出现的最小列长](MS_COLUMN_LIMIT.md)读回分支。只要根在普通语言中已经是前鼠，就得到普通正规策略。没有预用根本身的健全性。

## 4　普通前鼠条件和换树

[普通迭代篇](MS_ORDINARY_ITERATION.md)先排除第一只不健全的普通真段。若有，它已经是前鼠，且可对它用 Jensen 3.8.18，把 §3 的正规策略换成完整策略。普通坚实性给出其普通核心。

* [活动段](MS_ACTIVE_CORE.md)按最大生成元的 Dodd 坚实性定位普通一级标准参数的最大坐标。再从普通核心中的坚实性见证读回第二型额外常元。
* [被动段](MS_PASSIVE_CORE.md)把核心和原段比较到同一末模型。把好参数沿一臂向前传，再由另一臂反射。这样不用先求出两边最小标准参数间的公式。

两种情形都由增强健全性推出普通核心的图是满的。排除反例以后，在整个高度 $\theta$ 再用一次 Jensen 的定理。这一次靠最大基数与无 Woodin 排除例外。由完整游戏允许的开头截段和沿初等图复制，给出 SZ 所需的每个真段的弱可迭代性。

最后按[局部凝聚](MS_LOCAL_SQUARE.md)核对普通凝聚和所需集合的范围。由[除子小段](MS_DIVISOR_HULL.md)、[公式换算](MS_PROTO_FORMULAS.md)和[原鼠凝聚](MS_PROTO_CONDENSATION.md)识别插值所得结构。[取行](MS_SQUARE_ROWS.md)和[选取的稳定性](MS_DIVISOR_TAIL.md)给出[宽度一构造](MS_WIDTH_ONE.md)需要的两种闭尾。这里仍用 Zeman 的参数普遍性及凝聚，SZ 的分型超幂、插值、广义见证与直极限规则。交错约化、展开树的极限、普通核心的比较及参数反射是新推导。
