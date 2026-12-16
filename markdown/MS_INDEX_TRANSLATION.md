# 从 Mitchell–Steel 索引取出避开活动行的 club

[方阵篇 §2](MS_SQUARE.md) 引用 2001 年的定理直接得到原稿引理 9.3。这里试从较详细的 [Schimmerling–Zeman 2004，以下简称 SZ](https://doi.org/10.1142/S0219061304000310) 恢复内部构造。SZ 使用 Jensen 索引。下文先取出其 Theorem 3.1 所需的 club，再把两种迭代规则间的一个问题化为投射序数计算。最后一节列出尚未得到的结构条件。仅做 MAD 排程时可直接走[首次坍缩](MS_FIRST_COLLAPSE.md)。

记 [Fuchs，Translating the models](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf) 为 F1，[Translating the iteration strategies](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf) 为 F2，[Schlutzenberg，Background construction for $\lambda$-indexed mice](https://arxiv.org/pdf/2101.00889) 为 S。用 $s(F)$ 表自然长度，$\ell(F)$ 表 Jensen 行号，$\lambda(F)=i_F(\operatorname{crit}F)$。$s^+(F)$ 是在最大延续中取的 $s(F)$ 的后继基数，若不存在则取高度。对 Jensen 活动段，它是该段内的基数或段高。层号按 F1 计，涉及活动行和无穷基数时 $\omega\alpha=\alpha$。

## 1　高度和纯集合不变

设 $\kappa$ 是目标奇异基数，由[弱覆盖](MS_LOCAL_COVERING.md)取 $\theta=(\kappa^+)^{K_*}=(\kappa^+)^V$。先按 F2 §7.1，使用 *-超幂意义下的、每行都满足 $s(F)<\lambda(F)$ 的可迭代 MS 结构。取 $N=K_*\parallel\theta$ 的被动截面。它是模型内 $H_\theta$，在带序列语言中满足 KP。F2 7.2 的引理保证各活动段的最大延续良基。由 F1 8.32 得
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
在 $\delta$ 上取并即得相等。这里用 $\eta,\eta'<\theta$ 以及 $\theta$ 对序数加法封闭。若需在上层取壳和作替代，先对 $K_*$ 中更高的正则基数作同一计算。在较高翻译的 $M'$ 中，$\theta$ 是基数，任何更晚的活动段都不能将 $\theta$ 投射到更小的序数。故 $S(M'\Vert\theta)$ 是 $N$ 本身。也可直接用 F1 4.15(d) 证明中被动前段的递归相容性。

## 2　只能对翻译可见的行使用长度不等式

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

## 3　反向列举扩张子如何满足 F2 5.1 的选行条件

本节局部计算从 S 2.2–2.6 所用的 **Jensen 前鼠** 出发。每个活动真段 $P$ 满足 $\rho_\omega(P)\le s(F^P)$，按序数高度记投射。不可预先把第 1 节的带谓词结构当成已经满足全部条件。

在当前模型 $R$ 中欲用行 $E$ 时，由 $P=R\Vert\ell(E)$ 开始向上列出投射 $\rho_\omega$ 严格创下新低的第一批段，末尾也列入 $R$。沿该有限列保留起点和每个自然长度小于前一段投射的活动段，然后按行号从大到小排列。这是 S 2.2 的 reverse-e-dropdown。S 2.3、2.5–6 保证每次实际用行时，尚余的列正是此时模型相应的完整反向列。

**当前首行 $F$ 必可用。** 否则有更大的行 $G$ 满足 $s^+(G)<s^+(F)$。对于 $\ell(F)\le\operatorname{ht}P<\ell(G)$ 的每个段 $P$，有
$$
 \rho_\omega(P)\ge s^+(G).
$$
否则该段上的投射会在下一层压低 $s^+(G)$，违反它在 $G$ 所在段中的基数性。由于 $s(G)<s^+(G)$，$G$ 若在真段就严格刷新了最低投射，若在末段也会被列入。它还满足保留活动行的严格条件，应排在 $F$ 以前，与完整列的首行是 $F$ 矛盾。这给出 F2 5.1(d)。

**同一列中连续用 $F,G$，则 $s^+(F)\le s(G)$。** 在整列开始的模型中令 $P$ 为行 $F$ 下方投射下降列的最后一段，令 $r=\rho_\omega(P)$。由 S 2.3，
$$
 s(F)<r\le s(G)<\ell(G)\le\operatorname{ht}P<\ell(F).
$$
$r$ 在 $F$ 所在段中仍是基数。具体地，从 $P$ 起到该行之前，没有段投射到 $r$ 以下。因此对每个 $\delta<r$，这些层都没有在 $P$ 之外加入 $\delta$ 的新子集。若有从 $\delta$ 到 $r$ 的满射，把它与 $P$ 上由健全性给出的从 $r$ 到 $P$ 的偏满射复合。若前一图就在 $P$ 中，直接在 $P$ 上定义对角子集。否则取低于 $\ell(F)$ 的首个可定义该满射的层，在这一层上对复合偏满射作对角化。所得 $\delta$ 子集不在 $P$，与各层的投射界矛盾。故 $s^+(F)\le r$。这里使用了 $P$ 是真段，并且层间可定义集在后继层出现。

由此同一列中每个较早的 $s^+$ 都严格小于后来用的行号。不同列之间，前一列末行号严格小于后一列末行号，而后一列末行号又是该列最小行号，故 F2 5.1(b) 也成立。前驱由首个严格超过临界点的自然长度决定，正是 S 2.4(8) 和 F2 5.1(c) 的共同规则。

## 4　还要核实哪一种可迭代性

* [F2 §6、§7.2](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=65) 给出带 $D$ 结构的正规 $s$ 策略。F1 3.11 说明良基的增强超幂会带上正确的 $D$。这项结论本身没有说忘掉 $D$ 时所有次数的可用函数相同。还要核对 SZ 的初段条件、标准参数及每次截断时两套次数所取的超幂。
* [S §2](https://arxiv.org/pdf/2101.00889#page=3) 在同一只 Jensen 前鼠上转换 lifting-MS 树与通常 Jensen 树。第 3 节只解决了该转换到 F2 时的行号和前驱。对跨树的截断，F2 §7.2 还要求不存在 $s^+(F)\le\eta\le\ell(F)$ 的行。特别要处理等于左端点和从被遮住的段开始的情形。
* SZ 第 1 节要每个真初段的可数初等原像有 $(\omega_1+1,\omega_1)$ 迭代策略。若不用这项总定理，需要逐个提供其在 §§2–3 消费的健全性、坚实性和凝聚。前两节的 club 结论与第 3 节的选行计算都不能代替这些事实。
