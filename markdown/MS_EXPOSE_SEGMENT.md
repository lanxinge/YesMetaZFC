# 怎样在被遮住的初段上重新开树

沿用[索引转换篇](MS_INDEX_TRANSLATION.md)。本篇只在带 $D$ 的 $\lambda$ 结构和对应的 MS 结构之间比较开树位置，最后才忘记 $D$。记 [Fuchs《Translating the iteration strategies》](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf) 为 F2。初始的 MS 模型为[局部覆盖](MS_LOCAL_COVERING.md)所得 $W$ 的基数截面及其可数初等原像。此前的普通构造没有使用 Jensen 索引下的方阵。

## 1　一次真正的截短

在一个已经对应的末模型 $M$ 上，要转到带顶行的 $M\Vert\eta$，$\eta<\operatorname{ht}M$。用 $l$ 表行号，$s_l$ 是其自然长度。F2 §7.2 中给出的充分条件要排除 $s_l^+\le\eta\le l$。只就一次截短，实际够用的条件是
$$
 \nexists l\ \big(E_l^M\ne\varnothing\ \land\ s_l^+\le\eta<l\big).
 \tag{1}
$$
注意这里保留了左端等号。由 [F2 2.6](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=5)，式 (1) 恰好保证
$$
 S(M\Vert\eta)\unlhd S(M).
$$
由翻译的单射性，实际为真段。所以在 MS 一侧直接截到这个带行段，再按 F2 6.3–6.6 从这对模型开始翻译下一棵正常树即可。截点以前的图没有被当成从更早整根出发的无下降图。这里没有更改一棵树**内部**取前驱的规则。特别在 $\eta$ 处有活动行时，不应先用掉这条行再想在同一位置取回带行段。

## 2　有限次移走较晚的行

若式 (1) 失败，称其中的 $l$ 为挡住 $\eta$ 的行号。它们有最大者。事实上若 $l<l'$ 均挡住它，则在 $l'$ 所在段中 $s_{l'}^+$ 为基数，且
$$
 s_{l'}^+\le\eta<l,\qquad
 (s_l,l]\cap\operatorname{Card}^{M\Vert l'}=\varnothing .
$$
后一式用 [F1 3.7](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=8) 的一级投射界。因此 $s_{l'}^+\le s_l<s_l^+$，不存在严格增加的无穷行号列。论证允许 $s_{l'}^+=\eta$。

取最大的 $l$，写 $F=E_l^M$、$c=\operatorname{crit}F$。它符合 [F2 5.1(d)](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=21)，因为任何较晚且 $s^+$ 更小的行也挡住 $\eta$。把它作为一棵正规 $s$ 树的第一步，实际前驱为 $M$，作用段 $P$ 至少到 $M\Vert l$。令
$$
 i:P\longrightarrow U=\operatorname{Ult}_*(P,F),\qquad L=i(c).
$$
以下三点说明这一步的效果。

1. $U\parallel l=M\parallel l$，$l=(L^+)^U$ 或为端点，且 $l$ 处没有行。见 [F2 5.4 第一种情形及 5.5 证明](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=24)。这里只用一棵树的第一步。具体地，$P$ 和供体在 $c$ 的子集上相同。取值于 $c$ 的函数及按 $c$ 编号的一列 $c$ 子集均可编成 $c$ 的子集。星号商中表示这些低对象时，把每次点态成员测试按 $c$ 编号，由许可投射严格高于 $c$，原关系就是作用段的集合。因此低商与这条行本身的最大延续在 $L$ 及其幂集上相合。由相干性得到上述共同层。特别 $U\Vert\eta=M\Vert\eta$，包括 $\eta$ 处的行。重算这个段的 $D$ 时只读自己的内部行。
2. 在 $U$ 中任何行号大于 $l$ 的**内部**行都不能再挡住 $\eta$。这是因为 $l$ 在 $U$ 中为基数，应用[可见位置篇式 (1)](MS_VISIBLE_PREDICATE.md)。
3. 还要排除 $U$ 自己的活动头。若有这样的头，$P$ 也活动。若 $P=M\Vert l$，$s(P)=s_l>c$。若 $P$ 更长，按可用性和 $s^+$ 的单射性，$s^+(P)>s_l^+$。而 $s^+(P)$ 是 $P$ 的基数，不在 $(s_l,l]$，故 $s^+(P)>l$。$c$ 是 $P$ 的基数，故若 $s(P)<c$ 就会有 $s^+(P)\le c$，矛盾。因此两种情形都有 $s(P)\ge c$。实际上 $s(P)>c$。在后一情形若 $s(P)=c$，则 $s^+(P)=(c^+)^P\le l$，因为第一步正选在与 $M\Vert l$ 有相同 $c$ 子集的段上。故由 [F2 5.5、5.25 的自然长度下界](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=25)，
   $$
   s(U)\ge\sup i[s(P)]\ge L,\qquad s^+(U)\ge l>\eta .
   $$
   不把关于内部行的投射计算套到尚无下一层的末行上。

所以新模型中若仍有遮挡，最大的挡行号严格小于 $l$。按序数的良基性，这样的选择只会重复有限次。到式 (1) 成立时再按 §1 截取。没有用到 $\eta$ 是基数，也未把 $D$ 的开左区间误当成可截短的完整判据。

## 3　所有预备边可以放在一棵树里

上一节只写了第一步。其余步骤的前驱可能是**更早**的节点。以下不在每一步之后重新给整个末模型另选策略。

设已选行号为 $l_0>\cdots>l_{i-1}>\eta$。在 $M_i$ 中若还需动作，按相同规则选最大的 $l_i$。任意 $k<i$ 都有
$$
 s_k^+\le\eta<l_i,\qquad l_i<l_k .
$$
这正给 F2 5.1(b)。条件 (d) 由最大性给出。在这个已有前缀上按 5.1(c) 取最早满足 $c_i<s_k$ 的位置 $k$，允许 $k=i$，其中 $c_i$ 为第 $i$ 枚行的临界点。取通常最长作用段。故这确实是策略要回答的下一步。

若 $k=i$，照 §2。若 $k<i$，须另外核对新末模型会不会生出一枚挡行。由 [F2 5.4](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=22)，$s_k^+$ 在 $M_i$ 中仍为基数，该处以前的被动层相同。$c_i<s_k$，故 $M_i\Vert l_i$ 所用的 $c_i$ 后继不超过 $s_k^+$。另一方面 $M_k\Vert l_k$ 也以 $s_k^+$ 为 $s_k$ 的后继或段高。两侧的 $c_i$ 子集已全在共同层中。因此
$$
 M_k\Vert l_k\unlhd P=M_k\Vert\eta_i.
$$
若 $P$ 活动，先前 $l_k$ 在 $M_k$ 的可用性正好给 $s(P)>c_i$。相等段时用 $s_k>c_i$。严格较长时由 §2 第 3 项的同一推理，$s^+(P)>l_k$，而 $(c_i^+)^P\le s_k^+\le l_k$。此处不要求 $l_i$ 在旧 $M_k$ 中可用。

由 F2 5.4 证明的第 (2) 式，
$$
 M_{i+1}\parallel l_i=M_i\parallel l_i,\qquad
 l_i=(i_{k,i+1}(c_i)^+)^{M_{i+1}} .
$$
$l_i$ 为实际基数，该处无行。若后继活动，以上对 $P$ 的计算和 F2 5.5 的自然长度下界给 $s^+(M_{i+1})\ge l_i$。所以新出现的任何行都不能挡住 $\eta$，下一次只可能用更短的行。归纳闭合。有限终点 $M_m$ 满足
$$
 M_m\Vert\eta=M_0\Vert\eta,\qquad
 S(M_0\Vert\eta)\triangleleft S(M_m). \tag{2}
$$
整个过程只有一棵有限树，最后只有一次真截短。若起点已经满足式 (1)，则 $m=0$。

## 4　本题怎样给这个真段提供正规策略

这里只取可数的原像。取[局部覆盖](MS_LOCAL_COVERING.md)给出的 $W$ 和其内部真基数 $\theta=\kappa^+$，令 $N=W\parallel\theta$。由[厚集传输篇](MS_THICK_TRANSFER.md)的定义壳逆坍塌，$W$ 进入实际数组的输出。对应的 $\theta$ 像是该输出的真后继基数。故 $N$ 的可数原像经复合已能进入一个真正的被动阶段，见[阶段定位篇 §3](MS_STAGE_TIMING.md)。这里是在经过两轮覆盖以后使用 $\theta$ 的正确性。

在选取可数壳时，同时放入 $N$、$\Lambda(N)$、指定的截取位置及所需图。结构转换由集合上的递归给出，故坍下来的两者仍对应。若已给一只可数根到某个局部段的初等图，它的域和低公式码在坍塌中逐点固定。取到坍塌结构上的策略之后，再沿这张图复制。此处先对整段坍塌作构造，不把给定可数源直接认作坍塌后的整个段。

使用 [F2 6.3–6.6、7.1–2](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=63) 将 §§2–3 的有限树转到 MS 一侧。每个模型仍为实际的 MS 模型。为核对星号的度数，先看从健全整根开始的一棵树。第一次须取有限次数 $m$ 时，实际源有 $\rho_{m+1}\le c<\rho_m$。由[缺失理论的保存](MS_DIRECT_COMPARISON.md)或直接对这份缺失集合使用弱可顺从性，后继的下一投射仍至多为 $c$。以后在同一无下降尾段，临界点不小于先前的自然长度，所以不会要求更高次数。若真截短，在新的健全真段上重取次数。

若实际被作用段 $P$ 为 MS 第三型，则必有 $c<s(P)$，所以能用 [F2 7.8–9](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=69)。事实上 $c$ 是 $P$ 的基数，至多等于 $s(P)$。若相等，$P$ 以自身原始高度为 $c$ 后继。按前驱判据，当时在前驱位置选中的行段有自然长度大于 $c$，且它的 $c$ 后继等于 $P$ 的 $c$ 后继。其高度只能等于 $P$ 的高度。这又使它的自然长度等于 $c$，矛盾。压扁与原始高度间的一级差只在取得这一严格不等式后才可使用。

有限树逐步应用[单步改选](MS_CHANG_TRACE.md)即可，末节点有实际实现。现在对式 (2) 的**真段**相对化。若末模型为第三型且真段越过压扁域，先按[被动校正](MS_PASSIVE_CORRECTION.md)取得含该真段的图。于是所选段有进入原数组中真段的完全初等图。以它为新根，在第一次实际求商时，才按所需的作用段与最高许可次数使用[回溯](MS_RESURRECTION.md)。由[单棵正规树递推](MS_SURVIVAL.md)及[不可数端点](MS_COUNTABLE_TOP.md)取得所需的正规策略。再由 F2 6.5 送回指定的增强 Jensen 段。

这里若没有真正的截短，不能用相对化把一张仅有有限次数的图变成任意高次数的图。式 (2) 的严格包含性正用于此。对整段原根本身，已有原来的完整实现，无须这一轮处理。

## 5　得到的范围

任意一个给定初段，包括原来处于遮挡区间内和活动端点上的初段，都能单独取到正常 $s$ 策略。若游戏中已经给定一份允许换树的 MS 策略，同样可以在每次真正截短以前插入 §§2–3 的有限树。每次这种操作仍对应一次真截短，不会在原来无截短的尾段无限插入。极限沿未截短尾段用 [F2 6.3–4](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=59) 的直接极限对应。这里只由真实构造推出各给定段的**单树**结论，没有以此替代整个换树策略。

另一用途是判别隐藏行的自然长度。对每枚原有活动行，在其本身的高度取 $\eta$，式 (2) 将相应的 $S(M\Vert\eta)$ 放在一个 MS 真段上。原始模型的行均满足 $s(F)<\lambda(F)$，普通 MS 树的真段和像保留这个限制，见 [F2 §7.1](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheStrategies.pdf#page=64)。故隐藏行也满足这个严格不等式。不能只从原先 $D_M$ 上的可见行读出这一点。
