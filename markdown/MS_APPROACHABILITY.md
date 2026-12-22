# 从首次坍缩的部分图到截止前可读的截面

在[正确计算一个后继的前鼠](MS_COVER_ROUTE.md)中，对每个相关的局部后继 $\nu$，将得到一条序型至多 $\kappa$ 的闭无界集 $A_\nu$，它的每个真初段都在 $J_\nu$ 中。不同 $\nu$ 的选择可以彼此独立。最后只需用出现位置重编号，即可套用[排程定理 7.1](MAD_DEADLINE.md)。这里没有推出[宽度一方阵](MS_SQUARE.md)。

## 1　两种来源，同一组部分图

令 $\kappa>\omega_1$，$\theta=(\kappa^+)^W$。在 $W$ 中取[首次坍缩篇 §1](MS_FIRST_COLLAPSE.md)的 club $\Gamma$，要求 $\nu\in\Gamma$ 为更早宏层的极限。置 $L=J_\nu$，$M=J_\beta$ 为首次坍缩的前驱载体，其中 $\nu\le\beta<\theta$。在所有非零 $\xi<\nu$ 处 $L$ 已含一张 $\kappa\to\xi$ 满射。另固定 $L$ 中一张 $\kappa^2\to\kappa$ 的单射。

以下要用按良序递增的部分图 $f_s\in M$，满足
$$
 f=\bigcup_s f_s:\kappa\rightharpoonup\nu,\qquad
 \sup\operatorname{ran}f=\nu .
 \tag{1.1}
$$
对每个 $p$，站序的闭初段 $I_p=\{s:s\preceq p\}$、该段上的序关系和
$$
 G_p=\{(s,i,y):s\preceq p,\ f_s(i)=y\}
 \tag{1.2}
$$
都须属于 $M$。只给各个 $f_s\in M$ 不能推出最后一条。

* [首次坍缩篇 §5](MS_FIRST_COLLAPSE.md)从一次实际的坍缩给出 (1.1)–(1.2)。正次数时 $s$ 是低一级理论的序数界，(1.2) 是[一次回读所有早期站](MS_THEORY_TABLES.md)的式 (4)。第零次和压扁界过低的第三型用 §3 的成功包。
* 若直接采用 [Schimmerling，p. 4](https://arxiv.org/pdf/math/9702205#page=4) 对 $N(\nu)$ 的结论，则在 $L\subseteq |N|\subseteq M$ 的可顺从 Jensen 结构 $N$ 上已有 $\Sigma_1$ 定义的 (1.1)。用 §3 的成功包同样得到 (1.2)。这个版本也可用于[单测度的排程](DJ_SINGULAR_LISTS.md)，那里只需把最后的有界子集论证换成相应的低段计算。

## 2　前驱层给出的两个限制

**引理 2.1。** $M$ 中每个 $\kappa$ 子集都在 $L$ 中。若 $\epsilon<\nu$，则 $M$ 中每个 $\epsilon$ 的子集也在 $L$ 中。

**证明。** 若 $x\subseteq\kappa$ 首次出现在 $J_\xi^+$，其中 $\nu\le\xi<\beta$，可接受性在这一层给出从 $\kappa$ 到前一层序数高度的满射。将过大的输出改为 $0$ 即得满射到 $\nu$，与首次坍缩的选择矛盾。因此第一项成立。对非零 $\epsilon<\nu$ 在 $L$ 取满射 $e:\kappa\to\epsilon$。$x\subseteq\epsilon$ 在 $M$ 中就有 $e^{-1}[x]\in M$，由第一项属于 $L$，再取 $e$ 像即可。零的情形直接成立。这也可看作 Zeman Lemma 1.1.5 的特例。$\square$

**引理 2.2。** $M$ 中没有定义域包含于 $\kappa$、值在 $\nu$ 内且无界的函数图。

**证明。** 若 $\beta=\nu$，函数的值域和序数值的并仍在该层，不能给出它自己的序数高度。若 $\beta>\nu$，$J_\nu$ 已是 $M$ 的成员，其规范良序在 $M$ 中有图。可以在 $M$ 中一次形成给每个非零 $\xi<\nu$ 选取一张 $e_\xi:\kappa\to\xi$ 的表。具体在 $\nu\times L$ 上取满足满射条件且在 $L$ 的规范序中最小的项，对 $L$ 的搜索已有集合界。若 $g$ 是反例，映射
$$
 (i,t)\longmapsto e_{g(i)}(t)
$$
在 $i$ 非法或 $g(i)=0$ 时补 $0$。所得图由有界分离形成，并覆盖 $\nu$，以低配对图改成 $\kappa$ 上的满射便与 $\beta$ 最小矛盾。此为 Zeman Lemma 1.1.6 证明中后继处的同一计算。$\square$

两项限制均只约束属于 $M$ 的集合，尤其没有排除外部的并图 (1.1)。

## 3　第一次成功与共尾性

**一级情形怎样取得整段记录。** 若 $f$ 在 $N$ 上有 $\Sigma_1$ 图，把输出、全部存在见证和解码记录放入一个包 $w$。用有界式 $R(i,w)$ 检验。按 $|N|$ 的端延伸规范序排列这些包。给 $p$，取包含它的有序微层，在其中截得 $I_p$ 和序图，见仓库的[规范序证书](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMacro.lean)。在 $\kappa\times I_p$ 上取每个输入最早的成功包，再在同一表中按包的位置筛选，便同时得到所有 $s\preceq p$ 的 $f_s$。可顺从性给出有界矩阵所用的谓词迹。第一个成功包若存在，在任何更大的闭初段中仍为第一个。这就证明 (1.2)。$\nu$ 恰为高度时，以序数测试筛选输出。

**一般情形。** 以下只用 (1.1)–(1.2)。对有效输入 $i$ 记 $w_i$ 为最先有 $i\in\operatorname{dom}f_s$ 的站。它可以是理论的序数界，也可以是上面的包。令
$$
 c(p)=\sup\{f_p(i)+1:i\in\operatorname{dom}f_p\}.
$$
则 $c(p)<\nu$，因为 $f_p\in M$，用引理 2.2 和 $\nu$ 为极限。若 $p\preceq q$ 则 $f_p\subseteq f_q$，故 $c(p)\le c(q)$。

所有 $w_i$ 在站序中无界，否则某一个 $f_p$ 就等于 $f$。于是存在最小的 $\rho\le\kappa$ 使
$$
 \{w_i:i<\rho,\ i\in\operatorname{dom}f\}
 \text{ 在 }\prec\text{ 中无界}.
 \tag{3.1}
$$
$\rho$ 是非零极限。加一个输入至多加一个首次成功站，不会把有界集变成无界集。这里比直接要求 $f[\rho]$ 无界多保留了一项信息，所有较小输入的**成功证书**已有共同上界。

对 $l<\rho$ 定义
$$
 a_l=\sup\{c(w_i):i<l,\ i\in\operatorname{dom}f\},\qquad
 A_\nu=\{a_l:l<\rho\}.
 \tag{3.2}
$$
由最小性选 $p$ 界住 $i<l$ 的所有首次成功站，得 $a_l\le c(p)<\nu$。该列连续非降，且共尾于 $\nu$。确实，对任给 $\xi<\nu$，先在整个 $\kappa$ 上找 $j$ 使 $f(j)>\xi$，再由 (3.1) 取 $i<\rho$ 使 $w_j\preceq w_i$。故 $a_{i+1}\ge c(w_i)>\xi$。这里允许 $j\ge\rho$，用的是整份有界计算 $f_{w_i}$，仅仅看 $f(i)$ 可能得不到这个结论。取每个值的首次出现位置知 $\operatorname{otp} A_\nu\le\rho\le\kappa$。若 $\xi<\nu$ 是值集的积点，取第一个满足 $a_l\ge\xi$ 的 $l$。它不能为后继，由连续性 $a_l=\xi$，故 $A_\nu$ 还是闭集。

## 4　每个真初段已是较早层的成员

固定 $l<\rho$，取 $p$ 界住 $i<l$ 的所有首次成功站。在同一集合内做如下计算。

1. 用 (1.2) 在 $\kappa\times I_p$ 上形成首次出现的图。对 $i<l$，它准确判定哪些输入在整个并图中有值。因为若在并图中成功而在这份表中失败，就违反 $p$ 的选取。
2. 令 $b=c(p)<\nu$。对每个 $s\in I_p$，取严格超过 $G_p$ 在 $s$ 处全部输出的最小序数，允许取 $0$ 或 $b$。这就是 $c(s)$。整张图由 $I_p\times(b+1)$ 上的有界分离给出。
3. 在 $(l+1)\times(b+1)$ 上计算每个 $j\le l$ 的 $a_j$。此时取先前 $c(w_i)$ 的最小**非严格**上界。因此
   $$
    B_l=\{a_j:j<l\}\ \in M,\qquad B_l\subseteq b+1 .
   $$
   因 $b+1<\nu$，由引理 2.1 有 $B_l\in L$。

给任意 $\xi<\nu$，取首次有 $a_l\ge\xi$ 的 $l$，则 $A_\nu\cap\xi=B_l$。因此
$$
 \forall\xi<\nu\quad A_\nu\cap\xi\in |J_\nu|.
 \tag{4.1}
$$
这是本篇的主要结论。若从并图 $f$ 中任取一条共尾列，未必有 (4.1)。若把 (4.1) 误写成 $A_\nu\cap\xi\in |J_\xi|$，就平白要求了还没证明的更早出现时间。

## 5　如何利用较晚才出现的截面

在 $W$ 中对每个宏层高度 $t<\theta$ 收集
$$
 \mathcal B_t=\{B\in |J_t|:B\subseteq t,\ \operatorname{otp}B\le\kappa\}.
$$
其余下标取空行。由于 $|J_t|$ 的基数至多 $\max(\omega,|t|)\le\kappa$，每行至多 $\kappa$ 项。$\nu$ 为极限层号，由式 (4.1)，给每个 $\xi<\nu$ 都有 $t<\nu$ 使 $A_\nu\cap\xi\in\mathcal B_t$。必要时将 $t$ 增至超过 $\xi$。这里允许 $t>\xi$。对原集合 $A_\nu$ 未得到[排程篇式 (7.1)](MAD_DEADLINE.md)的逐下标要求，但可以同时重选各无界集。

**晚出现的截面。** 在 $V$ 中，假设 $\theta=\kappa^+$ 正确，有一个 club $D\subseteq\theta$。对每个 $\nu\in\operatorname{acc}D$、$\operatorname{cf}^V\nu=\omega_1$，有无界 $A_\nu\subseteq\nu$、$\operatorname{otp}A_\nu\le\kappa$，且每个真初段都在某个 $t<\nu$ 的 $\mathcal B_t$ 中。则有 $\kappa$ 处排程和 $H_{\omega_1}(\kappa)$ 时，在 $\theta$ 处也有排程。

**证明。** 对每个 $u\in A_\nu$，用式 (4.1) 在 $u+1$ 处取得较早行上的一张表。于是满足[排程篇引理 8.1](MAD_DEADLINE.md)的 (8.1)。用首次出现的行号重编号后，每个所选新点都能读出其前缀，故同篇定理 7.1 适用。$\square$

在应用中取 $D=\Gamma$。对 $\Gamma$ 中所有 $\nu$ 在 $W$ 中选好 $A_\nu$，在这一步不按内部共尾度筛选。所有截面和其出现位置由式 (4.1) 在源中对**每个序数**给出，因此更换背景时仍可用。原有单射、秩和无界性也不变。外部选出的可数个 $u_i$ 无须共同属于 $W$。对它们只在 $V$ 中取一个严格上界 $\xi<\nu$，而这个序数已经在源中。

## 6　移植边界和与别的路线的关系

1. 首次坍缩篇已由实际前鼠的可接受性、短行编码和有限健全性推到 (1.1)–(1.2)。在这条推导中，正次数不需要先构造一级约化模型或证明它与某个特定的标准码相同。若只给一份一般的一阶图而不分解成 (1.2)，§4 的结论仍无从得出。
2. 本篇的 §3–4 可先用仓库现有 [有界选值图](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSkolem.lean)、[规范序](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMap.lean)、[有界分离](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSeparation.lean) 写出相同的集合运算。不能为一个抽象的 $N$ 新加没有真实来源的“坍缩假设”来宣告无 Woodin 分支完成。
3. [孤立指标](MS_DEADLINE.md)保留了在指定位置重算截面的性质，可与本篇交叉比较。[完整弱方阵](MS_TRACE_LISTS.md)和[宽度一的方阵](MS_SQUARE.md)另有更强结论。本文只保留排程所需的提前出现，不把可逼近性反推为这些方阵。
4. 结合[排程篇推论 5.1](MAD_DEADLINE.md) 的同一归纳，将其中奇异前驱步换成本篇 §5，便得到 $\mathfrak b=\omega_1<\mathfrak s\le\aleph_{\omega_1}$ 的 $P_{\mathfrak c}$。再按[总入口 §5](MAD_INNER_MODELS.md)处理其他大小关系，得到原稿推论 1.5 相应的 Woodin 下界。无 Woodin 到模型存在与后继正确性仍需[弱覆盖](MS_LOCAL_COVERING.md)，不能从本篇推出。
