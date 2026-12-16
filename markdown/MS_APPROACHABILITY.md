# 从局部 $\Sigma_1$ 坍缩直接得到排程所需的可逼近性

**建议的无 Woodin 应用路线。** 在正确计算 $\kappa^+$ 的 Mitchell–Steel 核心模型中，取每个局部后继 $\nu$ 的首次坍缩编码结构。把见证按规范序排列。一个给定界以前的全部见证只能算出 $\nu$ 中有界的值，据此构造一条序型至多 $\kappa$ 的共尾序列。它的每个真初段都已经出现在 $J_\nu$ 中。论文允许把初段排在它的上确界以后，只要早于 $\nu$。这个时间差使得应用不需要完整方阵。

本文是纸面推导。对[首次坍缩的局部重建](MS_FIRST_COLLAPSE.md)，已另文写出第三型的两个高度和约化时的量词下降。用的精细结构输入是可接受性、局部后继的一级坍缩以及载体上的规范序。具体来源和仍要移植的部分列在 §§1、6。以下不使用中间超幂的比较、第三型补全或强方阵，也不声称这个推论在文献中首次出现。若目标包括原稿引理 9.3 本身，仍须[另证宽度一](MS_SQUARE.md)。

## 1　局部数据来自哪里

先在 $K_*=L[\vec E]$ 内作数学。固定无限极限基数 $\kappa>\omega_1$，$\theta=\kappa^+$。若 $\kappa$ 在背景 $V$ 中奇异，它在 $K_*$ 中一定是极限基数，未必仍奇异。以下两种情形统一处理。

跟随 [Schimmerling，预印本第 4 页](https://arxiv.org/pdf/math/9702205#page=4)，取 $\Gamma$ 为 $\theta$ 中局部后继的充分晚的 club。给 $\nu\in\Gamma$，$J_\nu$ 认为 $\kappa$ 是最大基数。取 $\beta=\beta(\nu)$ 最小，使得 $J_{\beta+1}$ 中有一张 $\kappa\to\nu$ 的满射。这里沿用原文的前鼠层编号。记
$$
 L=|J_\nu|,\qquad M=|J_\beta| .
$$
竖线在此指载体。$L\subseteq M$，允许 $\beta=\nu$。对每个 $0<\xi<\nu$，$L$ 已含一张 $\kappa\to\xi$ 的满射。截掉有界部分，预先使 $\kappa^2$ 到 $\kappa$ 的一张配对单射也在 $L$ 中。存在共同界是因为该图可在 $H_\theta^{K_*}$ 中取到。

**实际用到的结构。** 取该文的 $N=N(\nu)$。若 $J_\nu$ 是第三型活动层，取未压扁的 $J_\nu$。否则取首次投射到 $\kappa$ 的次数 $n$ 之前的 $\Sigma_{n-1}$ 编码结构。这里用到以下三点。

* $N$ 是可顺从的 Jensen 结构，$L\subseteq |N|\subseteq M$。带额外谓词的有界公式在任意已有集合上可以作分离。原文的编码结构使用前驱模型的投射初段。投射尚未降至 $\kappa$ 时，投射高度若低于 $\nu$ 就会在 $\kappa$ 与 $\nu$ 之间出现另一个基数。这样的基数不可能存在，因为每张相应满射已在 $L$ 中。第三型若直接使用压扁结构，则高度可能只有 $\kappa$，所以原文在这里专门改用未压扁层。
* $\nu$ 在 $N$ 上被 $\Sigma_1$ 坍缩。只消费其中一张带有限参数的、图由一个存在块和有界核对式给出的偏函数
  $$
   f:\kappa\rightharpoonup \nu,\qquad \sup\operatorname{ran}f=\nu .
   \tag{1.1}
  $$
  满射当然足够。若定义域先写成自然数和 $\kappa$ 的有限元组，用同一个低配对图和有限计算记录改成单个坐标。无需 $f\in |N|$。原文第 4 页在引入 $N(\delta)$ 后明确给出可顺从性和 $\Sigma_1$ 坍缩，早于对 $\Gamma$ 的分类。
* $|N|$ 的规范良序 $\prec$ 是端延伸的。对每个 $p\in |N|$，$T_p=\{w:w\preceq p\}$ 及 $\prec$ 在 $T_p$ 上的限制都是 $|N|$ 的成员。取包含 $p$ 的一个有序微层，其序图在本层中，按序图截断即可。这一步只需按底层 $J$ 层级生成的规范序，不把所有额外谓词都并进构造底层的谓词中。可以对照仓库 [`ja_order_cover_l` 及局部序证书](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMacro.lean)。若使用多个有穷谓词，按编号带标签取迹。

关于可接受性和投射段，可对照 Zeman，[Inner Models and Large Cardinals](https://doi.org/10.1515/9783110857818) §§1.1–1.2、1.5，尤其第 4–7、18–19 页。这里用的是可接受 Jensen 结构的基本事实，没有把 Zeman 的 Jensen 扩张子索引套到 Mitchell–Steel 序列上。

## 2　前驱层给出的两个限制

**引理 2.1。** $M$ 中每个 $\kappa$ 子集都在 $L$ 中。若 $\epsilon<\nu$，则 $M$ 中每个 $\epsilon$ 的子集也在 $L$ 中。

**证明。** 若 $x\subseteq\kappa$ 首次出现在 $J_{\xi+1}$，其中 $\nu\le\xi<\beta$，可接受性在这一层给出从 $\kappa$ 到前一层序数高度的满射。将过大的输出改为 $0$ 即得满射到 $\nu$，与首次坍缩的选择矛盾。因此第一项成立。对非零 $\epsilon<\nu$ 在 $L$ 取满射 $e:\kappa\to\epsilon$。$x\subseteq\epsilon$ 在 $M$ 中就有 $e^{-1}[x]\in M$，由第一项属于 $L$，再取 $e$ 像即可。零的情形直接成立。这也可看作 Zeman Lemma 1.1.5 的特例。$\square$

**引理 2.2。** $M$ 中没有定义域包含于 $\kappa$、值在 $\nu$ 内且无界的函数图。

**证明。** 若 $\beta=\nu$，函数的值域和序数值的并仍在该层，不能给出它自己的序数高度。若 $\beta>\nu$，$J_\nu$ 已是 $M$ 的成员，其规范良序在 $M$ 中有图。可以在 $M$ 中一次形成给每个非零 $\xi<\nu$ 选取一张 $e_\xi:\kappa\to\xi$ 的表。具体在 $\nu\times L$ 上取满足满射条件且在 $L$ 的规范序中最小的项，对 $L$ 的搜索已有集合界。若 $g$ 是反例，映射
$$
 (i,t)\longmapsto e_{g(i)}(t)
$$
在 $i$ 非法或 $g(i)=0$ 时补 $0$。所得图由有界分离形成，并覆盖 $\nu$，以低配对图改成 $\kappa$ 上的满射便与 $\beta$ 最小矛盾。此为 Zeman Lemma 1.1.6 证明中后继处的同一计算。$\square$

注意反设的否定只对**实际在 $M$ 中**的图成立。式 (1.1) 是在 $N$ 上可定义的图，恰好能越过这个限制。

## 3　用有界见证包测量进度

将式 (1.1) 的输出、全部存在量词的见证及解码资料放进一个固定有限元组 $w$。写 $R(i,w)$ 表示该包通过有界核对，$y(w)$ 为其输出。固定的结构参数省略。对合法输入 $i$，记 $w_i$ 为 $\prec$ 最小的成功包。未定义的输入没有 $w_i$。这些选择在构造方阵的外层 $K_*$ 中进行。

对 $p\in |N|$，只允许使用 $T_p$ 中的包，记得到的函数为 $f_p$。它是 $|N|$ 的成员。事实上用 $\kappa\times T_p$ 上的有界分离找出成功包，以局部序图选最小，再取输出坐标。变量读取只需投影给定的有限记录。所有额外谓词都可以在已给出的传递容器上切取。这个构造不需要把 $\nu$ 本身当作 $N$ 的实参，在 $\beta=\nu$ 时同样可用。

令
$$
 c(p)=\sup\{f_p(i)+1:i\in\operatorname{dom}f_p\}.
$$
则 $c(p)<\nu$，因为 $f_p\in M$，用引理 2.2 和 $\nu$ 为极限。若 $p\preceq q$ 则 $f_p\subseteq f_q$，故 $c(p)\le c(q)$。同一个输入的第一份成功包在更长的初段内不会改变。

所有 $w_i$ 在 $\prec$ 中无界，否则某一个 $f_p$ 就等于 $f$。于是存在最小的 $\rho\le\kappa$ 使
$$
 \{w_i:i<\rho,\ i\in\operatorname{dom}f\}
 \text{ 在 }\prec\text{ 中无界}.
 \tag{3.1}
$$
$\rho$ 是非零极限。加一个输入至多加一个最小包，不会把有界集变成无界集。这里比直接要求 $f[\rho]$ 无界多保留了一项信息，所有较小输入的**成功证书**已有共同上界。

对 $l<\rho$ 定义
$$
 a_l=\sup\{c(w_i):i<l,\ i\in\operatorname{dom}f\},\qquad
 A_\nu=\{a_l:l<\rho\}.
 \tag{3.2}
$$
由最小性选 $p$ 界住 $i<l$ 的所有成功包，得 $a_l\le c(p)<\nu$。该列连续非降，且共尾于 $\nu$。确实，对任给 $\xi<\nu$，先在整个 $\kappa$ 上找 $j$ 使 $f(j)>\xi$，再由 (3.1) 取 $i<\rho$ 使 $w_j\preceq w_i$。故 $a_{i+1}\ge c(w_i)>\xi$。这里允许 $j\ge\rho$，用的是整份有界计算 $f_{w_i}$，仅仅看 $f(i)$ 可能得不到这个结论。取每个值的首次出现位置知 $\operatorname{otp} A_\nu\le\rho\le\kappa$。

## 4　每个真初段已是较早层的成员

固定 $l<\rho$，取 $p$ 界住 $i<l$ 的成功包。以下所有计算都在同一个集合界内做，无须对 $N$ 使用替代公理。

1. 在 $\kappa\times T_p$ 上形成最小成功记录表 $G$。它给出全部 $f_p$ 的计算。限制到第一坐标小于 $l$ 时，$G$ 已给出这些输入在**整个** $N$ 上的成功与失败。若漏掉一个实际成功者，其最小包就会违反 $p$ 的界。
2. 令 $b=c(p)<\nu$。对每个 $w\in T_p$，用 $G$ 中第二坐标不晚于 $w$ 的行，取严格超过这些行全部输出的最小序数，允许取 $0$ 或 $b$。这就是 $c(w)$。整张图由 $T_p\times(b+1)$ 上的有界分离给出。
3. 再在 $(l+1)\times(b+1)$ 上计算每个 $j\le l$ 的 $a_j$。这里取的是先前 $c(w_i)$ 的最小**非严格**上界。由上两步，得到的是真实的 $a_j$。因此
   $$
    B_l=\{a_j:j<l\}\ \in |N|\subseteq M,\qquad B_l\subseteq b+1 .
   $$
   因 $b+1<\nu$，由引理 2.1 有 $B_l\in L$。

给任意 $\xi<\nu$，取首次有 $a_l\ge\xi$ 的 $l$，则 $A_\nu\cap\xi=B_l$。因此
$$
 \forall\xi<\nu\quad A_\nu\cap\xi\in |J_\nu|.
 \tag{4.1}
$$
这是本篇的主要结论。若只从 $N$ 上可定义的 $f$ 得到一条任意共尾列，未必有 (4.1)。若把 (4.1) 误写成 $A_\nu\cap\xi\in |J_\xi|$，就平白要求了还没证明的更早出现时间。

## 5　如何利用较晚才出现的截面

在 $K_*$ 中对每个 $t<\theta$ 收集
$$
 \mathcal B_t=\{B\in |J_t|:B\subseteq t,\ \operatorname{otp}B\le\kappa\}.
$$
由于 $|J_t|$ 的基数至多 $\max(\omega,|t|)\le\kappa$，每行至多 $\kappa$ 项。$\nu$ 为极限层号，由式 (4.1)，给每个 $\xi<\nu$ 都有 $t<\nu$ 使 $A_\nu\cap\xi\in\mathcal B_t$。必要时将 $t$ 增至超过 $\xi$。这里允许 $t>\xi$，因此并未得到[排程篇式 (7.1)](MAD_DEADLINE.md) 中逐个下标的等式。需要用下面这个稍弱的版本。

**晚出现的截面。** 在 $V$ 中，假设 $\theta=\kappa^+$ 正确，有一个 club $D\subseteq\theta$。对每个 $\nu\in\operatorname{acc}D$、$\operatorname{cf}^V\nu=\omega_1$，有无界 $A_\nu\subseteq\nu$、$\operatorname{otp}A_\nu\le\kappa$，且每个真初段都在某个 $t<\nu$ 的 $\mathcal B_t$ 中。则有 $\kappa$ 处排程和 $H_{\omega_1}(\kappa)$ 时，在 $\theta$ 处也有排程。

**证明。** 按[排程篇 §7](MAD_DEADLINE.md)取 $e,r,g_v,\pi$，把其中的 $\lambda$ 改记为 $\kappa$。第 $\beta$ 块仍遍历所有 $t<e(\beta)$ 和 $B\in\mathcal B_t$，按该篇式 (7.2) 制表。若 $\sup X=\kappa\cdot\gamma$ 是跨块截止点，令 $\nu=e(\gamma)$。对升序的 $x_i\in X$，取递增的 $u_i\in A_\nu$ 满足 $x_i<\kappa\cdot r(u_i)$，以秩和 $g_{r(u_i)}(x_i)$ 编号。用相遇族选出无限多个命中，相关的 $u_i$ 可数且在 $\nu$ 中有界。选 $\xi<\nu$ 严格超过它们。先令 $B=A_\nu\cap\xi$，再选使 $B\in\mathcal B_t$ 的 $t<\nu$。最后取 $\beta<\gamma$ 满足 $\max(\xi,t)<e(\beta)$。所选端点在 $B$ 上的秩与在 $A_\nu$ 上相同，故所有对应的 $x_i$ 都在该块预排的同一张表中。又 $\beta+1<\gamma$，所以按时完成。$\square$

在应用中取 $D=\Gamma$。每个相关 $\nu$ 的无界集 $A_\nu$ 在 $K_*$ 中已选好。所有截面和其出现位置由式 (4.1) 在源中对**每个序数**给出，因此更换背景时仍可用。原有单射、秩和无界性也不变。外部选出的可数个 $u_i$ 无须共同属于 $K_*$。对它们只在 $V$ 中取一个严格上界 $\xi<\nu$，而这个序数已经在源中。

## 6　移植边界和与别的路线的关系

1. 直接引用可接受性和 [S 第 4 页](https://arxiv.org/pdf/math/9702205#page=4) 对 $N(\nu)$ 的结论，可从正确后继走到论文应用。要从前鼠定义独立重建，还须给出首次有限投射到 $\kappa$ 的存在、相应编码结构载体的上下界、可顺从性以及严格 $\Sigma_1$ 坍缩的证书。只给一个全层一阶可定义的满射，不足以在 §3 做有界见证搜索。第三型只需原始未压扁层的这些性质，不需要辨认一次中间超幂的补全。
2. 本篇的 §3–4 可先用仓库现有 [有界选值图](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSkolem.lean)、[规范序](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMap.lean)、[有界分离](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSeparation.lean) 写出相同的集合运算。不能为一个抽象的 $N$ 新加没有真实来源的“坍缩假设”来宣告无 Woodin 分支完成。
3. [孤立指标](MS_DEADLINE.md)保留了在指定位置重算截面的性质，可与本篇交叉比较。[完整弱方阵](MS_TRACE_LISTS.md)和[宽度一的方阵](MS_SQUARE.md)另有更强结论。本文只保留排程所需的提前出现，不把可逼近性反推为这些方阵。
4. 结合[排程篇推论 5.1](MAD_DEADLINE.md) 的同一归纳，将其中奇异前驱步换成本篇 §5，便得到 $\mathfrak b=\omega_1<\mathfrak s\le\aleph_{\omega_1}$ 的 $P_{\mathfrak c}$。再按[总入口 §5](MAD_INNER_MODELS.md)处理其他大小关系，得到原稿推论 1.5 相应的 Woodin 下界。无 Woodin 到模型存在与后继正确性仍需[弱覆盖](MS_LOCAL_COVERING.md)，不能从本篇推出。
