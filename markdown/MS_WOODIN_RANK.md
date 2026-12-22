# 只保留 $V_D$，怎样把 Woodin 见证带到真类

[分支选择](MS_BRANCH_ABSOLUTENESS.md)的完整根可能有最大基数，整份 $\mathcal P(V_D)$ 未必是根中的集合。[秩截面篇](INNER_MODEL_RANK_CODE.md)给真类模型的 $V_{D+1}$ 编码在这里不一定可用。以下将参数降到 $V_D$。关键是只让**片段**落到 $D$ 以下，完整嵌入在新的模型里重建。

## 1　高度与结论

设 $W$ 是传递集合模型，在纯集合语言中有分离、替代、良序选择和集合递归，满足 $\mathrm{ZFC}^-$。$\Omega=\operatorname{Ord}\cap W$ 为背景的不可数基数。假设 $W$ 按仓库的 [Woodin_d](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 认为 $D$ 是 Woodin。特别地 $X=V_D^W\in W$。那么存在一个 $W$ 中的序数关系 $R$，使
$$
                         J[R]^V\models\text{“}D\text{ 是 Woodin”}.
 \tag{1}
$$
结论中的 $D$ 是原序数。$D$ 在 $V$ 中可以已经不是基数。对最高基数 $D$，这里的 Woodin 条件只对每个已在 $W$ 中的 $A\subseteq X$ 分别取证。

## 2　先把新模型的低集合放回旧模型

在 $W$ 中对 $X$ 取双射 $f:a\to X$，用 $R\subseteq a^2$ 编码隶属。令 $K=J[R]^V$。按[序数关系的恢复](INNER_MODEL_RANK_CODE.md)，$K$ 能坍塌这个码，故 $X\in K$。对每个 $\tau<\Omega$，$J_\tau[R]^V=J_\tau[R]^W\in W$，因为这里仅需 $W$ 内的集合递归。尚不能据此断言 $K\subseteq W$。

**小截面。** 若 $A\subseteq X$ 且 $A\in K$，则 $A\in W$。取足够高的带谓词 Jensen 层含 $X,A,a,R$。取其初等壳，逐点放入 $X$、$a$ 的元素和 $R$ 的传递闭包，另放入 $X,A,a,R$ 自身。它的大小至多 $\max(\omega,|a|^V)<\Omega$。坍塌固定这些对象，因为 $X$ 传递、$A\subseteq X$、$R$ 的坐标都已固定。由[带谓词的一级凝聚](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaCondensation.lean)，所得是 $J_\tau[R]$，其中 $\tau<\Omega$。这里拉回谓词仍是整个 $R$，且可先选极限层包含所有运算所需的有限历史。因此 $A$ 已在 $W$ 中。这里只用 $\Omega$ 大于壳的基数且为初始序数。更精确地，能在 $W$ 中把 $J[R]$ 作到每个 $\tau<(\max(\omega,|a|^V)^+)^V$ 就够。

由此对秩作归纳。$X$ 的每个元素在 $K$ 中仍有原秩。反向若 $y\in V_D^K$，则其所有成员按归纳已在 $X$ 中，小截面给 $y\in W$，所以 $y\in X$。得
$$
 V_D^K=X,\qquad \mathcal P(X)\cap K\subseteq W .
 \tag{2}
$$
$K$ 中将 $D$ 压小或短共尾到 $D$ 的图，按有序对编码是 $X$ 的子集，故不存在。对 $\lambda<D$，两边的 $\lambda$ 子集完全相同，$W$ 中将其编号到小于 $D$ 的序数上的图秩小于 $D$，已在 $X$ 中。故 $K$ 也认为 $D$ 不可达。

## 3　一次只取秩低于 $D$ 的表

固定 $A\in K$、$A\subseteq X$。由 (2)，$A\in W$。在 $W$ 中取同时适用于所有高度的临界点 $\mu<D$。给定 $\xi<D$，令 $\gamma=\max(\xi,\mu)+1<D$，对 $\gamma$ 取真实见证
$$
 e:(X,\in,A)\longrightarrow(Y,\in,B),\qquad
 e(\mu)>\gamma,\quad V_\gamma^W\subseteq Y,\quad
 A\cap V_\gamma^W=B\cap V_\gamma^W .
$$
置 $I=V_\gamma^W$、$Z=V_\mu^W$。$Y$ 传递，故 $I\subseteq e(Z)$。确实 $e(Z)$ 是 $Y$ 中高度为 $e(\mu)$ 的秩段，而 $I$ 的每个元素已在 $Y$ 中且秩更小。

让支撑直接取 $I$ 中元素的有限元组，允许重复。定义
$$
 E=\{(a,S):\exists n<\omega\
       (a\in I^n,\ S\subseteq Z^n,\ S\in X,\ a\in e(S))\}.
 \tag{3}
$$
这是一份 $W$ 中的集合，且 **$E\in X$**。因为 $I,Z$ 的高度有界于 $D$，有限序列、有限幂的子集以及整张表的秩都受 $\gamma+\omega+\omega<D$ 控制。全部所需幂集已在 $X$ 中。反之，$e$ 和 $B$ 无须属于 $X$，甚至无须属于 $K$。以实际的低秩对象作坐标，使下一步直接命中所需传递集，无须在目标中选择 $V_\xi$ 的统一序数枚举。

## 4　用原表在 $K$ 中取集合超幂

因为 $E,I,Z,X,A$ 均在 $K$，可对集合结构 $(X,\in,A)$ 取如下商。代表为 $(a,g)$，$a\in I^n$，$g:Z^n\to X$ 且 $g\in X$。比较时连接支撑，按位置投影。空支撑给常值。对固定公式 $\varphi$，将输入统一到 $Z^m$，令
$$
 S_\varphi=\{u\in Z^m:(X,\in,A)\models
       \varphi(g_1(u_1),\ldots,g_k(u_k))\}.
$$
这个集合在 $K$ 中由相对化得到，且秩低于 $D$，故属于 $X$。真值由 $(a,S_\varphi)\in E$ 判定。该说法在外部等价于
$$
 (Y,\in,B)\models \varphi(e(g_1)(a_1),\ldots,e(g_k)(a_k)).
 \tag{4}
$$
理由是 $S_\varphi$ 在 $(X,\in,A)$ 中由逐点等价式刻画。送出这条公式再代入 $a$ 即得 (4)。这一步不要求 $A\in X$。它也证明了换用共同支撑的相容性、等号同余及谓词判定的一致性。

在 $K$ 中作 Łoś 归纳。存在步在 $X$ 的一个良序中选最早真见证，余点补空。定义域 $Z^m$ 大小小于 $D$，由 $K$ 中 $D$ 的正则性，所有值的秩有共同的严格上界，故函数图属于 $X$。这是不能只从 (4) 的原子部分略去的闭包步骤。外部求值
$$
                    [a,g]\longmapsto e(g)(a)
$$
把商的隶属送进实际传递集 $Y$，所以商确实良基。于是 $K$ 也认为商良基，在 $K$ 中取传递坍塌，得到
$$
 j:(X,\in,A)\to(N,\in,C),\qquad
 k:(N,\in,C)\to(Y,\in,B),\quad kj=e .
$$
其中仅 $j,N,C$ 要求在 $K$ 中。$k$ 是外部的求值因子。

## 5　逐个核对 Woodin 见证

1. $k$ 保持隶属且 $N,Y$ 传递，故 $\operatorname{rank}(u)\le\operatorname{rank}(k(u))$。由 $Y\subseteq X$ 得 $N\subseteq X$。另一方面每个 $\alpha<D$ 都有 $\alpha\le j(\alpha)$，由传递性得 $D\subseteq N$。
2. 对每个 $z\in I$，以单坐标 $(z)$ 及恒等投影得到 $k$ 的原像。因 $I$ 传递，秩归纳给出 $I\subseteq N$ 且 $k$ 在 $I$ 上逐点恒等。归纳步中，原像多出的成员将被送到 $z$ 的某成员，由单射和归纳假设排除。
3. 对 $\alpha<\mu$，$k(j(\alpha))=e(\alpha)=\alpha=k(\alpha)$，故 $j(\alpha)=\alpha$。若 $j(\mu)\le\xi$，则 $k$ 固定它，违反 $e(\mu)>\gamma$。同理 $j(\mu)\ne\mu$。所以 $j$ 的临界点是 $\mu$，且 $j(\mu)>\xi$。
4. $k$ 在 $V_\xi$ 上恒等，故 $C\cap V_\xi=B\cap V_\xi=A\cap V_\xi$。由集合结构满足关系的绝对性，$j$ 在 $K$ 中是所需的带谓词初等图。

以上逐项给出 [Wd_witness_d](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 的数据。$\mu$ 是选取 $\xi$ 以前已经固定的同一个序数。每一次的 (3) 可以不同，但都属于 $X$，所以 $K$ 逐个高度确有见证。对 $A$ 全称化即得 (1)。

**结论的使用。** 在没有带 Woodin 基数的真类内模型时，任一满足 §1 高度条件的完整根均无 Woodin。这一步不需要先讨论 $D$ 以上是否仍有活动行。对壳中变小的根，若其高度已经不是背景基数，则沿取得该根的初等图传递无 Woodin 性，不能把 §2 的大小估计直接套到坍塌后的高度。
