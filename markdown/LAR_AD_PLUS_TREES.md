# 一个连续原像测试与全部小力迫的互补树

[回到主证明](LAR_AD_PLUS.md) · [同实数模型之间的下传](LAR_AD_PLUS_TRANSFER.md)

本篇只用 ZFC。设 $\vec\delta=\langle\delta_n:n<\omega\rangle$ 是严格递增的无限基数列，$\lambda=\sup_n\delta_n$ 为强极限基数。主证明中 $\delta_n$ 是 Woodin 基数。令 $B=\omega^\omega$。所有序列空间的字母表都取离散拓扑。

## 1. 精确的局部条件

称 $T,S$ 是 $A\subseteq B$ 的一对 **$<\lambda$ 互补树**，若在地模型 $p[T]=A$、$p[S]=B\setminus A$，且对于地模型中每个满足 $|\mathbb P|<\lambda$ 的偏序，力迫后两棵旧树的投影仍互补，覆盖扩张的全部实数。这里 $p[T]$ 表示有一条配对分支的第一坐标所成的集合。树的辅助字母表为良序集。

本文严格使用 $|\mathbb P|<\lambda$。这与 [Steel，定义 1.14 至 1.16](https://math.berkeley.edu/~steel/papers/dm.pdf#page=6) 的 $\mathrm{UB}_\lambda$ 一致。它不要求任意**大小等于** $\lambda$ 的偏序也被同一对树覆盖。

**定理 T。** 可以固定一个与 $A$ 无关的非扩张映射
$$
 U_{\vec\delta}:\lambda^\omega\longrightarrow B,
$$
使下列条件等价。“非扩张”指输入的前 $m$ 位相同，输出的前 $m$ 位也相同。

1. $A\in\mathrm{UB}_\lambda$。
2. 对每个有大小 $<\lambda$ 的 $\pi$-基的拓扑空间 $X$ 和每个连续 $g:X\to B$，$g^{-1}[A]$ 有 Baire 性质。$\pi$-基为一族非空开集，每个非空开集包含其中一员。
3. 对所有 $n$ 和所有非扩张 $g:\delta_n^\omega\to B$，$g^{-1}[A]$ 有 Baire 性质。
4. $U_{\vec\delta}^{-1}[A]$ 有 Baire 性质。
5. $A$ 有一对 $<\lambda$ 互补树，且两棵树都可以取在 $\omega\times\lambda$ 上。

这是局部泛 Baire 条件的一个具体表示。经典拓扑和力迫刻画见 Feng、Magidor、Woodin 的 [Universally Baire sets](https://doi.org/10.1007/978-1-4613-9754-0_15)。以下直接证明所列版本，包括奇异 $\lambda$ 的量词和统一码界。

## 2. 从互补树到连续原像

证明 $1\Rightarrow2$。空空间直接成立。用 $\pi$-基中的开集作条件，包含越小越强，必要时添上 $X$ 作顶元。两条件相容当且仅当相交，因为非空开交含有基条件。

泛型滤子给出一个实数名 $\dot y$。对每个 $m$，那些 $g$-像落在一根长 $m$ 的基本柱中的条件稠密。这由连续性及 $\pi$-基的定义得到。相容条件决定的有限串相容，故得到全长实数。此处不要求泛型滤子在原空间中有交点。

由互补性和最大值原理，选择一个名字给出符号及 $\dot y$ 在有该符号的树上的分支。对每个 $m$，取一条极大反链，成员决定符号及分支的前 $m$ 位，而且其 $g$-像落在对应的实数柱内。满足这些要求的条件稠密。每条反链的并是稠密开集，反链中各条件两两不交。

令 $C$ 为这些稠密开集的交，令 $O$ 为第零条反链中决定正号的开集的并。对 $x\in C$，各反链中含 $x$ 的条件唯一，任意有限多个相容。它们的决定值给出同号的一致分支，第一坐标恰为 $g(x)$。地模型中两棵树准确表示 $A$ 及其补集，故
$$
 g^{-1}[A]\mathbin{\triangle}O\ \subseteq\ X\setminus C .
$$
右侧是第一纲集。这里不假定 $X$ 是 Baire 空间。

$2\Rightarrow3$ 由有限柱基的大小为 $\delta_n$ 立即得到。

## 3. 一次同时测试所有非扩张映射

非扩张映射 $g:\mu^\omega\to B$ 由表
$$
 b_g:\mu^{<\omega}\setminus\{\varnothing\}\to\omega,\qquad
 g(x)(i)=b_g(x\upharpoonright(i+1))
$$
给出。在任意力迫扩张中，这张地面表也解释新输入。固定 $\mu=\delta_n$ 时所有表至多有 $2^\mu$ 张。由强极限性，所有三元组
$$
 (n,b_g,a),\qquad a<\delta_n,
$$
合起来恰有 $\lambda$ 个。固定从 $\lambda$ 到这些三元组的双射，并固定逐个字母的满射 $r_n:\lambda\to\delta_n$，例如将超出 $\delta_n$ 的字母送到零。

对首字母 $i$ 编码 $(n,b_g,a)$ 的输入，定义
$$
 U_{\vec\delta}(i^\frown z)=g\bigl(a^\frown(r_n\circ z)\bigr).
\tag{T1}
$$
这里 $i^\frown z$ 表示单个字母与长列的连接。把第一个输入字母 $a$ 与标签放在一起，保证输出第一位只依赖输入第一位。由此 $U_{\vec\delta}$ 非扩张。

证明 $3\Rightarrow4$。在标签 $i$ 对应的开闭块内，(T1) 的内层映射是到 $\delta_n^\omega$ 的连续开映射，其像是开闭柱 $[a]$。连续开映射下无处稠密集的原像无处稠密，故该块内的原像有 Baire 性质。用选择公理同时取得各块的开集和无处稠密例外列。将各开集取并，将每条列中同一序号的例外集取并。后者仍无处稠密，因为可以先把非空开集缩到某一开闭块。合并后仍只有 $\omega$ 层例外。

反向证明不需要把大空间的 Baire 性质沿满射降到小空间。我们直接用大空间的这一份见证构造树。

## 4. 由一份 Baire 性质见证造树

记 $U=U_{\vec\delta}$。假定第 4 条，取开集 $O$ 和稠密开集列 $\langle D_j:j<\omega\rangle$，使
$$
 C=\bigcap_{j<\omega}D_j,\qquad
 x\in C\ \Longrightarrow\ \bigl(U(x)\in A\ \longleftrightarrow\ x\in O\bigr).
\tag{T2}
$$
这是地模型的断言。对每个开集 $W$ 取码 $w=\{s:[s]\subseteq W\}$。分别记 $O,D_j$ 的码为 $o,d_j$。在扩张中用 $\widehat W=\{x:\exists m\ x\upharpoonright m\in w\}$ 解释开集。每个 $d_j$ 是有限串序中的稠密向延长封闭集。这一性质只涉及旧有限串。

取两棵树。正树分支由三元组 $(y,x,h)\in B\times\lambda^\omega\times\omega^\omega$ 给出，要求
$$
 y=U(x),\qquad
 x\upharpoonright h(0)\in o,\qquad
 \forall j\ x\upharpoonright h(j+1)\in d_j .
$$
负树保留首尾两项，将中间一项改为 $\forall m\ x\upharpoonright m\notin o$。

这些是闭条件。精确地，在长 $k>0$ 的节点上用 $U$ 的有限表核对前 $k$ 位。对已写出的每个 $h(i)\le k$ 核对相应前缀，$i=0$ 只在正树核对。负树另核对所有 $m\le k$ 的前缀不在 $o$。若 $h(i)>k$，该项检查延到长度足够的节点。取空串为根。每一项最终都会被检查，所以在任何扩张中分支描述都保持成立。用地模型固定的 $\lambda\times\omega\cong\lambda$ 编码辅助坐标 $(x,h)$，分别得到 $T,S$。

在地模型，(T2) 排除了两棵树把实数投到错误一侧的可能。反过来，每个 $y\in B$ 在某个完整标签块上是 $U$ 的常值，因为表中包括所有常值映射。稠密开集列的交在该块中非空，逐步延长有限串便能构造一点。对这一点取达到各要求的最小长度，得到正确一侧的分支。因此
$$
 p[T]=A,\qquad p[S]=B\setminus A.
$$

在地模型中，将两树沿第一坐标同步所得的纤维积树无枝。由 ZFC，它有一个向序数严格下降的秩函数。此函数在任意集合力迫扩张中仍排除共同分支。因此余下只需证明覆盖性。

## 5. 为什么小力迫的每个新实数都被覆盖

固定偏序 $\mathbb P$，$|\mathbb P|<\lambda$。固定条件 $p$ 及名字 $\dot y$，使得 $p\Vdash\dot y\in\omega^\omega$。取 $n$ 使 $\mu=\delta_n\ge|\mathbb P|$。在地模型中沿 $\mu^{<\omega}$ 递归造条件 $p_s$ 和串 $t_s$。

* $p_{\varnothing}=p$，$|t_s|=|s|$，$p_s\Vdash\dot y\upharpoonright |s|=\check t_s$。
* $\langle p_{s^\frown a}:a<\mu\rangle$ 枚举 $p_s$ 下所有判定下一位的延伸，可有重复。它们在 $p_s$ 下稠密。对应的 $t_{s^\frown a}$ 延长 $t_s$。

这些串给出一个地面非扩张映射 $g$，满足 $g(x)\upharpoonright m=t_{x\upharpoonright m}$。取任意含 $p$ 的泛型滤子 $G$。由第一层的稠密性，取 $a<\mu$ 使 $p_{\langle a\rangle}\in G$，再取首字母 $i$ 编码 $(n,b_g,a)$。

对每个延长 $\langle i\rangle$ 的串 $s$，令 $\bar s$ 的首位为 $a$，其余位逐个施加 $r_n$，并写 $q_s=p_{\bar s}$。于是 $q_{\langle i\rangle}\in G$，$q_s$ 强迫 $\dot y$ 的相应初段等于 $U$ 的表在 $s$ 上给出的初段。因 $r_n$ 满射，所有 $q_{s^\frown b}$ 在 $q_s$ 下稠密。

**稠密提升。** 对任意这样的地面有限串 $s$ 和任意 $j$，集合
$$
 \{q_t:s\subsetneq t,\ t\in d_j\}
$$
在 $q_s$ 下稠密。给定 $r\le q_s$，先选 $b$ 使 $q_{s^\frown b}\le r$，再把 $s^\frown b$ 延长到 $d_j$ 中的 $t$ 即可。若 $q_s\in G$，则 $G$ 命中这个地面稠密要求。

在扩张中从 $\langle i\rangle$ 开始，递归取严格变长的串，使对应条件属于 $G$ 并依次命中所有 $d_j$。虽然后继串根据 $G$ 选择，每一步的有限串都是地面对象，所以仍可应用上面的稠密提升。其并 $x$ 满足
$$
 x\in\bigcap_j\widehat D_j,\qquad U(x)=\dot y^G .
$$
按 $x\in\widehat O$ 或 $x\notin\widehat O$，第 4 节的闭条件给出正树或负树的分支。

这里没有对新实数套用地模型的 (T2)，也没有把 $x$ 假设为对整个地模型泛型。只用 $x$ 命中规定的例外规避列，扩张中实数的正负归属由两棵树定义。第 4 条推出第 5 条，第 5 条直接给出第 1 条。定理 T 得证。

## 6. 进入可测基数以下的秩层

若 $\kappa>\lambda$ 为强不可达基数，则上文的表、字母、有限串树、拓扑以及每个指定空间上的开集和第一纲见证列都可在 $V_\kappa$ 中处理。特别地 $\delta_n^\omega$、$\lambda^\omega$ 及它们的拓扑是 $V_\kappa$ 的元素，两边的底空间和所有子集相同。给定列的秩由某个固定的低秩集合控制。因而无论采用第 3 条还是地面泛 Baire 假设，都能先在 $V_\kappa$ 核验第 3 条，再在其中完成定理 T 的构造。

于是得到
$$
 V_\kappa\models\text{“存在一对在 }\omega\times\lambda
 \text{ 上的 }<\lambda\text{ 互补树表示 }A\text{”}.
\tag{T3}
$$
这里没有把某棵任意高秩的树强行放进 $V_\kappa$。从外部的第 1 条出发时，也可以先在地模型用 $1\Rightarrow3$，再进 $V_\kappa$。

## 7. 与仓库实现的关系

[`FilterReading.lean`](../YesMetaZFC/SetTheory/Descriptive/FilterReading.lean) 把读取名字的滤子作为拓扑空间。[`BaireReading.lean`](../YesMetaZFC/Model/Forcing/Names/BaireReading.lean) 沿嵌入读取稠密判定。上文在纸面上使用满分叉树和非扩张表，目的在于得到可供派生模型定理直接使用的同一对互补树。二者共享的原理是把第一纲例外改写成一列稠密要求。这里的等价及其统一树码尚未作为 Lean 定理写入上述模块。
