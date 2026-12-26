# 探索 01　局部泛 Baire 条件还能缩小到哪里

[主证明](LAR_AD_PLUS.md) · [局部测试](LAR_AD_PLUS_TREES.md) · [第二个证明](LAR_AD_PLUS_BASIS.md)

本篇区分三个问题。降低对 $A$ 的检验范围、降低大基数前提、加强决定性公理的结论，它们是不同的任务。这里保持原有大基数前提，先研究第一个问题。

## 1. 可以只检查一个有界阶段

令 $\eta=\langle\delta_n:n<\omega\rangle$ 为一列严格递增的 Woodin 基数，$\lambda=\sup_n\delta_n$。在本节中先不使用上方可测基数。

$$
 \Gamma_n=\mathrm{UB}_{\delta_n^+},\qquad
 \Gamma=\mathrm{UB}_\lambda .
$$

按[定理 T 的约定](LAR_AD_PLUS_TREES.md)，$\Gamma_n$ 要求对所有大小**至多** $\delta_n$ 的偏序有同一对互补树。结论是
$$
 \exists m<\omega\ \forall n\ge m\qquad \Gamma_n=\Gamma .
 \tag{E1}
$$

**Lean 已验证的范围。** 若把 $\Gamma_n$ 换成 `Tc_stage_d` 给出的单次坍缩检验类，把 $\Gamma$ 换成 `Tc_each_d` 给出的整列检验类，[`wd_tc_eventual_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/CollapseMonotonicity.lean) 在 ZFC 中只用这列 Woodin 即得上述量词顺序的稳定化。[`wd_bounded_lar_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/BoundedPlus.lean) 保留上方可测基数，推出通过某个固定坐标检验的每个谓词都给出 AD⁺ 和完整 DC。以下对全部小偏序的表述还涉及两种检验之间的转换。

这是局部点类的稳定化。与之相关的齐性点类结论见 [Steel，定理 2.7](https://math.berkeley.edu/~steel/papers/dm.pdf#page=11)。以下给出对互补树版本的直接证明，使用第一枚 Woodin 上的双树决定性和 Baire 性质。

### 1.1 闭包与比较

对每个 $n$，下列条件等价。

* $X\in\Gamma_n$。
* 每个非扩张 $g:\delta_n^\omega\to B$ 都使 $g^{-1}[X]$ 有 Baire 性质。
* 对每个有大小 $\le\delta_n$ 的 $\pi$-基的空间和连续映射，原像都有 Baire 性质。

证明沿用定理 T。只用一个字母表 $\mu=\delta_n$，将其全部非扩张映射及一个首位字母用 $2^\mu$ 个标签编码。第 5 节的条件树对所有 $|\mathbb P|\le\mu$ 有效，所造辅助树的字母表允许增至 $2^\mu$。其余各步不变。

因此 $\Gamma_n$ 对补、连续原像、可数并封闭。对于可数并，用 ZFC 同时取各个开集及其第一纲误差见证即可。对输入实数的交织编码也有相同闭包。$\Gamma_n$ 的成员在任意此类空间上的连续原像都有 Baire 性质。

若 $X,Y\in\Gamma_0$，双方依次写自然数，第一方写 $x$，第二方写 $y$，均不得等待。第二方目标为
$$
 x\in X\quad\longleftrightarrow\quad y\in Y.
$$
此博弈及把 $Y$ 换成补集的博弈，其收益均在 $\Gamma_0$。对每个收益，取着法集 $\omega$，用 [`td_determinacy_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L714) 和 $\operatorname{Col}(\omega,\delta_0)$ 得决定性。若第二方胜，就得到非扩张的连续归约；若第一方胜，它的应答将已确定的 $k$ 位输入变为至少 $k+1$ 位确定输出。

### 1.2 排除无限多次严格下降

若递减列 $\langle\Gamma_n\rangle$ 不稳定，选 $i_j$ 严格递增及
$$
 X_j\in\Gamma_{i_j}\setminus\Gamma_{i_{j+1}}\quad(j<\omega).
$$
$X_j$ 不能连续归约到 $X_{j+1}$ 或其补集，否则由闭包性得矛盾。于是第 1.1 节的两个博弈都由第一方胜。适当排列两个应答函数，得 $f_j^0,f_j^1:B\to B$ 满足
$$
 \mathbf 1_{X_j}(f_j^b(y))=\mathbf 1_{X_{j+1}}(y)\mathbin{\oplus}b ,
$$
其中 $\oplus$ 为模二加法。它们都将共同初段长度增加至少一。

给 $z\in2^\omega$，用复合
$$
 f_j^{z(j)}\circ f_{j+1}^{z(j+1)}\circ\cdots\circ f_{j+k-1}^{z(j+k-1)}(0^\omega)
$$
的前 $k$ 位定义 $x_j(z)$ 的前 $k$ 位。这些位与末尾的填充实数无关。因此 $x_j(z)=f_j^{z(j)}(x_{j+1}(z))$，且 $z\mapsto x_0(z)$ 连续。改变 $z$ 的任意一位会准确翻转 $x_0(z)\in X_0$ 的真值。

于是 $E=\{z:x_0(z)\in X_0\}$ 在任一单比特翻转下变成补集。但 $E$ 有 Baire 性质，故存在一个非空基本柱，其上 $E$ 或补集为余第一纲。翻转柱长度以外的一位保持该柱，迫使互补两侧都在柱内余第一纲，与 Baire 定理矛盾。这给出 Martin–Monk 式的稳定化论证。

最后 $\Gamma=\bigcap_n\Gamma_n$。一个方向显然。反向对每个 $n$ 取一对树，把所有正树用首标签作不交并，负树同理。地面上正负投影不交，因此纤维积的良基秩在所有扩张中保持不交。给定大小 $<\lambda$ 的偏序，取足够大的 $n$，这一对分量就提供覆盖。这样从逐个存在得到一对公共树，(E1) 得证。

## 2. 一个大小严格低于 $\lambda$ 的固定测试

由 (E1) 取 $m$。用 $\delta_{m+1}$ 个首字母满射到所有二元组 $(b_g,a)$，其中 $g:\delta_m^\omega\to B$ 非扩张、$a<\delta_m$。这是可行的，因为 $2^{\delta_m}<\delta_{m+1}$。按[定理 T 的式 (T1)](LAR_AD_PLUS_TREES.md#3-一次同时测试所有非扩张映射)构造 $F:\delta_{m+1}^\omega\to B$。则
$$
 \forall A\subseteq B\quad
 A\in\Gamma\quad\longleftrightarrow\quad F^{-1}[A]\text{ 有 Baire 性质}.
 \tag{E2}
$$
正向用 $\delta_{m+1}<\lambda$。反向用第 1.1 节的固定大小版条件树得到 $A\in\Gamma_m$，再用 (E1)。$\delta_{m+1}^\omega$ 的大小为 $\delta_{m+1}$，因为该基数强不可达。即使 $\lambda^\omega$ 的大小超过 $\lambda$，也只需要一个大小严格小于 $\lambda$ 的测试空间。

重新加入原上方可测基数。由主证明和 (E2)，有
$$
 \exists m<\omega\ \exists F:\delta_{m+1}^\omega\to B\
 \forall A\subseteq B\quad
 \mathrm{BP}(F^{-1}[A])\ \Longrightarrow\ L(A,B)\models\mathrm{AD}^+,
$$
其中 $F$ 可以要求非扩张。选择 $m,F$ 先于 $A$。这一结论没有指定 $m$ 的数值，也不保证对一切模型存在共同的外部标准自然数作为 $m$。尤其不能直接令 $m=0$。

## 3. 这项结论的边界

* 若仅仅要求 $A$ 在普通 Baire 空间中有 Baire 性质，ZFC 本身给出反例。取一个不决定的整数步收益 $Y$。将 $Y$ 沿一个固定、可定义、到闭无处稠密集的同胚送到 $A$。例如交替插入零。则 $A$ 第一纲，$Y$ 可由 $A$ 在 $L(A,B)$ 中还原。由于这里与背景实数相同，$Y$ 仍不决定。故 $\mathrm{BP}(A)$ 不够。
* 上述 $Y$ 可将所有策略按长度 $|B|$ 良序列出，递归为每个第一方策略挑一个新败局，为每个第二方策略挑一个新败局。每个策略有 $|B|$ 个相容对局，任一先前阶段选出的对局都少于 $|B|$。令 $Y$ 收进让第二方失败的对局，排除让第一方失败的对局。
* 把假设换为真类多个 Woodin 时，可在序列的上确界之上再取一枚 Woodin，由其下可测基数无界得到原题的可测上界。因而这样不能证明“只假设原序列就已足够”。见[`woodin_measurable_above_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean#L273)。
