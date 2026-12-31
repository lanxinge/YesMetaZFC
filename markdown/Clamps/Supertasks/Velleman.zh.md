# Velleman 问题，有且仅有一个可达的和

[标准模型专题](README.md) · [九页英文稿](../../../output/pdf/Velleman.pdf) · [TeX](Velleman.tex) · [实数定理](../../../MathlibBridge/Velleman.lean) · [独立复验](check_velleman.py) · [区间数的精确代价](Lag.zh.md)

**答案。** 存在一条发散的有理项级数，某一置换能把它排到收敛，而且这个置换保持所有收敛实级数的收敛性。任取一个有这种保持性的置换，只要它使本级数收敛，和就一定是 $0$。

反直觉的地方在于，原序部分和的全部聚点正好构成 $[0,1]$。对区间中的任意值、任意精度、任意预定的有限时长，原序中都有任意晚的整段时间在该精度内。要求一次选定一个保持收敛性的顺序，让所有充分晚的时间都稳定在目标附近，可能值立即缩成单点。下面只用普通自然数、有限区间与通常的实数极限。

## 1　允许哪些置换

设 $A_x(n)=\sum_{i<n}x_i$。令 $\Lambda$ 为满足以下条件的 $\mathbb N$ 上的置换 $f$。

- 对**每条**收敛实级数 $x$，$A_{x\circ f}$ 都收敛。
- 至少有一条发散实级数 $x$ 使 $A_{x\circ f}$ 收敛。

记 $S_\Lambda(a)=\{L\in\mathbb R:\exists f\in\Lambda,\ A_{a\circ f}(n)\to L\}$。

[Velleman 2006 年论文](https://www.jstor.org/stable/27641871) 所提问题的表述见 [Gulian 2011 年报告第 2–3 页](https://artsci.tamu.edu/mathematics/_files/_docs/reu/results/2011/mamikon.pdf#page=2) 与 [Polymath Jr. 2020 Collaboration 的 2025 年论文](https://arxiv.org/abs/2507.20062)。对一条可以重排到收敛的发散实级数，$S_\Lambda$ 是否只能为空集或整个实线？2025 年论文研究保持同号内部次序的 Type R 子类。这里的结论量化全体 $\Lambda$，没有同号内部次序限制。本文不主张已确定文献优先权。

**定理。** 存在发散实级数 $a$ 使 $S_\Lambda(a)=\{0\}$。还可使每项都是有理数。任取实数 $c$，逐项加上一条和为 $c$ 的绝对收敛有理项级数即得到和集 $\{c\}$。这种平移对任意置换都成立。用趋于 $c$ 的十进有理截断值作差就能得到所需的级数。

## 2　为何只需检查有限个边界

写 $P_t=f[0,t)$，$b_t=\mathbf1_{P_t}$。记 $B_t$ 为 $b_t(j)\ne b_t(j+1)$ 的位置数。**保持收敛性等价于 $\sup_t B_t<\infty$**，也等价于所有 $P_t$ 的区间分量数一致有界。这个经典判据在此重新证明，且必要性只测试有理项。

取 $z_0=0$，$x_j=z_{j+1}-z_j$。有限分部求和给出

$$
 A_{x\circ f}(t)=\sum_{j\ge0}\bigl(b_t(j)-b_t(j+1)\bigr)z_{j+1}.
$$

若 $z_n\to L$，常数部分为 $Lb_t(0)$，最终等于 $L$。余项至多有 $B_t$ 个非零项，且任一固定前缀最终全部读完，故全部变化点趋向无穷。数目有界就能令余项趋零。

反过来，设 $B_t$ 无界。第 $k$ 阶段开始时 $z_0,\dots,z_b$ 已定。取 $t\ge k$ 使 $P_t$ 包含 $[0,b]$ 且 $B_t\ge2^k$。取 $m>b$ 严格超过 $P_t$ 中每个位置。对 $b\le j<m$ 令

$$z_{j+1}=2^{-k}(2b_t(j)-1).$$

每个变化点贡献 $2^{-k}$，故时刻 $t$ 的和至少为 $1$。再取 $u>t$ 使 $P_u$ 包含 $[0,m]$，选 $r>m$ 严格超过 $P_u$，将 $z_{m+1},\dots,z_r$ 填为零。时刻 $u$ 的和便为零。下一阶段从 $b=r$ 开始。这两个读数均已固定。于是有理列 $z\to0$，重排后却不满足柯西条件。

Lean 见 [Velleman/Summation](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Summation.lean)、[Velleman/Pulses](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Pulses.lean)、[Velleman/Preservation](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Preservation.lean) 中的 `preservation_l`。后一方向把所有超出固定界的置换排除在外，不能用某几个具体失败例子代替。

## 3　双份读取

取有理路径 $U$ 和切点 $0=g_0<g_1<\cdots$，使 $U(g_{k+1})-U(g_k)=1$，且 $\Delta U(i)=U(i+1)-U(i)\to0$。稍后再规定内部振荡。对 $S=g_k,\ T=g_{k+1}$，$S\le i<T$，令

$$p_i=S+i,\qquad q_i=T+i,\qquad a_{p_i}=\Delta U(i),\quad a_{q_i}=-\Delta U(i).$$

每块先写完整一份原词，再按相同的方向写一份负词。两列位置各自严格递增，值域正好分割自然数。长度 $2S$ 和 $S+T$ 的原序部分和分别为 $0,1$。

同步读 $p_0,q_0,p_1,q_1,\ldots$。偶数步和为 $0$，第 $2i+1$ 步的和为 $\Delta U(i)$。长度 $t=2i+\eta$，$\eta\in\{0,1\}$ 时，已读位置正是

$$[0,S+i+\eta)\ \cup\ [S+T,T+i).$$

于是该排列保持所有收敛实级数的和。直接证明也只需取原级数在三个端点的部分和，用第一项加第三项减第二项。这三个端点都至少为 $\lfloor t/2\rfloor$。

对任意竞争置换 $f$ 令 $u_i=f^{-1}(p_i),\ v_i=f^{-1}(q_i)$。时刻 $t$ 已经读过的记录为

$$d_t(i)=(\mathbf1_{u_i<t},\mathbf1_{v_i<t}).$$

在有限空间段 $I=[a,b)$ 内，用 $w_I(t)$ 数相邻记录不同的内部边，令

$$F_I(t)=\sum_{i\in I}(\mathbf1_{u_i<t}-\mathbf1_{v_i<t})\Delta U(i).$$

两个坐标分别是 $b_t$ 在严格递增位置上的子列，故 $w_I(t)\le 2B_t$。允许每个竞争者有自己的固定上界，没有统一预置它有多大。

Lean 见 [Velleman/Pairing](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Pairing.lean)、[Velleman/Readout](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Readout.lean)、[Velleman/Blocks](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Blocks.lean)、[Velleman/Synchronous](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Synchronous.lean)、[Velleman/Transfer](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Transfer.lean)。

## 4　从总量的稳定性推出每个前段都稳定

令 $M(x,K)=2x(K+1)+1$。给路径的条件是

> **(R)** 对所有 $K\in\mathbb N$ 与 $\eta>0$，存在 $r>0,N$。只要 $N\le x<y$ 且 $|U(y)-U(x)|>\eta$，就能在 $[x,y)$ 内取出 $M(x,K)$ 个两两不交的子段 $[l,h)$，满足 $|U(h)-U(l)|>r$。

$M$ 随起点增大，而 $r$ 独立于起点与终点。写 $\operatorname{osc}_W F=\max_{i,j\in W}|F(i)-F(j)|$，时间窗 $W=[s,t]$ 包含两个端点。下面的引理是整个论证中用到的夹逼。

**有限引理。** 若 (R) 成立，则对所有 $K,\varepsilon>0$（宽度 $K$ 也可为零），存在 $\delta>0,N$，使下述结论对所有时钟、所有 $N\le a\le b$ 和所有有限时间窗 $W$ 同时成立。若 $I=[a,b)$ 满足

$$\forall n\in W\quad w_I(n)\le K,\qquad \operatorname{osc}_W F_I\le\delta,$$

则对每个 $a\le m\le b$ 都有 $\operatorname{osc}_W F_{[a,m)}\le\varepsilon$。时钟只需保证不同空间位置的读取时刻不会重合。

### 4.1　三值估计

固定 $m$，令 $P=[a,m),Q=[m,b)$。若 $w_P(n)=0$，称该时刻前段齐次。假设 $\operatorname{osc}_W F_I\le h$，而在每个前段始终不齐次的子窗 $J$ 内都有 $\operatorname{osc}_J F_Q\le h$。那么 $\operatorname{osc}_W F_P\le24h$。

确实，前段每一步的变化只能是总量的变化或零。因此单步代价至多 $h$。在上述 $J$ 内由相减得前段的振幅至多 $2h$。若两个时刻严格之间没有齐次时刻，加上首尾两步可将前段变化量界为 $6h$，相邻时刻也适用。

令 $z=U(m)-U(a)$。齐次时刻的前段值只可能为 $0,z,-z$。相邻两次齐次的读数相差至多 $6h$。当 $|z|>6h$ 时它们全部相同，否则任意两次相差至多 $12h$。在任意两时刻之间，接到其中第一次和末一次齐次时刻各花至多 $6h$，合计至多 $24h$。若中间完全没有齐次时刻，直接用 $6h$。

### 4.2　对宽度归纳

$K=0$ 时各前段齐次，取 $h=\delta=\varepsilon/24$ 即得。设对宽度 $K$ 已知，考虑 $K+1$。令 $h=\varepsilon/24$。用 (R) 在 $K$ 和 $\eta=h/2^{2K}$ 处取得 $r,N_0$，再用归纳假设在精度 $r/2$ 处取得 $\delta_0,N_1$。取 $\delta=\min(h,\delta_0)$，$N=\max(N_0,N_1)$ 即可。

在前段始终不齐次的子窗中，$w_Q\le K$，因为前段内部已占去至少一个边界。反设其中有 $i<j$ 使后段的变化超过 $h$。

1. 在 $Q$ 内，时刻 $i,j$ 的记录合计至多有 $2K$ 条变化边。沿其中一条切开，保留绝对变化量较大的一边，损失至多一半。重复至多 $2K$ 次得到 $[x,y)\subseteq Q$，两端时刻各自齐次，净变化的绝对值超过 $\eta$。
2. 两个比特都只会从零变一。齐次性和非零变化合起来说明，在 $[i,j)$ 的操作中，整个 $[x,y)$ 有且只有一份被新读完，另一份完全没有新增读取。因此 $|U(y)-U(x)|>\eta$。
3. 用 (R) 找到 $M(x,K)$ 个不交子段。为每一段取恰好包住所有这些新增操作的最短时间窗。若一个前段操作打断某个窗，它必严格落在该子段第一次与最后一次读取之间。操作前这一段里已有已读和未读两种位置，独占至少一条后段内部的变化边。各段不交，同一个前段操作至多打断 $K$ 个窗。
4. 前段总共只有至多 $2m$ 次操作，而 $M(x,K)>2mK$。故有一个窗没有任何前段操作。在此窗中 $F_P$ 为常数，$F_Q$ 的振幅至多为 $\delta_0$，宽度至多 $K$。归纳假设给出 $Q$ 的每个前段振幅至多 $r/2$。所选子段是两个这样的前段之差，变化至多 $r$，与其被单份完整读过且位移大于 $r$ 矛盾。

这样在所需的所有子窗上都得到了后段振幅界。套用三值估计完成归纳。

对应 [Velleman/Extraction](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Extraction.lean)、[Velleman/Span](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Span.lean)、[Velleman/Windows](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Windows.lean)、[Velleman/ThreeValues](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/ThreeValues.lean)、[Velleman/Restriction](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Restriction.lean)、[Velleman/Induction](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Induction.lean) 的 `Rough_l.controls_l`。

## 5　构造同一条应付任意有限宽度的路径

设 $H_d=2^{-d}$。一个第 $d$ 层节点从下标 $a$ 开始，端点高度 $X,Y$ 相距 $H_d$，另有有限的剩余深度。深度为零时只走一步。否则令 $Z=(X+Y)/2$，先重复 $M(a,a)$ 次

$$X\longrightarrow Z\longrightarrow X,$$

再走 $X\to Z\to Y$。每支箭头递归实现为下一层、剩余深度减一的节点。父节点在开始时就确定重复次数。递归深度的归纳证明每个节点都有限，所有高度都留在两端之间。每次往返的第一支箭头提供一个位移 $H_d/2$ 的不交子段。

从 $U(0)=0$ 出发，第 $k$ 块从 $k$ 走到 $k+1$，取根节点剩余深度 $k+1$，起点记为 $g_k$。固定 $d$ 后，$g_d$ 以后的每一步都属于某个非终端的第 $d$ 层节点。步长因此趋零。

对给定 $K,\eta$ 取 $H_d<\eta/4$，令 $x\ge\max(g_d,K)$，且 $|U(y)-U(x)|>\eta$。取首个 $|U(i)-U(x)|>H_d$ 的 $i\in[x,y]$。由单步界知 $|U(i)-U(x)|\le2H_d$，所以 $i<y$ 且 $|U(i)-U(y)|>H_d$。包含第 $i$ 步的第 $d$ 层节点直径至多 $H_d$，它的顶点范围不可能包含 $x$ 或 $y$，故整个节点都在其中。其起点 $a$ 满足 $M(a,a)\ge M(x,K)$。取 $r=H_d/4$ 即得 (R)。

见 [Velleman/Construction](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Construction.lean) 与 [Velleman/Path](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Path.lean) 的 `rough_path_l`。

## 6　最后一次夹逼

设竞争者给出的部分和 $Y(n)$ 满足柯西条件。固定它的宽度界 $K$ 和任意 $\varepsilon>0$，由有限引理选 $\delta,N$。等到指标小于 $N$ 的两份都已读完，且 $Y$ 在余下的尾部振幅至多 $\delta$。此后任取一个时刻 $s$。

1. 取 $m\ge N$ 大到时刻 $s$ 以前已读过的指标全部小于 $m$。
2. 再等到 $t\ge s$ 使得所有小于 $m$ 的指标两份都已读完。
3. 再取 $b\ge m$ 大到覆盖时刻 $t$ 以前所有已读过的指标。

整个 $[s,t]$ 内都有 $Y=F_{[N,b)}$。前段 $F_{[N,m)}$ 在 $s$ 时为 $Y(s)$，在 $t$ 时为 $0$。有限引理给出 $|Y(s)|\le\varepsilon$。由于 $s$ 是尾部任意时刻，得到 $Y\to0$。见 [Velleman/Limit](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Limit.lean) 的 `zero_l` 和 [Velleman/Blocks](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Blocks.lean) 的 `only_zero_l`。

另一方面，原序的每块都在 $[0,1]$ 内从 $0$ 走到 $1$ 再回到 $0$。精度给定后，在充分晚的块中取第一次达到或越过目标的时刻，再往后多看任意预先固定的有限步，由步长趋零，所有读数都在所求精度内。所有聚点正好是 $[0,1]$。

## 7　可复验的结论

[实数下游文件](../../../MathlibBridge/Velleman.lean) 的 `YesMetaZFC.VellemanReal.velleman_real_l` 直接证明

```lean
∃ a : ℕ → ℝ, ¬ Converges_l a ∧ Range_l a = {0}
```

`Ordered_l` 是按 `Finset.range n` 的有限部分和趋于给定实数，`Preserving_l` 量化所有实级数，`Lambda_l` 还要求双射及一个被修复的发散例子。主库的有理项版本用柯西条件，允许极限无理。主定理的声明只要求发散与单点和集。聚点区间的叙述、任意实数平移与 [区间数的加强](Lag.zh.md) 分开记录。

在根目录构建主库，按 [MathlibBridge 的说明](../../../MathlibBridge/README.md) 备好与清单一致的 mathlib 缓存，再运行

```powershell
lake --wfail build
python markdown/Clamps/Supertasks/check_velleman.py
```

脚本对主库做空环境重放，对实数文件重新编译，导出指定定理及其依赖，交给普通内核、`leanchecker-paranoid` 与 Nanoda。可加 `--fresh` 将实数文件的整个导入闭包也重放一次，或加 `--packages` 指向另一份兼容的下游外部包缓存。脚本会检查外部依赖版本，主库仍取自当前分支。这里使用 Lean 4.37.1 与同版 mathlib。Nanoda 只允许 `propext`、`Classical.choice`、`Quot.sound`。这些程序检查数学声明，不判定文献优先权。
