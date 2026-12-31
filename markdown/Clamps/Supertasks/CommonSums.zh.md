# 同一个排列能保留多少条级数的和

[标准模型专题](README.md) · [慢时间表](Growing.zh.md) · [Velleman 问题](Velleman.zh.md)

## 问题和分类

给定任意整数上限 $b(t)\ge1$（$t\ge1$）。要求一个排列 $f$ 在每个时刻 $t$ 选出的原下标集 $f[0,t)$ 至多分成 $b(t)$ 个连续段。称它为合法排列。在此 $b$ 是一张事先给定的表，$\mathfrak b$ 是通常的无界数。

固定指标集 $I$。任取一族实数列 $x^\alpha$（$\alpha\in I$）和一个完全自由的排列 $\sigma$，假设 $\sum_j x^\alpha_{\sigma(j)}=L_\alpha$ 对各 $\alpha$ 均成立。能否总找到**一个**合法排列 $f$，对每个 $\alpha$ 保持原定的和 $L_\alpha$？

**定理（ZFC）。** 对给定上限，最小的反例族大小恰有以下三种情况。

| 对上限的要求 | 最小反例族 |
|---|---|
| $b(t)$ 不趋于无穷 | $1$ |
| $b(t)\to\infty$ 且 $t-b(t)$ 无界于上 | $\mathfrak b$ |
| $t-b(t)$ 有上界 | 没有反例，任意族都能保留 |

中间一行可以把 $L_\alpha$ 全取为零。甚至能要求对每个合法 $f$，至少一条观测在 $f$ 下的部分和无上界。极端地，平时上限可以等于 $t$，只在极稀疏的时刻削减很少的段数，只要削减量无界就仍落在这一行。

更精确地，中间一行的肯定答案等价于下面完全独立于 $b(t)$ 的命题

$$
 \forall F:I\to\mathbb N^\mathbb N\quad \exists g:\mathbb N\to\mathbb N\quad
 \forall\alpha\in I\quad F_\alpha\le^*g .
$$

这里 $\le^*$ 表示除有限多处外逐点不大于。于是最小反例大小由经典无界数精确给出。

## 证明

### 1　两个端点

若 $b$ 无穷多次回到某个有限界，取原本条件收敛的实级数和一个把它排到别的值的自由排列。沿这些时刻，足够早的下标都已读过，除第一段外每段的和都是两个很晚的原序部分和之差。任何稳定值都等于原和。见[回落定理](Growing.zh.md)。单条例子已经足够。

反过来，若 $t-b(t)\le d$ 恒成立，先按原序取 $0,\ldots,d$，接着读 $\sigma$，跳过这 $d+1$ 个已取下标。开头至多一段。以后每多读一项至多增加一段，合计至多 $t-d\le b(t)$。当 $\sigma$ 也读过这批下标后，两个排列的等长前缀集完全相同。该论证对任意大的观测族同时有效。

### 2　共同模数给出下界

设 $b(t)\to\infty$，且每个 $I$ 编号的自然数函数族都有最终共同上界。由于指定的重排收敛，每条观测的原项也趋于零。令

$$m_\alpha(n)=\min\{k:\forall i\ge k,\ |x_i^\alpha|\le 2^{-n}\}.$$

取最终支配全族的 $g$。[慢时间表证明](Growing.zh.md)以 $g(n)$ 作为第 $n$ 步额外项的下标门槛。每个坐标仅在有限多步可能超过其几何上界。所有坐标的额外项分别绝对可和，所以同一个排列同时得到所有指定极限。

### 3　削减量无界时构造反例

设 $t-b(t)$ 无界于上，取没有共同最终上界的函数族 $(F_\alpha)_{\alpha\in I}$。选严格递增的正整数 $t_n$，使

$$t_n-b(t_n)\ge (n+1)^4+n.$$

选稀疏集 $S=\{p_0<p_1<\cdots\}$，使 $p_{j+1}-p_j>t_j$。按顺序记其补集为 $q_0<q_1<\cdots$。每个 $t_n$ 元的集合，若由至多 $b(t_n)$ 个连续段组成，那么它与 $S$ 的交至多为 $b(t_n)+n$ 个元素。事实上，每一段长度至多 $t_n$，在 $\{p_j:j\ge n\}$ 里至多命中一个点。于是对任何合法排列，时刻 $t_n$ 至少选了 $(n+1)^4$ 个 $q$ 位置。

对每个 $\alpha$ 选一条正的零列 $w^\alpha_k\le1$，满足

$$k\le F_\alpha(n)\quad\Longrightarrow\quad w^\alpha_k\ge\frac1{n+1}.$$

例如令 $e_\alpha(k)$ 为首个满足 $k\le n+\max_{j\le n}F_\alpha(j)$ 的 $n$，取 $w^\alpha_k=1/(e_\alpha(k)+1)$。固定有限多项 $F_\alpha$ 的取值有上界，所以 $e_\alpha(k)\to\infty$。

在位置 $q_k$ 放 $w^\alpha_k$。将 $p_0,p_1,\ldots$ 依次切成第 $k$ 批长度 $m_k=t_k+1$ 的有限批。在第 $k$ 批的每个位置放 $-w^\alpha_k/m_k$。所有 $\alpha$ 用同一个位置安排。自由排列 $\sigma$ 依次读取 $q_k$ 及其整批负项。每一批前后部分和均为零，批内始终在 $[0,w^\alpha_k]$，故所有 $\alpha$ 的和都为零。

现在固定任意合法排列 $f$，取

$$g(n)=\max f[0,t_n).$$

按无界性，有某个 $\alpha$ 使 $F_\alpha(n)>g(n)$ 无穷多次。对这些 $n$，凡是已选的正项都有 $k\le q_k\le g(n)$，因此每项至少 $1/(n+1)$。正贡献至少 $(n+1)^3$。

前 $n$ 批负项总绝对值至多为 $n$。以后每一项绝对值都至多为 $1/(t_n+1)$，在 $t_n$ 个位置中总共不到 $1$。合并得到

$$ A_{x^\alpha\circ f}(t_n)\ge(n+1)^3-n-1 .$$

右侧趋于无穷，矛盾。这里 $\alpha$ 可以依赖 $f$，但 $\sigma$ 和全部观测都在 $f$ 之前已经给定。

## 量词的意义

这条证明没有使用非标准整数。对每一条级数，都可以把很晚的项拿来填充。对一整个观测族，困难精确落在能否事先给所有尾部误差找一张共同门槛表。只要最后仍需把任意多项压进已有区间，就可以用同一组稀疏位置把缺少共同门槛的代价读出来。

## 逐层核验

- [Velleman/SparseTests](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/SparseTests.lean)、[Velleman/Batches](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Batches.lean) 与 [Velleman/Align](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Align.lean) 核验稀疏计数、测试批次及有限交换。
- [BlockTests](../../../MathlibBridge/BlockTests.lean) 的 `test_family_l` 采用稍强的时刻间隔。第 $n$ 批从自由排列中的 $g_n$ 开始，一正再接 $T_n$ 个负项。选择 $T_n-b(T_n)\ge g_n+(n+1)(g_n+n+3)$，可直接把早期位置的总损失界成 $g_n$。这把显示下界换成 $n+2$。测试族使用的公开排列只依赖上限表。
- [CommonSums](../../../MathlibBridge/CommonSums.lean) 的 `transport_iff_l` 量化所有非空指标类型，`obstruction_l` 给出公共自由和为零但每个合法顺序都有坐标无上界的实例。
- [Bounding](../../../MathlibBridge/Bounding.lean) 的 `common_trichotomy_l` 与 `failure_card_l` 直接以实数列的集合作为反例族，使用 Mathlib 的 `Cardinal`。结论同时核验最小性与存在性。主结果的重放命令见[复验说明](Velleman.zh.md)。
- 把同时收敛放松到共同子列或有限投影，得到[另一个关于支配数的分界](Products.zh.md)。
