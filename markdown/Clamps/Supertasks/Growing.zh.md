# 固定的有限段数，和每一步都有限的段数

[标准模型专题](README.md) · [Velleman 问题](Velleman.zh.md) · [精确区间数与稀疏时刻](Lag.zh.md) · [可数个观测的形式化](../../../MathlibBridge/Growing.lean) · [同一实级数的反转](../../../MathlibBridge/Riemann.lean)

设 $f$ 为自然数上的置换，$c_f(t)$ 为 $P_t=f[0,t)$ 在原自然数顺序中分成的极大连续段数。每个有限时刻它当然是有限数。设 $A_x(t)=\sum_{i<t}x_i$，写

$$
\mathcal S_b(x)=\{L:\exists f\ [(\forall t\ c_f(t)\le b(t))\ \land\ A_{x\circ f}(n)\to L]\},
\qquad
\mathcal S_{\rm fix}(x)=\bigcup_{K<\omega}\mathcal S_{\bar K}(x).
$$

这里 $\bar K$ 是常函数。无约束重排的和集记为 $\mathcal S_{\rm free}(x)$。下文的 $b$ 是逐步给定的任意自然数列。若 $b(t)=0$ 对某个 $t\ge1$ 成立，没有合法排列。除非特别说明，以下都要求 $b(t)\ge1$ 对每个 $t\ge1$ 成立。

## 两个量词位置之间的全部实数

**同一个例子。** 存在一条原本发散的实级数 $a$，同时满足

$$
\mathcal S_{\rm fix}(a)=\{0\},\qquad
\forall b\quad b(t)\to\infty\ \Longrightarrow\ \mathcal S_b(a)=\mathbb R.
$$

左边已取遍所有常数。右边容许先给一个慢到任意程度的上限，再去找排列。它可以不单调。真正需要的是对每个 $m$，所有充分晚的 $t$ 都有 $b(t)\ge m$。光有任意大的峰值不够。

左边正是 [Velleman 问题里的配对词](Velleman.zh.md) 所具有的刚性。右边来自下述更一般的结果。两边合在同一个 Lean 存在量词下，见 `fixed_vs_growing_l`。

## 1　用同一张时间表跟踪任意重排

**定理。** 若 $b(t)\to\infty$，存在一张只依赖 $b$ 的时间表 $\rho:\mathbb N\to\mathbb N$，从零开始，每一步走零格或一格，且 $\rho(t)\to\infty$。给任意排列 $\sigma$ 与完备赋范交换群中的可数列观测 $x^j=(x^j_i)_{i\in\mathbb N}$，只要求每个 $x^j_i\to0$，就存在**同一个**置换 $f$ 满足

$$
\forall t\quad c_f(t)\le b(t),\qquad
\forall j\quad A_{x^j\circ f}(t)-A_{x^j\circ\sigma}(\rho(t))\longrightarrow0 .
$$

观测无需可和。时间表经过每一个自然数，所以各条轨迹的聚点集都被保留。有限组观测的联合聚点也被保留。时间平均一般会改变。

### 先选时表

若从第 $t+1$ 步起所有上限都至少为 $2(\rho(t)+1)+1$，就令 $\rho(t+1)=\rho(t)+1$，称 $t$ 为一个目标时刻。否则停一格。归纳给出

$$2\rho(t)+1\le b(t)\qquad(t\ge1).$$

对任意固定的格数，最终上限有足够余地，故 $\rho$ 趋于无穷。这里使用整张已知的 $b$，没有在线预知未来的假设。

### 选很远的连续段

暂给任意门槛 $d(t)$。选严格递增的辅助位置 $h(t)=t+C_{\rho(t+1)}$，其中 $C_k$ 非递减且足够大，使

$$h(t)\ge d(t),\qquad h(t)>\sigma(i)\quad (i<\rho(t+1)).$$

可行是因为每格只有有限多次停留。相邻两步中只要第二步不是目标时刻，相应的 $h$ 就相邻。

在第 $t$ 个操作中，若它是目标时刻并且 $\sigma(\rho(t))$ 尚未出现，就读取这一项。其他情形一律读取 $h(t)$。特别地，目标项若已经当作填充项被提前读取，就直接用下一项填充。

所有 $h(t)$ 都大过以前的填充下标以及以前的目标下标。因此不会重复。每个目标终究轮到，故所得 $f$ 是满射。两次相邻读取若没有连续，至少有一次是目标时刻。前 $t$ 步中至多有 $2\rho(t)$ 处断裂。每个按原下标连续递增的读取段只占一个区间，故 $c_f(t)\le2\rho(t)+1$。

### 精确等式与误差

记 $D$ 为实际被当作填充项读取的原下标。把任意观测 $x$ 在 $D$ 上置零得到 $y$。对每个 $t$ 有严格等式

$$A_{y\circ f}(t)=A_{y\circ\sigma}(\rho(t)).$$

非目标时刻只加零，目标时刻两边要么读同一项，要么该项已在 $D$ 中，两边都加零。这一部分只用有限加法。

对每个 $t$，选 $d(t)$ 使 $i\ge d(t)$ 时所有 $j\le t$ 都有 $\|x^j_i\|\le2^{-t}$。于是对固定 $j$，沿 $f$ 顺序读取的第 $t$ 个位置若是填充项，从 $t\ge j$ 起其范数至多为 $2^{-t}$。因此 $z^j=x^j\mathbf 1_D$ 绝对可和，在两个顺序中和相同。把 $z^j$ 加回即得定理。

若只跟踪一条轨迹，还可以预先指定总误差 $\varepsilon$。令每个填充项范数至多为 $\varepsilon 2^{-t-1}$。新前缀包括旧前缀读过的所有项，多出的只有填充项，所以所有时刻的差都至多 $\varepsilon$，且差仍趋于零。

## 2　应用于实数，哪里必须趋于无穷

**和集等式。** 在任何完备赋范交换群中，对任意 $x$，若 $b(t)\to\infty$，则 $\mathcal S_b(x)=\mathcal S_{\rm free}(x)$。只需处理右边非空时的每个自由重排。该重排收敛推出原项趋零，因此跟踪定理适用。没有可收敛重排时两边都空。

对原本发散但可重排到收敛的实级数，先取一个收敛顺序。它不绝对收敛，否则原序也收敛。黎曼重排定理给出所有实数。本库从[单侧提前量](Rearrangements.zh.md)中的可预留子列重新推出这一步。若正项总质量有界，则

$$\sum_{i<n}|x_i|=2\sum_{i<n}\max(x_i,0)-A_x(n)$$

有界，矛盾。同理负项总绝对值也无界。为降低极限，允许先看到任意多项，直到每步都有足够多的非正项可用。所有正项就能作为可预留的无界子列。升高极限取负即可。

**回落定理。** 若 $b(t)$ 没有趋于无穷，就存在固定 $K$ 与任意晚的 $t$ 使 $b(t)\le K$。假设原序部分和最终以任意精度落在 $[A,B]$，即对每个 $\varepsilon>0$ 最终落在 $[A-\varepsilon,B+\varepsilon]$。沿这些 $t$，所有充分早的原下标已经被取完。第一段的贡献在略扩大的区间内，其他每一段是两个很晚的部分和之差，绝对值至多为 $B-A+2\varepsilon$。故任何可达和都落在

$$[A-(K-1)(B-A),\ B+(K-1)(B-A)].$$

结论如下。

- 原序条件收敛到 $L$ 时，取 $A=B=L$。若 $b$ 不趋向无穷，可达和恰为 $\{L\}$，恒等排列就是见证。若 $b$ 趋于无穷，可达和恰为全体实数。
- 原序发散、有界部分和、且可重排到收敛时，**可达和为全体实数当且仅当 $b(t)\to\infty$**。在 $b$ 反复回落时，内部结构可以更丰富，见[稀疏时刻的精确例子](Lag.zh.md)。
- 取固定上限 $K\ge2$，还能把上式的 $K-1$ 再降为 $K-2$。这是永久保持上限和仅仅无穷多次回落的实质差别。

## 3　可以同时保留多大的观测族

可数性只用在共同选择 $d(t)$ 上。给每个零列 $x$ 定义

$$m_x(t)=\min\{n:\forall i\ge n,\ \|x_i\|\le2^{-t}\}.$$

若有一个 $d$ 最终支配所有 $m_x$，则同一排列可以同时跟踪整个族。对每个观测允许各自有限多次超过给定误差。因而小于经典无界数 $\mathfrak b$ 的任何观测族都可同时处理。这里用的是 $\mathfrak b$ 的定义。这个条件还能给出精确分界，见[共同保和的反向构造](CommonSums.zh.md)。

## 4　逐条重放

- [Velleman/Runs](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Runs.lean) 用极大段的右端点定义 `Pieces_l`，`Within_l` 是对所有时刻的区间数要求。
- [Velleman/Pace](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Pace.lean) 和 [Velleman/Play](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Play.lean) 构造时表、填充位置和置换。[Velleman/Tracking](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Tracking.lean) 的 `simulate_l` 精确证明删掉填充项后的等式。
- [Growing](../../../MathlibBridge/Growing.lean) 的 `family_simulation_l`、`countable_simulation_l` 和 `full_range_l` 处理共同模数、可数族、无约束和集。`sums_l` 只使用有限前缀，只有被删去的那部分使用无条件求和。
- [Riemann](../../../MathlibBridge/Riemann.lean) 的 `riemann_l`、`growing_real_l` 和 `fixed_vs_growing_l` 给出实数重排、增长上限和同一个反例。[Velleman/Merge](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Merge.lean) 的 `often_drop_l` 处理固定的区间数。
- [Band](../../../MathlibBridge/Band.lean) 的 `sharp_bound_l`、`collapse_on_return_l`、`conditional_iff_l`、`divergent_band_iff_l` 处理固定上限与反复回落。代码中采用 $K=k+2$ 或 $K=k+1$ 的参数写法，避免自然数截断减法。
- 从分支根目录运行 [复验脚本](check_velleman.py)，依赖准备见 [Velleman 稿末节](Velleman.zh.md)。任意小的一致误差、聚点推论和基数推论在本节作纸面推导。
