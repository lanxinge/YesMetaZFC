# 一条取球历史可以反复模仿多少目标

[标准模型专题](README.md) · [终态与权限](Editing.zh.md) · [密度端点](Gamma.zh.md) · [FixedTargets](../../../YesMetaZFC/Model/SetTheory/Supertasks/FixedTargets.lean)

固定合法日程的一种可达终态 $S$。记 $d_n(r,g)=|\{i<n:r(i)\ne g(i)\}|$。一列请求由长度 $L(j)$ 和目标日程 $G_j$ 组成，要求对任意 $b$ 有 $j\ge b$ 使 $L(j)\ge b$，且 $G_j$ 均有终态 $S$。日程 $r$ 满足这一列，是指

$$
  \forall p,b\in\omega\ \exists j\ge b\quad
  L(j)\ge b,\qquad p\,d_{L(j)}(r,G_j)\le L(j).
$$

一条历史同时满足一族请求，允许每列使用自己的成功时刻。若要求不同目标共用时刻，两条彼此相距固定正比例的日程已经可以冲突。

## 拼接的有限代价

若 $f,g$ 都实现同一终态，可保留 $f$ 的前 $\ell$ 次操作，再接近 $g$。在 $g$ 的序列上依次把每个 $f(i)$ 与当前位置的球交换。尚未排好的球一定能找到，因为二者取球范围相同。原来在较早位置的球只向后移，提前的球按 $f$ 的合法性已到达。因此每次交换保持合法和终态。

至多 $\ell$ 次交换，对所有前缀同时成立

- 操作位置上的不一致数至多 $2\ell$。
- 对任何球号集合的已取计数，差异至多 $\ell$。

这是 [UrnPaste](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnPaste.lean) 的 `paste_l`。把它反复用于越来越长的前缀，可同时满足任意可数列请求，还可以保留任意预定的合法起始记录，只要该记录可延长到同一终态。为了保证每只应取的球最终被取，交错安排每个球的处理期限。一旦处理过，再延长前缀也不会反悔。参见 [UrnUniversal](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnUniversal.lean) 的 `universal_l`。

## 目标各自限制观察时刻

在三角阵 $\Delta=\{(n,j):j\le n\}$ 上，$\mathrm{ED}_{\mathrm{fin}}$ 由各行宽度有统一有限上界的集合组成。记 $\operatorname{non}^*(\mathrm{ED}_{\mathrm{fin}})$ 为最小的一族无限子集的大小，使每个有界宽度集都和其中某个成员只有限相交。

**定理。** 对任意无限指标基数 $\kappa$，下列两种统一保证都恰好等价于 $\kappa<\operatorname{non}^*(\mathrm{ED}_{\mathrm{fin}})$。

1. 任给每轮到球数和共同可达终态，每个 $\kappa$ 列请求族都有同一条精确实现该终态的日程满足全部请求。
2. 只考虑十进一出且清空的情形，每个目标都固定为单条日程，各自给出严格递增的观察时刻表。还可以预先给任意 $h:\omega\to\omega$，只考虑 $L(j+1)>h(L(j))$ 的表。对每个这样的 $\kappa$ 族仍保证共同模仿。

这里的观测表可因目标而异。不能自动把这个数解释为每一种特定终态的临界值，例如只有一条可行日程时根本没有冲突。

### 证明

用 [Hrušák、Meza-Alcántara、Minami 的选择子判据](https://arxiv.org/pdf/2503.02290#page=11)（该文定理 16）。在上述基数以下，给定 $\kappa$ 个有无穷定义域的部分函数 $v_i$，若有共同逐点界 $v_i(n)\le b(n)$，则有一个 $f$ 在每个 $v_i$ 的定义域里无穷多次命中。反向也成立。[PartialSelector](../../../YesMetaZFC/Model/SetTheory/Supertasks/PartialSelector.lean) 在这里直接核验了这条换算，故不需要在 Lean 中假设该文定理。

**把变长请求化成逐项选择。** 取 $a_0=1$，$a_{k+1}=(k+2)a_k$。将所有可能的观察长度按 $[a_{k+1},a_{k+2})$ 分段。每列在非空的段中选一项，连同长度把目标前缀编码成一个有限编号。每段有共同有限上界，因为到球速度固定。详见 [UrnScales](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnScales.lean)。

两次用部分选择，第一次处理 $k,k+1$ 中的偶数位置，第二次仅在第一次成功的请求中处理奇数位置。所要求的两个值分别是 $k$ 处的编码加一和后继处的零。每个坐标至多来自两个相邻格，碰撞时在所取坐标的无限像上每格先选一个原像。这样各列都无穷多次命中，且命中时 $k+1$ 必不启用。见 [IsolatedSelector](../../../YesMetaZFC/Model/SetTheory/Supertasks/IsolatedSelector.lean)。

在启用段 $k$ 上保留前 $a_k$ 步并拼入解码的目标。下一段留空，因此直到长度 $a_{k+2}$ 都不会再改，成功前缀的相对误差至多 $2/(k+2)$。极限可能意外多留球，按[任意子终态定理](Editing.zh.md)，只改平方数轮次就能修复到精确终态。平方数密度零，不破坏任何一次趋零的要求。见 [SparseRepair](../../../YesMetaZFC/Model/SetTheory/Supertasks/SparseRepair.lean)、[Imitate](../../../YesMetaZFC/Model/SetTheory/Supertasks/Imitate.lean)。

**用模仿解码。** 给定有共同界 $b$ 的部分函数，令 $w_n=b(n)+n+1$。在有请求的坐标，用长度 $2w_n$ 并将清空次序的后半段循环平移 $v_i(n)$ 格。每条排列都合法。无请求的坐标给观察长度 0。两种不同位移在整个后半段上逐位不同，故任意日程在误差不超过 $1/5$ 时只能解出一个值。共同模仿者给出部分选择子。见 [ImitationCost](../../../YesMetaZFC/Model/SetTheory/Supertasks/ImitationCost.lean)。

**把每列目标固定。** 先对单列使用可数版本得到一条清空日程，选一列误差趋零且相邻观察时刻超过预给增长要求的成功快照，再只保留这些时刻和这一条日程。任何模仿新列的日程也由三角不等式模仿原列。见 [FixedTargets](../../../YesMetaZFC/Model/SetTheory/Supertasks/FixedTargets.lean) 的 `freeze_l` 和 `fixed_iff_small_l`。

这个数与[固定掩码](Masks.zh.md)中出现的 $\operatorname{cov}^*$ 对偶。不要从 $\operatorname{cov}(\mathcal M)=\min\{\mathfrak d,\operatorname{non}^*(\mathrm{ED}_{\mathrm{fin}})\}$ 直接消去 $\mathfrak d$。

## 放开比较时刻，固定任意终态

令 $Q=\omega\setminus S$，$S$ 可达。第 $i$ 轮之前已有 $i$ 只球被取走。把这轮新球放入后，允许取走且尚未取走的候选数恰为 $|Q\cap[0,K(i+1))|-i$，与此前取走哪些球无关。定义确有选择的轮次集

$$
 A=\{i: |Q\cap[0,K(i+1))|>i+1\}.
$$

这里每个长度 $n$ 都可比较。目标可以是固定日程 $g$，也可以在每个长度重选 $G_n$。要求 $\liminf_n d_n(r,G_n)/n=0$。同一个见证可供可数多列使用，各列仍允许各自的成功子列。

| 条件 | 一条历史模仿许多目标 | 固定模仿者族供目标选择 |
|---|---|---|
| $\underline d(A)=0$ | 全部目标共用一列时刻，连模仿者也可任取 | 1 |
| $\underline d(A)>0$ | 首次可能失败的目标族大小恰为 $\mathfrak d(0)$ | 最小大小恰为 $\mathfrak b(0)$ |

第二行在只考察固定目标，或改成每份请求由一张可数的随时间变化的目标表组成时均成立。这里的 $\mathfrak d(0),\mathfrak b(0)$ 是[下密度端点](Gamma.zh.md)，不直接等同于经典的 $\mathfrak d,\mathfrak b$。

**第一行。** 若 $|Q\cap[0,Kn)|=n$，所有可行历史在该时刻都恰好取光这批球。两个相邻时刻都没有余量则中间操作被强制。因此任意两条历史有 $d_n(r,g)\le2|A\cap n|$。这个估计同时对所有历史生效。见 [UrnFreedom](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnFreedom.lean)。

**从球读回位。** 第二行中，按顺序选取 $A$ 的第 0、2、4……项，得无相邻项且下密度为正的 $P$。将 $Q$ 升序排列作基准 $f$。在 $i\in P$ 时，$f(i+1)$ 已经到达，可按一位二进制消息决定是否交换 $f(i),f(i+1)$。每次交换都保留整个终态，编码记为 $E(Y)$。对任意候选历史 $r$，只读 $r(i)$ 是否等于 $f(i)$，形成 $D(r)$。于是

$$
 C_{|P\cap n|}(D(r),Y)\le d_n(r,E(Y)).
$$

这里 $C$ 数一致位，故逼近越好，$D(r)$ 与 $Y$ 反相复制得越好。$|P\cap n|$ 有正的线性下界，右侧下极限比例为零就推出左侧按所读位数归一化后下极限也是零。任意固定目标族的共同模仿者可转为二进制共同见证，任何预先选定的充分模仿者族也可转成二进制覆盖族。见 [UrnSwitches](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnSwitches.lean) 的 `encode_l`。

**从位恢复球。** 一份请求 $G$ 含可数多个目标列 $G_m(N)$，每个都是终态 $S$ 的合法日程。在编码坐标 $n$ 取 $b=2^{\lfloor n/(K+5)\rfloor}$。同时编码所有 $m<b,\ 1\le N\le b,\ i<b$ 的值 $G_m(N)(i)$。每个值小于 $w=(K+1)b$。只要 $n\ge K+5$ 就有

$$
 w^{b^3}\le2^{(K+1)b^4}\le2^{2^n}=h(n).
$$

小的 $n$ 填零。一次命中可以恢复这张表内所有目标的有限前缀。见 [UrnRecords](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnRecords.lean)。

用[可数清单的二次命中](GammaSpectrum.zh.md)，把 $u$ 改成 $t+K+9$，仍取 $n=h(u)j+g(u)$，$k=2^t(2(2^t j+m)+1)$。$j\ge1$ 时，$m<N_k\le b$。各格要求模仿第 $m$ 个目标在长度 $N_k$ 所选的那条日程。对每个可能的记录，预先选一张合法请求表代表，解码失败则取任意合法日程。在第 $k$ 段保留前 $N_{k-1}$ 步并拼接相应日程，命中时误差比例至多 $2N_{k-1}/N_k=2^{-t}$。最后沿平方数轮次修复终态。见 [UrnCopy](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnCopy.lean)。

若目标表族小于 $\mathfrak d(0)$，第一次对全部表的编码共同命中，第二次对每张表各自选出的余数列共同命中，得到一对函数和同一条历史。若要求预先固定模仿者族，就取大小为 $\mathfrak b(0)$ 的命中族中所有有序对产生的历史。每张表可由其中一对处理。两方向见 [UrnFreeCost](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnFreeCost.lean) 的 `common_l`、`fixed_common_l`、`cover_l`、`fixed_cover_l`。

例如十进一出且最终清空时 $A=\omega$。若只需取走每批的第一只球，则 $A=\varnothing$，每一步唯一。还可令 $Q$ 在稀疏且互不相邻的一些批次中多放一个候选、下批少放一个，其他批次各放一个。此时 $A$ 恰为这些稀疏起点，可以有连续统条不同日程，却同属第一行。
