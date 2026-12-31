# 一次只能提前多少项，极限还能任意改变吗

[标准模型专题](README.md) · [取球权限](Editing.zh.md) · [ArrivalClassification](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalClassification.lean) · [ArrivalCondensation](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalCondensation.lean)

原顺序每次只给出有限和。把全部项移动到别的位置，任何一个具体项都不会丢失，但所有未补齐旧项在同一时刻合计的质量未必消失。这里用取球容量直接度量这个差别。

本篇在纸面使用正整数编号。令实级数 $\sum_{i\ge1}a_i$ 依原顺序收敛到 $S$，$b(n)$ 为非降整数列且 $b(n)\ge n$。允许置换 $\pi$ 满足

$$
 \pi(n)\le b(n),\qquad n=1,2,\ldots .
$$

只有一个方向受限，早到的项可以被拖延很久。与[按改动支撑属于理想来限制重排](https://www.sciencedirect.com/science/article/pii/S0022247X09006052)的设定不同，条件只限制第 $n$ 步可以预取哪些项。也不要求这个置换对其他级数保持收敛。

## 1　总量无界的同号预留集

记 $g(n)=b(n)-n$，它可以上下跳。称 $D$ 可以预留，如果

$$
 |D\cap[1,b(n)]|\le g(n)\qquad(\forall n).
 \tag{1}
$$

如果暂时不取 $D$，第 $n$ 轮之前仍至少有 $n$ 项可供选择。这里的“预留”是构造时的容量证书，最终排列仍会取遍所有项。

**定理。** 能取得某个严格小于 $S$ 的有限和，当且仅当存在一个满足 (1) 的非负项集 $D$，且 $\sum_{i\in D}a_i=\infty$。一旦存在，所有严格较小的实数都能取得。把 $a$ 换为 $-a$ 就得到另一侧。故可达的有限和只能是

$$
 \{S\},\qquad (-\infty,S],\qquad [S,\infty),\qquad \mathbb R .
$$

### 充分性，先构造各层边界

设要得到 $S-c$，$c>0$。记 $A_n=\sum_{j\le n,\ j\in D}a_j$。扫描完原前 $n$ 项时，规定已经释放的项为

$$
 P_n=\{i\le n:i\notin D\ \lor\ A_i+c\le A_n\}.
$$

这些集合递增、最终包含每项，并且 $|P_{b(n)}|\ge n$。按释放的层号排序，同一层内任意排序即可得到合法置换。因为前 $n$ 个输出都已在第 $b(n)$ 层前释放。见 [ArrivalOrder](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalOrder.lean)。

当 $A_n\ge c$，令 $i$ 是最小的 $A_i+c>A_n$ 的下标，取 $A_0=0$。它在 $D$ 中。未释放质量为 $A_n-A_{i-1}$，在 $[c,c+a_i)$ 中。随着 $n\to\infty$，这个 $i$ 趋于无穷，故未释放质量趋于 $c$。层边界处的和趋于 $S-c$。

**层间不能略去。** 若新扫描的一项不在 $D$，只释放它自己。若在 $D$，这次新增的释放项全部非负。因而两层之间的所有和都夹在两端。层可能空，层后累计释放量趋于无穷，足够晚的输出必来自足够晚的层。由此是整个序列收敛。见 [ArrivalSums](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalSums.lean)、[ArrivalRelease](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalRelease.lean)、[ArrivalShift](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalShift.lean)。

### 必要性，提取任意晚的固定质量

设合法置换的新和为 $T<S$。令

$$
 H_n=[1,b(n)]\setminus\{\pi(1),\ldots,\pi(n)\}.
$$

有 $|H_n|=g(n)$。选满足 $g(n)=\min_{m\ge n}g(m)$ 的时刻。这些时刻无界，因为每个尾段中的自然数余量都取得最小值。在这样的时刻，$H_n$ 本身满足 (1)。对 $m\le n$ 直接用 $H_n\cap[1,b(m)]\subseteq H_m$，以后则因总大小不超过未来余量而成立。又因 $\pi$ 为满射，$H_n$ 最终避开每个有限前缀。

原前 $b(n)$ 项和减去重排前 $n$ 项和正是 $H_n$ 的总和。只保留其中非负项，得到任意晚的、质量大于同一个 $\eta>0$ 的有限预留集。见 [ArrivalSlack](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalSlack.lean) 和 [ArrivalStock](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalStock.lean)。

把这些有限批次合并时不能直接取并。设旧批次都在前 $k$ 个位置。选一份足够晚的有限新批次，使其中任意 $k$ 项的质量都小于 $\eta/2$。舍去它按原下标升序的头 $k$ 项。此后在任一前缀，只要还有一项新成员，原新批次在此前缀内就已多占过 $k$ 个名额，足以容纳全部旧成员。若无新成员，容量沿用旧保证。每一次合并至少多出 $\eta/2$，取递增并仍满足每个有限前缀的约束。见 [ArrivalTrim](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalTrim.lean)、[ArrivalHarvest](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalHarvest.lean)。

形式化的 `classification_l` 只要求线序交换群、正误差可以缩小到两倍仍小于原误差、每个正元素的有限次相加都能超过任意给定值。后两项在实数上分别是取更小的正数和阿基米德性质。Lean 的项从 0 编号，边界 $b(0)$ 可取 0。

## 2　哪一部分提前量对极限有效

令 $g_*(n)=\min_{i\ge n}g(i)$。把 $b(n)$ 换成 $n+g_*(n)$ 后，全部满足 (1) 的集合不变。因为这个更小的截止点不超过取得尾部最小值时的截止点，反向则只需把新增位置全算入预留。由第 1 节，能达到的收敛和也不变。参见 [ArrivalEnvelope](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalEnvelope.lean) 的 `Floor_l.attains_iff_l`。

可以精确算出最多同时扣住多少个小编号。约定 $b(0)=0$。定义

$$
 H(m)=\min\bigl(m,\inf_{n\ge0}\max\{g(n),m-n\}\bigr).
$$

(1) 等价于对所有 $m$ 都有 $|D\cap[1,m]|\le H(m)$。正向是把第 $n$ 个容量界延到任意 $m$，得到 $g(n)+(m-b(n))_+=\max(g(n),m-n)$。反向取 $m=b(n)$。$H(0)=0$，每步只会增加 0 或 1。故它的跳点集 $J$ 本身就同时达到所有前缀的最大值。还可以夹住它

$$
 \min(\lfloor m/2\rfloor,g_*(\lfloor m/2\rfloor))
 \le H(m)\le \min(m,g_*(m)).
$$

下界只要按 $n<m/2$ 和其余情况分开即可。

## 3　交错调和级数的精确阈值

对 $a_i=(-1)^{i-1}/i$，下列等价。

1. 存在合法重排，其和与 $\log 2$ 不同。
2. 每个实数都是某个合法重排的和。
3. $\sum_{k\ge0}\min(1,g_*(2^k)/2^k)=\infty$。
4. $\sum_{n\ge1}g_*(n)/n^2=\infty$。

**计算。** 对递减非负权重 $w_i$，按前缀计数支配的跳点集 $J$，在每个前缀的加权和也支配所有允许集。若 $w_i\le2w_{i+1}$，$J$ 上的权重和无界，则其中至少一个奇偶部分的质量无界。缺少所需符号时，把这一部分整体后移一格，不会违反任何上界，质量至少保留一半。这样两个符号都有无界的预留集。见 [ArrivalWeights](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalWeights.lean)、[ArrivalAlternating](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalAlternating.lean)。

取 $w_i=1/i$。记 $P_k=H(2^k)/2^k$，$V_k=\sum_{j\le2^k,\ j\in J}1/j$。在 $(2^k,2^{k+1}]$ 上用两端权重夹住新增质量，得到

$$
 P_{k+1}-P_k/2\le V_{k+1}-V_k\le 2P_{k+1}-P_k .
$$

累加可得 $V_k\le \sum_{j\le k}P_j+P_k\le2V_k$。这里保留的末项 $P_k$ 是有限估计的一部分。又有 $P_k\le \min(1,g_*(2^k)/2^k)\le 2P_{k+1}$。这就是 [ArrivalDyadic](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalDyadic.lean) 和 [ArrivalCondensation](../../../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalCondensation.lean) 中的整数次加法版。`harmonic_scale_l` 假设原交错级数已收敛、相邻权重至多减半、在二次幂处恰减半。实数调和权重与原和 $\log2$ 的代入在纸面进行。

最后两个条件等价，因为非降的 $g_*$ 在 $[2^k,2^{k+1})$ 上可用左右端点夹住，且无穷多次截断到 1 本身就保证发散。若 $g(n)$ 最终为 $n/(\log n)^\gamma$ 向下取整，$\gamma>0$，则 $\gamma\le1$ 可以任意改和，$\gamma>1$ 不行。此处是单侧界。若同时要求 $\pi(n)/n\to1$，遗漏项和提前项只能出现在 $n$ 附近的 $o(n)$ 个位置，对调和级数无法改和。

## 4　半线真的会出现

令 $g(n)=1+\lfloor\log_2 n\rfloor$，$n\ge1$。在每个 $[2^k,2^{k+1})$，$k\ge1$，首项为 $1/k$，其余 $2^k-1$ 项平均分担 $-1/k$，另取 $a_1=0$。每块总和为零，块内最大偏移为 $1/k$，故原和为零。

因为 $b(n)\le2n$，所有 $2^k$ 组成合法预留集，正质量发散。另一方面，第 $k$ 块中任何合法预留集至多有 $g(2^{k+1})=k+2$ 项，因此可预留的负质量至多为 $\sum_k(k+2)/(k(2^k-1))<\infty$。所以恰能取到 $(-\infty,0]$。全体项取反就给出另一条半线。

## 5　把暂时偏移与收敛和分开

本节为实数上的纸面延伸。对每个正负号定义暂时容量

$$
 \tau_\pm=\lim_{q\to\infty}\sup_{n>q}
 \max\left\{\sum_{i\in F}a_i^\pm:
 F\subseteq(q,b(n)],\
 |F\cap[1,b(m)]|\le g(m)\quad(1\le m\le n)\right\},
$$

其中 $a_i^+=\max(a_i,0)$，$a_i^-=\max(-a_i,0)$。外层随 $q$ 单调不增。内层只追问截至 $n$ 是否能保留。它不要求未来还有名额，故可为严格正的有限值。

**聚点定理。** 在扩充实直线上，合法排列的部分和聚点集恰好包括以下各类非空闭区间（允许单点）。

- 所有包含 $S$ 且位于 $[S-\tau_+,S+\tau_-]$ 内的区间。
- 若存在正向无界预留集，则还包括整个落在 $S$ 严格下方的任意区间。若不存在，则没有这类区间。
- 对负向预留和 $S$ 严格上方的区间作对称处理。

**必要性。** 重排项趋于零，故在扩充实直线上的聚点集是上下极限之间的整个闭区间。每个充分晚的待取集合 $H_n$ 都避开指定有限前缀，且满足截至 $n$ 的全部容量式，所以各侧偏移不超过相应的 $\tau$。若整个聚点集严格低于 $S$，则在充分晚处待取的正质量有统一正下界。第 1 节的尾部最低余量与合并论证原样适用，不需要重排和本身收敛。

**含原和的区间。** 从已按某种顺序用完 $1,\ldots,q$ 的边界出发。取 $n>q$ 和一次许可的 $F$，只留正项并截到目标下降量附近。若上确界未取得就取任意接近者，若目标无穷就逐次提高。越过目标造成的超额不超过单个尾项的最大绝对值。先依原次序取 $(q,b(n)]\setminus F$，再取 $F$。

第一阶段结束时已取 $b(n)-|F|\ge n$ 项。到第 $n$ 步之前，临时容量正好保证普通候选足够。以后 $b$ 非降，所以直到这批结束都安全。在第一阶段中，原部分和与 $S$ 的误差在尾部统一小，扣下的正质量逐项递增。第二阶段单调补回。每批结束回到完整前缀，其间不超出要求区间加上趋零误差。交替使用正负两侧便得到任意包含 $S$ 的指定区间。

**完全位于一侧的区间。** 设要让未释放正质量在 $[\ell,u]$ 间振荡，$0<\ell<u$。沿无界预留集从小到大扫描，普通项立即释放，预留项进入队列。等到队列总量首次达到 $u$，按先进先出放出到首次不超过 $\ell$，重复。每个阶段扫描和排出的总量都至少为 $u-\ell$，所以每一项最终取遍。由 (1)，每次扫描前 $n$ 项时，前 $b(n)$ 项中可供完成 $n$ 次操作的普通项始终充足。更具体地，输出第 $m$ 项若来自扫描到第 $k$ 项时的释放，则在扫描 $k-1$ 项后输出数还小于 $m$，故 $k\le b(m)$。

按原顺序计算，任意时刻已输出项和恰为已扫描前缀和减队列总量。首次越界的过冲不超过一个尾项。即使达到上界那一刻刚好没有输出，随后第一项释放后的偏差也只多一个趋零的项。将上界逐次抬高可得 $u=\infty$。要使整个序列趋于 $-\infty$，第 $k$ 轮用 $[k,2k+1]$ 并逐次抬高。有限单点由第 1 节处理。另一侧取反。

**相同的收敛和，不同的聚点集。** 取 $2^k<n\le2^{k+1}$ 时 $b(n)=2^{k+1}$，$b(1)=1$。每个二次幂截点必须取齐原前缀，故重排若收敛只能回到原和。块内可任意排序。正负总量分别趋于 $\frac12\log 2$，把正项排前、负项排前交替进行，整个聚点区间恰为 $[\frac12\log 2,\frac32\log 2]$。

## 6　文献边界

本篇的许可条件来自逐轮可用量。[Filipów 与 Szuca](https://www.sciencedirect.com/science/article/pii/S0022247X09006052) 考虑修改支撑位于一个理想时的重排能力。[Velleman 问题的说明](https://arxiv.org/pdf/2507.20062#page=2) 则要求置换保持所有原本收敛的级数的收敛性，等价于已取编号的区间分量数有界，其目标是把一条原本发散的级数变成收敛级数。这里的四种形状不能直接回答该问题。没有判定本篇各结论的优先权。
