# 一只球能藏下多少个无限问题

[标准模型研究目录](README.md) · [Lean 入口](../../../YesMetaZFC/Model/SetTheory/Supertasks.lean)

以下只使用普通的自然数、有限字、序列及它们的逐坐标极限。**第 10、100、1000、……轮允许例外，清空问题可以非 Borel。全部提前一轮，唯一合法日程便是原次序。** 两份例外时刻表的自然密度均为零，差异来自能否跨过相邻两次例外之间的空段。

## 1　先固定终态的含义

[Littlewood 原题](https://www.math.toronto.edu/khesin/biblio/littlwood-mathmisc.pdf#page=17)的每一步放入接下来的十个新球，取出一个指定球。这里用正整数编球号和轮次。Lean 下标统一减一。把第 $n$ 步取出的球记为 $\sigma(n)$，合法意味着 $\sigma$ 单射，且 $\sigma(n)\le 10n$。终态按固定球号的最终去留定义，禁止结束时额外跳变。

$$
B_n=[1,10n]\setminus \sigma[1,n],\qquad
|B_n|=9n,\qquad
B_\infty=\mathbb N_{>0}\setminus\operatorname{ran}\sigma.
$$

给定 $S$，存在 $B_\infty=S$ 的日程，当且仅当对每个 $n$ 有
$|[1,10n]\setminus S|\ge n$。必要性靠数已经取出的球，充分性按递增顺序枚举补集。见 [Urn](../../../YesMetaZFC/Model/SetTheory/Supertasks/Urn.lean) 的 `capacity_iff_l`、`limit_l`。

原题取 $\sigma(n)=n$，于是 $B_n=[n+1,10n]$，每个固定球都最终离开。“每一阶段有球”与“有一只固定的球从某时起总在”之间，差在能否固定同一个见证。对任意有限编号区间，数目在此极限下都保持。放到全体编号上，逃往区间外的球不能忽略。[斯坦福哲学百科第 1.3 节](https://plato.stanford.edu/entries/spacetime-supertasks/)讨论了端点处的位置连续性与数量变化的区别。

## 2　只让一个位置移动

先指定一串开关 $c_1,c_2,\ldots$。最初暂留球为 $p_0=1$。第 $n$ 次操作有两种选择。

| 开关 | 本轮取出 | 新暂留球 |
|---|---|---|
| 保留 | $n+1$ | $p_{n-1}$ |
| 换球 | $p_{n-1}$ | $n+1$ |

第 $n\ge1$ 步后恰有

$$
B_n=\{p_n\}\cup[n+2,10n].
$$

它和原题的罐内状态相比至多换了一只球。无穷多次换球时 $p_n\to\infty$，终态为空。只换有限次时，终态恰剩最后的暂留球。整段时间内，甚至用任意编号子集 $D$ 作测试，两个罐子中落在 $D$ 内的球数之差也至多为 1。

见 [SingleUrn](../../../YesMetaZFC/Model/SetTheory/Supertasks/SingleUrn.lean) 的 `hold_state_l`、`hold_empty_l`、`hold_survivor_l`。

## 3　每个有限清空任务都很快，整体却能编码一棵树

给定自然数有限串树 $T$。为免差一，把第一次操作的时刻写成 0。只在换球时检查条件。已经换球的时刻为 $a_0<\cdots<a_k$。

- 若 $a_0=0$，检查由等待长度 $a_{i+1}-a_i-1$ 构成的长度 $k$ 的词是否属于 $T$，包括第一次换球时的空词。
- 若 $a_0>0$，要求 $k\le a_0$。
- 尚未换过球，当然通过。任意通过的有限片段都能以永远不再换球的方式延长。

第二条保证对任何输入树，前 $n$ 个球总能在 $n+2$ 步内全部取出，只需等到下标 $n+1$ 换一次球。此策略给各批任务的期限会随批次变动。

清空要求换无穷多次，因此只能走第一条。相邻换球之间的等待长度给出一条枝；反之给定枝 $p$，令 $a_0=0,\ a_{i+1}=a_i+1+p_i$，便得到清空日程。由实际取出的球可判断本轮是否换球，因而这是逐解可逆的对应。见 [UrnTree](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnTree.lean) 的 `finite_clear_l`、`clear_codes_l`、`signal_clear_l`。

作为反例，可取没有任何节点的树。每个有限清空问题都可达，但每个允许日程都必剩一球。这里日程空间本身仍然紧，失败发生在“最终取出每个指定球”这组要求上。

## 4　逐项期限判据

设 $C\subseteq\mathbb N^\mathbb N$ 是紧的日程集。第 $i$ 项任务可以由任意 $j$ 作证，通过条件 $K_{ij}\subseteq\mathbb N^\mathbb N$ 对前缀极限封闭。则

$$
\begin{aligned}
&\exists r\in C\ \forall i\ \exists j\quad r\in K_{ij}\\
\Longleftrightarrow\quad
&\exists b\in\mathbb N^\mathbb N\ \forall n\ \exists r\in C\
  \forall i<n\ \exists j<b(i)\quad r\in K_{ij}.
\end{aligned}
$$

正向逐项选一个见证并加一。反向固定 $b$，每一项只需在有限多个闭集间取并，再用紧性。Lean 中通过逐个坐标保留无穷多个同值项证明所需的紧性。见 [WitnessBound](../../../YesMetaZFC/Model/SetTheory/Supertasks/WitnessBound.lean) 的 `deadline_iff_l`。

对罐子取 $K_{ij}=\{\sigma:\sigma(j)=i\}$。允许各球有不同期限，但是后来增加任务不能反复推迟同一只球的期限。若树无枝，任给一份期限表，都能找到有限一批球，使每个允许日程至少误一项。见 [UrnDeadline](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnDeadline.lean)。

还有一项不同的问题。要覆盖**全部**成功日程，需要多少张期限表？若等待列 $p$ 逐点被 $g$ 支配，则 $b(x)=a_x(g)+1$ 足以保证零起始编号 $x$ 在期限内离开。反向，相邻换球之间，编号 $a_i+1$ 必须等到 $a_{i+1}$ 才离开，故

$$
a_{i+1}< b(a_i+1).
$$

把 $b$ 换成单调上包络，递推便可逐点控制 $p$。因此覆盖数等于用逐点上界覆盖该树全部枝所需的最小族大小。可数覆盖等价于所有枝有一个共同最终上界。对全树，结果就是经典支配数 $\mathfrak d$，因为把最终支配提升到逐点支配只需要给每个函数加可数多个有限修正。Lean 证明了任意索引集的双向换算，见 [UrnCost](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnCost.lean)。

## 5　输入的完全分类与一个具体非 Borel 例子

日程和输入都用 Baire 空间 $\mathbb N^\mathbb N$。输入 $x$ 可决定哪些有限历史合法。要求合法性在输入与日程的联合前缀极限下封闭。令 $P$ 为存在清空日程的输入集合。

**定理。** 所有这类 $P$ 恰好是解析集，即闭关系的投影。充分方向甚至能在一球日程中同时满足上述 $n+2$ 步有限清空性质。

给定闭合法关系，把日程和每只球被取出的时刻交错写到一个见证序列里。每个等式 $\sigma(j_i)=i$ 违反时都能在有限前缀发现，故 $P$ 是解析集。反向若 $P=\{x:\exists y\ R(x,y)\}$，其中 $R$ 闭，把长度 $k$ 的词 $w$ 放入 $T_x$，条件是有某对 $(u,v)\in R$ 满足 $u|k=x|k,\ v|k=w$。闭性给出 $T_x$ 的枝恰是 $R_x$ 的元素。用第 3 节构造即可。对于一般的 $R$，这份预先给定的树表未必可计算。

**具体反例无需查任意关系的可延长性。** 令 $\langle\cdot,\cdot\rangle$ 为显式的自然数配对函数。以空词码 0 开始，末尾追加 $i$ 时把现有码 $a$ 换为 $1+\langle a,i\rangle$。记前缀码为 $c(x|k)$。定义

$$
U(a,x,y)\iff
  \forall k\quad a\!\left(\langle c(x|k),c(y|k)\rangle\right)\ne0,\qquad
D=\{x:\exists y\ U(x,x,y)\}.
$$

长度 $m$ 的检验只对 $k\le m$ 且配对码小于 $m$ 的位置作检查。其余位置等更长前缀再查。任一分析集都可写成 $\{x:\exists y\ U(a,x,y)\}$，只需把其闭关系的全部可延长前缀对写入 $a$。若 $D$ 的补集也有这样的码 $a$，在 $x=a$ 代入就会得到 $a\notin D\iff a\in D$。而每个 Borel 集及其补集均解析，故 $D$ 非 Borel。

[PlanComplexity](../../../YesMetaZFC/Model/SetTheory/Supertasks/PlanComplexity.lean) 从柱集、补和可数并定义 Borel 类，证明上述对角化。[UrnAnalytic](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnAnalytic.lean) 的 `single_iff_analytic_l`、`non_borel_l` 把它接到实际日程。描述集合论背景可对照 [Marker 讲义第 4 章](https://homepages.math.uic.edu/~marker/math512/dst.pdf#page=44)。非 Borel 说的是**存在**一个合适日程的参数集合，核验一份给定日程本身只需逐个固定编号检查它终会被取出。

## 6　例外时刻仅挪一轮

换回正整数编号，规定只有第 $t_1<t_2<\cdots$ 轮可以偏离原次序。其他轮次 $n$ 一定取球 $n$。

* 若 $t_{k+1}>10t_k$，那么到 $t_k$ 时，前 $t_k$ 个球已经全部取掉。否则一定提前取了一个编号 $j>t_k$ 的球。它已到达，故 $j\le10t_k<t_{k+1}$，于是日后第 $j$ 轮还得再取一次同一球，矛盾。
* 若这样的关口出现无穷多次，每个合法日程都会清空。若每一对相邻例外都有这个关口，则日程只能是原次序。
* 若从某处起 $t_{k+1}\le10t_k$，略过有限的开头，把例外轮次和同号球同时重编号为 $1,2,\ldots$。下一只例外球总能及时到达，所以能把第 2 节的整个操作原样放进去，其他轮次仍取本号球。每一阶段与原题相比至多换一只球。前 $n$ 个球在一个仅由 $n$ 和时刻表决定的有限期限内可以全部取出。输入集合仍能精确遍历解析集。

特别地，$10,100,1000,\ldots$ 恰好踩在等号上。若提前为 $9,99,999,\ldots$，每个关口都关闭。这也解释了相同的操作密度为什么不能预测结果。

这里比较的是两种例外制度各自允许的日程。前者额外给出一份明确的闭检验规则使清空问题非 Borel。只要不加任何检查，原次序本身始终是一个可行解。

[Calendar](../../../YesMetaZFC/Model/SetTheory/Supertasks/Calendar.lean) 给出必要条件和逐球搬运。[SparseTime](../../../YesMetaZFC/Model/SetTheory/Supertasks/SparseTime.lean) 给出 `threshold_l`、`sparse_iff_analytic_l`、`one_step_l`。

## 7　旅馆与真假方程

**希尔伯特旅馆。** [经典搬迁法](https://plus.maths.org/hilberts-hotel)可以让旧住客每人往后移一格。设 $p_n$ 每次是满房排列，按每个住客的房间取逐点极限 $p$。则 $p$ 仍单射。某间房 $x$ 空出等价于

$$
\forall k\,\exists m\,\forall n\ge m\quad p_n^{-1}(x)>k.
$$

任何单射的每个有限前缀都可补成有限搬迁的排列。若原分配遵守非递减的逐客房间上界，且原位也在界内，逐个交换住客就能保留这道界。以 $10n$ 为界，旅馆中能逃走的逆像所对应的房号集合，正好是罐子的全部可达终态。每个有限搬迁本身都没有空房。见 [Hotel](../../../YesMetaZFC/Model/SetTheory/Supertasks/Hotel.lean) 的 `closure_l`、`vacancies_l`。

**雅布洛。** [雅布洛序列](https://iep.utm.edu/yablo-pa/)的二值方程是 $v_i=1\iff\forall j>i,\ v_j=0$。前 $n$ 条都可由更晚的一个真点作证。任何满足前 $n$ 条的方案都迫使前 $n-1$ 个点为假。于是第一句为假所需要的真点逃往无穷。若每句只指向有限多个更晚的点，逐项有固定上界，便有共同解。

对一般树 $T$，把每个有限词编码成一个顶点，向后引用所有较晚的点，唯独跳过合法的严格延长词。未用码视为无合法延长。所有真顶点必须两两相容，并且无界，故给出唯一的一条枝。反向取该枝的全部前缀为真，每个假点都有一个更晚的不相容真点。这样，同一条枝既编码清空日程，也完全决定一个真值方案。

见 [Yablo](../../../YesMetaZFC/Model/SetTheory/Supertasks/Yablo.lean) 与 [TruthTree](../../../YesMetaZFC/Model/SetTheory/Supertasks/TruthTree.lean)。图的核、递归无环图可解性的分析层次及有限分支与弱 König 引理的关系已有 [Bezem、Grabmayer 和 Walicki 的研究](https://walickimichal.github.io/michal.github.io/graph-revMath.pdf)。这里没有把经典复杂度结论当作新发现，罐子与稀疏时刻的构造也未做完文献优先权核验。
