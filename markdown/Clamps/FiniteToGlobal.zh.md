# 从有限见证到全局读数

[返回研究总纲](README.md) · [模型论入口](../../YesMetaZFC/Model/SetTheory/Multiverse.lean) · [Cohen 主定理](../../YesMetaZFC/Model/Forcing/Applications/Cohen/SparseTable.lean)

**结论。** 在下述精确窗口的意义下，从任意有限次改动走到任意无限消息，需要分别回答两个问题。模型能否按标准下标找回那列位置？它的标准系统能提供哪些位？前一个问题决定能否统一收集各处的见证，后一个问题给出可读消息的精确范围。

第 1 至 5 节的核心定理已在 Lean 核验。第 5 节的更一般版本见[同一道标准割里能有多少种可读范围](Spectra.zh.md)。本文没有核验文献优先权。

## 1　固定什么，允许改变什么

令 $N\models\mathrm{ZF}$，用 $\nu=\omega^N$ 表示它的自然数序。在外部取严格递增序列 $h_0<h_1<\cdots$，每个 $h_i$ 都属于 $\nu$。模型未必把 $h$ 看成一个对象。固定内部集合 $A$ 为底行。外部消息 $r\subseteq\mathbb N$ 的读数是一个内部集合 $X$，满足

$$
\tag{1}
\forall k\in\mathbb N\quad (X\triangle A)\cap[0,h_k)
   =\{h_i:i<k,\ i\in r\}.
$$

记所有可读消息为 $\mathcal R_N(h;A)$。式 (1) 左边取目标模型内的**所有**点。做初等扩大时，旧标记之间若有新点，那里也不能多出差异。超过所有窗口的部分则不作要求。改变底行可以用内部对称差平移，故可读范围与底行无关。下文简写为 $\mathcal R_N(h)$。

标准系统 $\operatorname{SSy}(N)$ 是所有形如 $\{i\in\mathbb N:N\models\bar i\in B\}$ 的外部实数，其中 $B$ 属于 $N$，$\bar i$ 是标准数码。称 $h$ **可由内部函数列出**，当存在 $g\in N$，模型认为 $g:\nu\to\nu$，且对每个标准 $i$，都有 $g(\bar i)=h_i$。这不要求 $g$ 在非标准下标上继续递增。

## 2　逐条消息的判据

对任意 $N\models\mathrm{ZF}$ 有以下三个结论。

1. 每条有限支撑消息都可读。若 $r$ 无限，令 $f$ 为其严格递增枚举，则
   $$
   r\in\mathcal R_N(h)\quad\Longleftrightarrow\quad
   (h_{f(0)},h_{f(1)},\ldots)\text{ 可由内部函数列出}.
   $$
2. 全翻转消息 $\mathbb N$ 可读，当且仅当 $h$ 可由内部函数列出。在这个条件下，
   $$
   \mathcal R_N(h)=\operatorname{SSy}(N).
   $$
3. 即使整列没有内部读法，只要 $r$ 无限且可读，就有
   $$
   \{s\subseteq\mathbb N:f[s]\in\mathcal R_N(h)\}=\operatorname{SSy}(N).
   $$
   因此任意一份可读的无限支撑都足以充当新的标记列。

**证明要点。** 先考虑全翻转。把 $D=(A\triangle X)\cap\nu$ 从最小元开始，每次取下一个最小元，没有后继时原地停留。这个递归在 ZF 内即可完成。式 (1) 保证每个标准下标恰好读到对应标记。再给任意一行 $Y$，在内部取 $\{i\in\nu:g(i)\in A\triangle Y\}$，其标准迹就是该行消息。

反向给定 $g$ 和一个标准迹为 $r$ 的集合 $B$，取

$$
D_r=\{g(i):i\in B\cap\nu,\quad \forall j<i\ \ g(j)<g(i)\}.
$$

只保留严格创出新高的值。每个标准下标都通过此检验。非标准下标若被保留，其值高于每个 $h_k$，因而不会污染任何旧窗口。对 $A$ 翻转 $D_r$ 即可。最后对无限支撑改用子列 $h\circ f$。该子列在原窗口族中共尾，改用它等价于在跳过的位置写零。

对应 [WindowRecovery](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowRecovery.lean) 的 `enumerate_l`、`recover_l` 以及 [WindowSchedule](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowSchedule.lean) 的 `read_iff_l`、`spectrum_l`、`sub_spectrum_l`。

## 3　有限阶段全能做到，统一收集却可以失败

假设 $\nu$ 非标准。每个标准 $k$ 都有一张内部有限表 $F_k$，覆盖前 $k$ 个标记的全部 $2^k$ 种图案。每一行在**全部**窗口上都合法，只需在其余位置保持底行。

现在只要求某个内部集合 $F$ 满足两点。

- 每行都在所有窗口上合法。
- 每个标记至少被其中一行翻转过。

甚至不要求 $F$ 有限。若 $F$ 存在，内部可取

$$
D=\{y\in\nu:\exists X\in F\ (y\in A\triangle X)\}.
$$

第一条排除标记之间的伪差异，第二条补齐全部标记。于是 $D$ 给出全翻转行。反向若有全翻转行，所有标记必有共同内部上界。否则对内部无界差集递增枚举，就会把整个非标准 $\nu$ 严格保序地嵌入外部 $\mathbb N$。在共同上界处截断差集，再对它的内部幂集逐个翻转底行，便得到一张内部有限表，恰好覆盖标准系统。

特别地，若 $h$ 在 $\nu$ 中共尾，则 $\mathcal R_N(h)=\mathrm{Fin}$。所有无限子列也共尾。因此每一有限阶段都有全套合法行，连逐点命中的统一内部集合也不存在。这里没有违反收集公理，合法性引用了整列外部标记和全部标准下标，未给出一个带内部参数的统一分离公式。放弃合法性要求，直接取内部幂集就能逐点命中。

见 [WindowPool](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowPool.lean) 的 `finite_stage_l`、`hits_iff_l`、`pool_of_endpoint_l`、`Marks_l.no_pool_l`。

## 4　同一列标记上的 Cohen 读数与初等扩大

取外部可数、可计算饱和的 $M\models\mathrm{ZFC}$，固定有限元组 $a\in M^{<\omega}$，从一个实际的内部 Cohen 力迫泛型 $G$ 出发，在旧自然数序上记泛型读数为 $x$。可以在任意指定旧高度以上选出一列共尾标记 $h$，使所有外部消息 $r$ 对应的

$$
x_r=x\triangle\{h_i:i\in r\}
$$

同时满足以下结论。

* 每一条都由实际泛型商扩张给出，在地模型里没有完整代码，但每个内部有界截断都在地模型中。各扩张的标准系统均为 $\operatorname{SSy}(M)$。
* 在各自扩张中，$(x_r,\check a)$ 具有同一个完整标准一阶型。参数在选标记之前固定。事后增加一个不同位的位置作参数，就能区分那一位。
* 在同一份旧自然数序的识别下，两条读数能在某个 ZFC 模型中共同出现，恰好当 $r\triangle s$ 有限。必要性来自对称差与第 3 节，充分性来自有限翻转。将每个消息位放在无穷多个预定位置，可得到连续统多条两两不能共存的读数。

证明中，[JointDecision](../../YesMetaZFC/Model/SetTheory/Multiverse/JointDecision.lean) 利用可计算饱和性把固定名字元组的标准公式所对应的力迫真值集装入一个内部有限集，再由内部有限归纳得到一道同时决定所有标准回答的条件。稀疏融合保留此条件并逐个处理地模型稠密集。每个旧掩码的翻转由条件自同构给出。在原扩张里，支撑避开该条件的任意内部有界修改都可拉回旧掩码，故保留同一个完整型。

再取 $E=M[G]$ 的一次自然数超幂 $W=E^{\mathbb N}/U$，$U$ 包含所有尾集，$j$ 为对角嵌入。令 $H=[n\mapsto h_n]$，$D=[n\mapsto\{h_i:i<n\}]$。此时 $H$ 高于每个旧自然数，$D\subseteq H$。用 $D$ 的内部幂集对 $j(x)$ 翻转得到**同一张内部有限表**。对每条 $r$，取前 $n$ 个位置的截断再取超积即可。每个固定旧窗口只含有限多个候选差异，超滤可逐个判别，故窗口内没有额外点被翻转。内部有界修改保型的逐公式断言由初等性上移，因而表中每行仍有原完整型。

在这里，标准系统已经包含所有外部实数。即使只要求一张内部有限表在离散标记上覆盖全部消息，删去任意外部可数的旧编号名单后，仍有连续统多个不同的自然数编号落在某个内部界内。对可数 $E$，超幂的外部大小至多为连续统，所以下界可达。此结论未声称超幂中每行都对扩大后的地模型泛型。

见 [SparseTable](../../YesMetaZFC/Model/Forcing/Applications/Cohen/SparseTable.lean) 的 `Coin.separate_and_pack_l`、[WindowType](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowType.lean) 的 `Uniform_l.table_l`、[WindowRecovery](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowRecovery.lean) 的 `new_numbers_l`。预先指定旧前缀的版本见 [SparseTheory](../../YesMetaZFC/Model/Forcing/Applications/Cohen/SparseTheory.lean)。

## 5　同一个模型中的可读范围可以有多大差别

**本节取有限集理想。** [ColumnModel](../../YesMetaZFC/Model/SetTheory/Multiverse/ColumnModel.lean) 的 `same_type_l` 和 `read_iff_l` 已核验同模型比较，[ReadSpectrum](../../YesMetaZFC/Model/SetTheory/Multiverse/ReadSpectrum.lean) 还把全部理想放到了同一模型中。本节的同型对象是**标记列**，第 4 节的同型对象是**新实数**。

令 $M$ 为任意 $\omega$ 非标准的 ZFC 模型，在一个固定内部区间 $(d,H)$ 内取外部严格递增的 $p_j$，$j\in\mathbb N$。例如取非标准 $d$，$H=d+d$，$p_j=d+\overline{j+1}$。我们在一个共同初等扩张 $B$ 内为每个 $S\subseteq\mathbb N$ 安排标记列 $h^S$，使

$$
\operatorname{tp}_B(h^S/M)=\operatorname{tp}_B(h^T/M)
\quad\text{对所有 }S,T,\qquad
\mathcal R_B(h^S)=\{r:r\setminus S\text{ 有限}\}.
$$

这里完整型允许任意有限多个旧参数和有限多个标记常元。语言里没有额外指定整列的谓词。

**超滤。** 指标为 $(n,z)$，其中 $z_i=(a_i,b_i,c_i)$ 是自然数三元组。先用同一个非主超滤 $U$ 对前 $n$ 行依次按 $a_0,b_0,c_0,a_1,\ldots,c_{n-1}$ 从外向内取超滤量词，余下各行设为零。再从最外层对 $n$ 取 $U$ 极限，得到 $D$。每行只挑一项时，没用到的两个量词可消去，故任何固定挑法所得整列具有相同的推前超滤。前 $n$ 行所挑的值严格递增在 $D$ 下成立。

**共同模型。** 在 $M^I/D$ 中保留具有下述代表的元素。存在一个固定标准 $k$，代表函数只依赖 $n$、所有 $a_i$ 及前 $k$ 行的完整数据。所得子结构 $B$ 包含全部对角常值。有限组参数有共同的 $k$，对于任意存在公式，在 $M$ 中为每个参数取值元组选一个见证，无解时取固定默认值。把这个选择函数作用于参数代表，不会增加可见坐标。由 Łoś 和 Tarski–Vaught，$B$ 是初等子结构。这一步的选择在外部 ZFC 中进行。

令 $h^S_i$ 在 $i\in S$ 时为 $[p_{a_i}]$，否则为 $[p_{b_i}]$。每个单独标记都属于 $B$。上述投影同分布把任一有限标记元组和任意旧参数的一阶真值保持下来，因此所有列在 $M$ 上完整同型。所有标记都位于同一个 $(d,H)$ 内。

**可读下界。** 若 $r\setminus S$ 有限，在第 $n$ 阶段取所选标记中下标落在 $r\cap n$ 的点所成的集合。它只需要有限多行的第二坐标，代表符合限制。严格递增性与固定窗口内的有限选择给出式 (1)。

**可读上界。** 设改动集合的代表只用前 $k$ 行的完整数据。若某个 $i\ge k$ 属于 $r\setminus S$，则它命中 $[p_{b_i}]$。把测试点换为 $[p_{c_i}]$ 时，代表不使用 $b_i,c_i$，两个测试的超滤真值相同。这正是 `shadow_l`。于是它也命中 $[p_{c_i}]$。这个点与第 $i$ 个标记不同，且仍在第 $i+1$ 个标记以下、高于所有更早标记，违反式 (1)。故 $r\setminus S\subseteq k$。

由 $S=\mathbb N$ 可知这个共同模型的标准系统已经全满。取 $S=\varnothing$ 却仍只能读有限支撑。更一般地，$\mathcal R_B(h^S)\subseteq\mathcal R_B(h^T)$ 当且仅当 $S\subseteq^*T$。可读范围按包含关系排成 $\mathcal P(\mathbb N)/\mathrm{Fin}$ 的一个拷贝。

## 6　逻辑边界

对固定 $r$，式 (1) 的统一见证可写成 $\exists X\,\bigwedge_{k<\omega}\varphi_{k,r}(X)$，每个合取项都是带有限多个标记参数的一阶式。把合取移到存在量词之外便允许每个窗口各用一个见证。即使给出所有带有限多个标记常元的一阶真值，模型是否实现整个外部类型仍是额外的问题。若把标记关系作为谓词加入语言，或给出一个内部编号函数，观察条件就改变了。

这些论证没有给标准自然数添加最后一项，也没有说明通常的力迫新实数必然引入新的自然数。它们说明在指定窗口和允许的模型变动下，可以分别控制定位、收集及读回消息的能力。
