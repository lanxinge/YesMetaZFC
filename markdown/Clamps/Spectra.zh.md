# 同一道标准割里能有多少种可读范围

[研究总纲](README.md) · [精确窗口的定义和初步判据](FiniteToGlobal.zh.md) · [Lean 汇总](../../YesMetaZFC/Model/SetTheory/Multiverse.lean)

这里把“有限与无限之间差多少”理解为一个分类问题。固定一个观察者能问出的全部指定问题，再改变标记列，记录哪些无限消息可以由模型里的单个集合给出。**先固定一个适当的模型、同一道割和一个完整一阶型，仍能实现自然数上的每一个理想。** 对原封不动的可数模型，另有一个每对只改动一位的精确分类。

以下结论均在外部经典元理论中陈述。理想和标记列是外部对象。模型内部只要求 ZF。这里的理想都包含有限集，允许退化为整个环境。没有文献优先权主张。

## 一　怎样测量有限阶段留下的自由度

令 $N\models\mathrm{ZF}$，令 $h=(h_i)_{i<\omega}$ 是外部严格递增的内部自然数列。定义

$$
r\in\mathcal R_N(h)
\quad\Longleftrightarrow\quad
\exists D\in N\ \forall k\in\mathbb N\quad
D\cap[0,h_k)=\{h_i:i<k,\ i\in r\}.
$$

与[前文](FiniteToGlobal.zh.md)等价，可以取任意固定底行，再以 $D$ 表示差集。每个标准窗口里，标记之间的点也要检查。记 $\mathcal S=\operatorname{SSy}(N)$ 为内部集合在标准数码上的全部外部迹。

有限消息一定可读，取并和作差也保持可读。若无限 $r$ 可读，$f$ 是 $r$ 的严格递增枚举，则

$$
\{s\subseteq\mathbb N:f[s]\in\mathcal R_N(h)\}=\mathcal S.
$$

这立刻给出一个判别式。

$$
\mathcal R_N(h)\text{ 是 }\mathcal P(\mathbb N)\text{ 上的理想}
\quad\Longleftrightarrow\quad
\mathcal S=\mathcal P(\mathbb N)\ \lor\ \mathcal R_N(h)=\mathrm{Fin}.
$$

若 $\mathcal S$ 不满而又能读某个无限支撑，那么沿这个支撑看，模型缺少的任何实数都会给出一个读不到的子支撑。不能把任意夹子的可读范围默认作理想使用。

见 [WindowAlgebra](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowAlgebra.lean) 中的 `readable_ideal_iff_l`。

## 二　同模型、同割、同型的完整分类

**定理 1**　给定任意 $M\models\mathrm{ZF}$，存在一个初等嵌入 $e:M\to N$，且 $\operatorname{SSy}(N)=\mathcal P(\mathbb N)$。可以为每个外部理想 $J$ 同时在 $N$ 中取一列 $h^J$，满足以下条件。

* 每一个标记都严格高于每一个旧标准数的像，严格低于每一个旧非标准自然数的像。$M$ 若非标准，随便固定一个旧非标准上界即可把全部列夹在同一内部有界区间内。
* 对任意 $J,K$，有 $\operatorname{tp}_N(h^J/e[M])=\operatorname{tp}_N(h^K/e[M])$。可以在公式中任取有限多个旧参数，并同时点名任意有限多个标记。
* $\mathcal R_N(h^J)=J$。所以，在上述同一个完整型的实现中，可读范围恰好遍历所有理想。

这里点名每个标记用的是常元。若把整个标记关系加作新谓词，观察条件已经改变。也没有声称各列之间存在模型自同构。自同构会搬运整份内部见证，故不同理想对应的列之间不可能存在逐项搬运的自同构。

Lean 入口为 [ReadSpectrum](../../YesMetaZFC/Model/SetTheory/Multiverse/ReadSpectrum.lean) 的 `universal_l`、`spectrum_classification_l`。原模型不需要可数或饱和。原模型若满足 ZFC，所得同一个 $N$ 也满足 ZFC。

### 证明

**限制依赖的超幂。** 超幂指标上给定一族依赖条件，每个条件要求代表函数在某些指标对上取相同值。假设有限多个条件可以共同放宽。只保留至少有一个合法代表的超幂元素。为有限组参数选共同的依赖界，在每个指标处按参数元组的实际值统一选存在见证，无解时取默认值。这仍给出服从同一依赖界的代表。Tarski–Vaught 因而给出初等子结构。选择发生在外部。相容的指标投影还能给出这些受限超幂之间的初等嵌入。

[SupportPower](../../YesMetaZFC/Model/SetTheory/Multiverse/SupportPower.lean) 形式化了此构造及 Łoś 读法。[SupportProjection](../../YesMetaZFC/Model/SetTheory/Multiverse/SupportProjection.lean) 和 [WindowTransfer](../../YesMetaZFC/Model/SetTheory/Multiverse/WindowTransfer.lean) 证明沿投影搬运的见证继续满足完整窗口条件。每个旧窗口的合法差异有限，所以初等扩大引入的新点不能额外成为差异。

**单个理想。** 取包含所有尾集的自然数超滤 $U$。指标是 $(n,z)$，其中 $z_i=(a_i,b_i,c_i)$。在前 $n$ 行上依次按 $a_0,b_0,c_0,a_1,\ldots,c_{n-1}$ 的次序从外到内取 $U$ 量词，后面各行填零，再从最外层对 $n$ 取 $U$ 极限。允许每个代表使用长度、全部第一列以及某个 $A\in J$ 上的完整行。

每行固定选一项时，另外两项的量词可消去。整个投影的分布与所选列无关。前 $n$ 行选出的数递增，每个固定行的值又超过所有标准界，这些断言分别在相应超滤意义下成立。把数换为原模型中的标准数码即可得到标准割中的标记。

任取 $S\subseteq\mathbb N$，在 $S$ 上选第一列，其余位置选第二列。由此得到

$$
\mathcal R(h^S)=\{r:r\setminus S\in J\}.
$$

若 $r\setminus S\in J$，每阶段取前 $n$ 行中应当翻转的点。这个集合的代表只需合法支撑。固定窗口内只有有限多个候选差异，超滤从中选出实际下标。反向若某份内部差集在支撑 $A$ 外命中被选的第二列标记，把该处测试点换成第三列，超滤真值相同。于是第三列也被命中，但它严格落在两个相邻标记之间，违反窗口条件。

见 [ColumnFilter](../../YesMetaZFC/Model/SetTheory/Multiverse/ColumnFilter.lean) 和 [ColumnModel](../../YesMetaZFC/Model/SetTheory/Multiverse/ColumnModel.lean)。这里 $S$ 改变时，模型和全部旧参数均固定。

**同时容纳所有理想。** 让每个理想有一份指标。先在有限索引表上逐次放入新的坐标族，每次把新族放在外层取超滤极限。旧族的第三列检验可以把新坐标当固定参数。对新族，先将其余变量的超滤真值算成一个谓词，它依旧不读取当前受到保护的那两项。最后沿包含每个指定索引的细超滤取极限。

在合并模型中，一个对象可依赖全部族，只要求针对每个 $J$ 分别有某个 $A_J\in J$ 限制该族的完整行。按指标投影，原先各族的可读消息全部保留。带其他参数的第三列检验排除额外消息。令每族 $S=\varnothing$ 即得目标理想。令某族 $S=\mathbb N$ 则全体消息均可读，故共同模型的标准系统全满。证明见 [ColumnProduct](../../YesMetaZFC/Model/SetTheory/Multiverse/ColumnProduct.lean) 和 [JointColumns](../../YesMetaZFC/Model/SetTheory/Multiverse/JointColumns.lean)。

## 三　原可数模型中的双列分类

令 $\mathcal S=\operatorname{SSy}(M)$。相对理想 $J\subseteq\mathcal S$ 包含所有有限集，对有限并封闭，并且只要求对落在 $\mathcal S$ 内的子集向下封闭。

**定理 2**　取任意一张能在内部按标准下标列出的严格递增表 $g$。把相邻两项作为一对。任取外部集合 $c$，令

$$
h^c_i=g_{2i+\mathbf 1_c(i)}.
$$

则对任意 ZF 模型都有

$$
r\in\mathcal R_M(h^c)
\quad\Longleftrightarrow\quad
r\in\mathcal S\ \land\ r\cap c\in\mathcal S.
$$

若 $M$ 外部可数，随 $c$ 变化恰好得到 $\mathcal S$ 上的全部相对理想。若 $M$ 还非标准，可在任意指定起点 $d$ 以上，取一段统一内部有界的连续后继作为 $g$。只需逐对选择相邻两点的哪一点留下。在这里不要求不同选择给出的一阶型相同。

**证明。** 把 $r$ 填回 $g$ 上，得到位于偶数位的 $r\setminus c$ 与位于奇数位的 $r\cap c$。模型能分别对两列做读出与合并，所以双列判据成立。所得族对标准系统内部的取子集和有限并都封闭。

给定相对理想 $J$，从外部枚举 $\mathcal S$。逐次处理所有 $(p,q)\in(\mathcal S\setminus J)\times\mathcal S$。到第 $n$ 步，在 $p$ 中取一个更大的新位置，避开枚举前 $n$ 项中属于 $J$ 的集合的并。这样的剩余位置有无穷多个，否则 $p$ 已属于 $J$。在该处让 $c$ 与 $q$ 相反，其余未选点设为零。每个 $p\in J$ 只与 $c$ 有限相交。每个 $p\in\mathcal S\setminus J$ 的 $p\cap c$ 则逐一避开了 $\mathcal S$ 中所有候选。因此所求相对理想恰好实现。

Lean 见 [PairRead](../../YesMetaZFC/Model/SetTheory/Multiverse/PairRead.lean) 的 `pair_read_l` 与 [PairIdeal](../../YesMetaZFC/Model/SetTheory/Multiverse/PairIdeal.lean) 的 `pair_classification_l`、`bounded_pair_l`。

## 四　两个范围的区别

| 固定的东西 | 可以改变的东西 | 精确的可读范围 |
|---|---|---|
| 一个统一构造的初等扩张、全部旧参数、标准割及完整型 | 选择该型的一列实现 | $\mathcal P(\mathbb N)$ 上的任意理想 |
| 一个给定的外部可数模型及其中一张可编号的递增表 | 每对选一个点 | $\operatorname{SSy}(M)$ 上的任意相对理想 |

第二条限制了标记的取法。一般标记列的可读范围甚至可能含有不属于标准系统的外部支撑，须单独分析。
