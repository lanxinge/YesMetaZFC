# 只改预先允许的轮次，能留下哪些球

[标准模型专题](README.md) · [一球构造](OneBall.zh.md) · [期限表分类](Trichotomy.zh.md) · [模仿历史](Imitation.zh.md)

球号和轮次从 0 开始。每轮有 $K$ 只新球，合法日程 $r$ 是单射且 $r(i)<K(i+1)$。按逐个球号看，终态是 $S_r=\omega\setminus\operatorname{ran} r$。固定允许改动的轮次 $E$。以下先假设 $E$ 无穷，允许任意稀疏。

## 先预留未来，容量才是充分条件

定义 $Q=\omega\setminus r[\omega\setminus E]$。这些是没有被任何固定轮次预约的球，包括可能从来不取的球。则 $S$ 可作新终态当且仅当

$$
 S\subseteq Q,\qquad
 |E\cap[0,n)|\le |(Q\setminus S)\cap[0,Kn)|\quad(\forall n).
$$

必要性来自单射和到达约束。充分性是按照升序，把 $E$ 的第 $i$ 项配给 $Q\setminus S$ 的第 $i$ 项。容量保证每次取球时已经到达。无穷多个可改轮次保证 $Q\setminus S$ 中每个球都被轮到。若 $E$ 有限，还必须要求剩余供应总数恰好等于 $|E|$。

因为 $r[E]$ 在每个前缀已经足够供应，**原终态的任意子集都可以单独指定为新终态**。比如 $r(i)=10i+9$，无论预先给的无穷集 $E$ 多稀疏，都能令新终态恰为 $\{10i:i\in A\}$，其中 $A\subseteq\omega$ 随意。证明见 [EditUrn](../../../YesMetaZFC/Model/SetTheory/Supertasks/EditUrn.lean) 的 `edit_iff_l`、`thin_l`、`family_l`。

任何关于单轮时间和球号的布尔观测 $P(i,x)$，在两个日程前 $n$ 轮的计数最多相差 $|E\cap n|$。每个 $n$ 甚至可以重选 $P$。若 $E$ 密度为零，所有这些按 $n$ 归一化的观测都分不清上述连续统种终态。这里说的是趋零误差下的计数，逐个编号无限等待仍能区分它们。

## 完整保留原终态后还能新增什么

令

$$
 s(n)=|r[E]\cap[0,Kn)|-|E\cap[0,n)|
     =|\{i\in E:i\ge n,\ r(i)<Kn\}|.
$$

它数的是已经到达、预约在未来可改轮次里的球。若要精确保留 $S_r$ 并另加 $D$，必须且只需

$$
 D\subseteq r[E],\qquad |D\cap[0,Kn)|\le s(n)\quad(\forall n).
$$

于是可增加至少 $m$ 只永久球，当且仅当 $s(n)$ 最终始终不小于 $m$。反向可选足够晚到达的 $m$ 只候选球绕过早期瓶颈。能实现的最大有限数，按允许无穷的惯例，恰为 $\liminf_n s(n)$。

更强地，若每个有限数都能增加，就存在一个固定无穷集 $D$，它的**每个子集**都可作为新增集合，且不牺牲原终态中的任何球。对每个 $m$ 取起点 $b_m$ 使此后 $s(n)\ge m$，依次选严格递增的候选球 $d_m\ge Kb_m$（从 $m=1$ 起）。若前 $Kn$ 中有 $m$ 只入选，则 $n>b_m$。证明见 [UrnSlack](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnSlack.lean) 的 `slack_count_l`、`can_add_iff_l`、`at_least_iff_l`、`infinite_add_l`。

## 一次清空歧义就能承载全部解析复杂度

固定同一组 $K,r,E$，只允许日程在 $E$ 上不同。以下等价，这一部分无需预设 $E$ 无穷。

1. 有一条相容的清空日程 $f$ 和一条相容的不清空日程 $g$。
2. 对任意解析集 $P\subseteq\omega^\omega$，有一个联合闭的输入与日程关系 $C$。每个允许的日程合法相容。对每个 $n$，有统一界 $m$，对每个输入都能选择一个允许日程在 $m$ 轮内清除所有小于 $n$ 的球。输入有清空解当且仅当它属于 $P$。而且相对于同一个清空参考 $f$，每个时刻的已取球集合至多替换一只球。
3. 即使只要求联合闭、合法相容和上述有限批次可解，就能得到一个非 Borel 的清空问题。
4. 所有相容的清空日程不能由可数多张逐项期限表覆盖。

关键在 $1\Rightarrow2$。以 $f$ 为基准，$g$ 至少留下一个球，故充分晚的 $s_f(n)\ge1$。从此可以递归取严格递增的 $h(i)\in E$，让 $f(h(i+1))<K(h(i)+1)$。于是下一轮例外原本要取的球，在这次例外时已经可取。沿这些轮次嵌入[一球日程](OneBall.zh.md)，其他轮保持 $f$。把虚拟编号 $j$ 送到实际球 $f(j)$，既保留单射和到达规则，又保留清空与否。

由解析非 Borel 例子得 3。若可数多张期限表足够，则清空问题为可数个闭集的并，与 3 矛盾。没有清空歧义时，成功日程要么为空，要么是整个相容闭空间，因而存在一张共同期限表。结合[三分定理](Trichotomy.zh.md)，有歧义时的最小表数是经典支配数 $\mathfrak d$。此处参考 $f$ 可以依赖 $K,r,E$，无需等于原始基准 $r$。

见 [UrnRelay](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnRelay.lean) 的 `relay_of_ambiguity_l`、`Ambiguous_l.complete_l`、`ambiguity_iff_l` 与 [UrnClassification](../../../YesMetaZFC/Model/SetTheory/Supertasks/UrnClassification.lean) 的 `zero_one_l`。这也说明为什么“所有允许操作都只改一球”仍可能在无限问题上留下很大的自由度。
