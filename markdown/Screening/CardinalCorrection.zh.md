# 夹逼基数的修正与小反例的压缩

这份笔记修正[《多个夹子能逼出什么》第 13 至 14 节](../LAVER_MULTI_SQUEEZE.md)。旧记号只在核对旧稿时保留。以下都是纸面证明，允许实数参数的地方另行指出。

## 1　旧数值恰是已有不变量

设 $\mathcal I$ 是可数集 $D$ 上包含有限集且有无限成员的理想。记

$$
J=\mathcal I^\perp
=\{X\subseteq D:\forall H\in\mathcal I\quad |X\cap H|<\aleph_0\}.
$$

$J$ 是真理想，$J^+$ 表示其补族。对 $J$，文献已经考虑过以下伪交数 $\mathfrak p_J$。取最小的族 $\mathcal F$，要求每个有限子族的交属于 $J^+$，同时不存在 $X\in J^+$ 满足对每个 $F\in\mathcal F$ 有 $X\setminus F\in J$。更确切地说取这样的族的最小基数。参见 [Borodulin-Nadzieja 和 Farkas 引言第三项](https://www.math.uni.wroc.pl/~pborod/preprints/cardinal_invariants.pdf#page=4)。该文后面研究的 Katětov 版本使用另一种定义。

**命题 1.** 旧稿中的 $\pi(\mathcal I)=\mathfrak p_{\mathcal I^\perp}$，而且两边由完全相同的约束族见证。

**证明。** $X\in J^+$ 恰好表示 $X$ 包含一个无限的 $\mathcal I$ 成员。因此两个有限相容条件等价。一个允许的模有限伪交本身就是模 $J$ 的正伪交。反过来，若 $X$ 是模 $J$ 的正伪交，取无限 $H\in\mathcal I$ 且 $H\subseteq X$。对每个 $F$，有 $H\setminus F\subseteq H\cap(X\setminus F)$，右边有限。一次取 $H$ 就同时处理了所有误差。证毕。

在 $\mathcal P(D)/J$ 中，以无限 $H\in\mathcal I$ 为代表的条件稠密，每个这样的条件以下恰是 $\mathcal P(H)/\mathrm{Fin}$。取一条由这些条件构成的极大反链，就把完备化分成至多 $\mathfrak c$ 个普通商代数的完备化。普通 $\mathcal P(\omega)/\mathrm{Fin}$ 的完备化也有相同分解形式。具体地，每块内都有大小为 $\mathfrak c$ 的极大反链，先取前缀路径构成的几乎不交族再扩充即可。两边都细分成 $\mathfrak c$ 块并逐块同构。因此这个伪交数可以区分给定的商代数表示，未必能区分其完备化。

## 2　哪些失败可以缩小

称 $H$ 为 $\mathcal F$ 的允许伪交，若 $H\in\mathcal I$ 无限且对所有 $F\in\mathcal F$ 都有 $H\subseteq^*F$。此节不预设有限相容。

**定理 2.** 设 $\mathcal I$ 是 $\kappa$ 个解析族的并。若 $|\mathcal F|<\mathfrak p$ 且 $\mathcal F$ 没有允许伪交，则已有大小至多 $\max(\aleph_0,\kappa)$ 的子族没有允许伪交。

**证明。** 把每个解析片换为其向下闭包中的无限成员。这仍解析，仍在 $\mathcal I$ 内，且一起覆盖所有允许见证。对一个这样的片 $\mathcal A$，用闭关系 $P(h,z)$ 编码，其中 $h$ 严格递增，$z\in\omega^\omega$。让 $z$ 同时写出一个较大的集 $B$ 及原解析片的闭投影见证，另要求 $\operatorname{ran}(h)\subseteq B$。该附加要求是闭条件。因而只要 $P(h,z)$，任一无限子序列 $h'$ 都有 $P(h',z)$，见证完全不用改动。

令 $T$ 为 $P$ 的等长有限前缀树。重复删点。在当前树内保留节点 $u=(s,t)$，当且仅当对每个有限 $\mathcal E\subseteq\mathcal F$ 都有严格延伸 $v=(s',t')$ 仍在当前树中，并且 $s'$ 在 $s$ 以后新增的每个数都属于 $\bigcap\mathcal E$。极限取交。删点后的节点集不必前缀封闭，后续只用延伸关系。因为节点可数，过程在某个可数阶段稳定。

若稳定部分非空，用条件 $(u,\mathcal E)$，其中 $u$ 在稳定部分，$\mathcal E$ 为有限约束。加强时可以增加约束，且延伸 $u$ 时新数必须满足先前所有约束。同一 $u$ 的条件可以把有限约束合并，所以偏序是 $\sigma$-中心的。任意长度下界都是稠密要求，把指定 $F$ 收入约束也是稠密要求。由 [Bell 定理](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/114/2/103171/on-the-combinatorial-principle-p-c)，少于 $\mathfrak p$ 个这样的要求可以同时满足。所得滤子的前缀并是 $T$ 的一条分枝，故给出允许伪交，矛盾。

故每个节点都被删除。为每个节点 $u$ 记下删除它的有限约束 $\mathcal E_u$，以及被删除的轮次。把所有这些约束合在一起只用到可数个 $F$。假若该子族在本片中有见证 $h,z$，就在 $h$ 中依次取数。每次看已取前缀和 $z$ 对应的等长前缀 $u$，再取一个更晚的数满足 $\mathcal E_u$。这总能办到，因为每次只要求有限多条几乎包含。由同一个 $z$ 可以见证任意子序列，每个新节点仍在原树中。它的删除轮次必须严格小于 $u$ 的删除轮次，否则 $u$ 被删除时还有合格延伸。无穷严格下降不可能。最后对各片所得可数子族取并。证毕。

**推论 3.** 若 $\mathcal I$ 解析，则 $\mathfrak p_J\in\{\aleph_0,\mathfrak p\}$。若 $\mathcal I$ 为 $\Sigma^1_2$，特别是余解析时，则

$$
\mathfrak p_J\in\{\aleph_0,\aleph_1,\mathfrak p\}.
$$

因为余解析集按良基树秩分成 $\omega_1$ 个 Borel 片，再取投影即可覆盖 $\Sigma^1_2$ 情形。有限相容传给任意子族，有限反例不存在。上界 $\mathfrak p$ 则由在任意无限 $H\in\mathcal I$ 内复制普通伪交反例得到。若复制族有外部伪交，和 $H$ 取交即得内部伪交。关于可数反例，与 [Dodos 和 Kanellopoulos 的 Fact 3 及 Proposition 5](https://arxiv.org/pdf/0805.2033#page=6) 中的 M-family 和选择性上理想判准一致。

这个证明保留了一条较数值更强的结论。给定失败的约束族，所取的小反例是它自己的子族。

## 3　无参数起点的三种读法

1. **直接读理想。** 若起点本身是有效 $F_\sigma$ 理想，则推论 3 只有 $\aleph_0$ 和 $\mathfrak p$ 两个选项。只允许占据有限多行的理想，以删去前 $n$ 行的约束见证 $\aleph_0$。允许几乎包含于偶数集的理想给出 $\mathfrak p$。
2. **只取安全组。** 对 Borel 相容族 $\mathcal C$，$S(\mathcal C)$ 为余解析。若含有限集且有无限成员，推论 3 给出三个候选值。这里没有证明只用 $S$ 就一定能实现与另外两值不同的 $\aleph_1$。
3. **再做一次存在读出。** 对 Borel 起点，$\Phi(\mathcal C)$ 至多为 $\Sigma^1_2$。若输出是理想且有无限成员，仍适用三值上界。反过来，每个无参数轻面 $\Sigma^1_2$ 的这类理想都能由一份有效 $F_\sigma$ 起点经这一步给出。

最后一句的构造如下。写目标族 $\mathcal D$ 为 $a\in\mathcal D\iff\exists b\,\forall y\,Q(a,b,y)$，其中 $b,y$ 为二进制实数，$Q$ 有有效 $F_\sigma$ 码。确实，内层余解析判断的失败可用一条自然数列路径见证。把路径用二进制分隔符编码，非法码或有限前缀已出错构成有效 $F_\sigma$。

用[《一次启动的超限筛选》第 3 节](../UNIFORM_TRANSFINITE_SCREENING.md) 的图。左顶点 $(a,b)$ 互相相容，不同右顶点 $y$ 互相冲突，左右边由 $Q$ 给出。相容族由有限相容表的路径几乎覆盖定义。固定表长、例外界和每条边的闭集编号后，有限表的实数参数处于紧空间，覆盖及边条件有效闭，投影仍有效闭。故起点为有效 $F_\sigma$。安全组只可使用通用左顶点。对无限 $A$，筛选后成员关系为 $\exists a,b\,(A\subseteq a\land\forall y\,Q(a,b,y))$，恰好是 $A\in\mathcal D$。有限 $A$ 两边均允许。

## 4　保留能分辨扩张的信息

令 $M\subseteq V$ 是具有相同自然数的传递 ZFC 地模型。设 $B_f=\{(i,j):j\le f(i)\}$，并令

$$
\mathcal I_M=\{X\subseteq\omega^2:\exists f\in M\cap\omega^\omega\quad X\subseteq^* B_f\}.
$$

若 $M$ 有长度为极限序数 $\delta$ 的严格最终递增共尾函数链，则旧稿的链证明给出

$$
\mathfrak p_{\mathcal I_M^\perp}=\min(\mathfrak p^V,\operatorname{cf}^V\delta).
$$

上界取链的共尾子列对应区域的补集，再用普通 $\mathfrak p$ 上界。下界为每个有限交选一份允许见证，在链中为它们取共同上界，再在该区域内使用 $\mathfrak p$。当 $M\models\mathfrak b=\mathfrak d=\kappa$ 时，逐步支配共尾族的当前项和先前少于 $\kappa$ 项即可取 $\delta=\kappa$。

特别地，$M=L$ 时 $\mathcal I_L$ 是无参数轻面 $\Sigma^1_2$ 理想，见旧稿第 14 节。若 $\omega_1^L=\omega_1^V<\mathfrak p^V$，第三种读法便能实现与另两值不同的 $\aleph_1$。这个例子没有把“第一轮输出”与“安全组本身”混在一起。

**命题 4.** 用 $\mathrm{RowFin}$ 表示每行有限的集族，用 $\mathrm{FewRows}$ 表示只占有限多行的集族。则

$$
\begin{aligned}
\mathcal I_M=\mathrm{RowFin}
 &\iff \forall g\in V\cap\omega^\omega\ \exists f\in M\cap\omega^\omega\quad g\le^* f,\\
\mathcal I_M^\perp=\mathrm{FewRows}
 &\iff \text{没有一个函数最终支配全部旧函数}.
\end{aligned}
$$

**证明。** 第一式用逐行最大值和 $g$ 的图互相转换，空行取零。第二式中，有限多行必与每个旧区域有限交。若有支配函数 $g$，则 $g+1$ 的图与每个旧区域有限交。反向若正交族有占无穷多行的 $X$，在这些行组成的无限集 $A$ 上各取一点 $h(i)$。对每个旧函数 $f$，除有限个 $i\in A$ 外有 $h(i)>f(i)$。令 $i_n=\min(A\setminus n)$，用旧函数 $k\mapsto\max_{j\le k} f(j)$ 检验，就知 $n\mapsto h(i_n)$ 最终支配 $f$。证毕。

所以把 $\mathcal I_M$ 和它的正交族一起保留下来，可以依次区分全体新函数均有旧上界、出现无界但没有支配函数、出现支配函数这三种情况。旧数值在保留 $\omega_1^L$ 的扩张中则总是 $\aleph_1$。
