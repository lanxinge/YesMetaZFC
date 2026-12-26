# 探索 07　可数覆盖如何控制新泛 Baire 集

[问题背景和序数可定义实数判据](LAR_AD_PLUS_BOUNDING.md) · [局部稳定化](LAR_AD_PLUS_EXPLORATION.md)

本篇用同一棵旧树同时表示地面与一次小扩张的整个局部点类。差别在于两边能用哪些可数列选取输入字母。由此得到可数覆盖下的 Wadge 共尾性。表示定理用[半尺度篇第 2 节](LAR_AD_PLUS_SEMISCALE.md#2-高塔给出弱齐性清单)的弱齐性清单、超滤的提升以及局部稳定化，不使用带谓词真值表。最后一节另行采用共同映射推导一个结果。

## 1. 结论

令 $\lambda$ 是一列严格递增的 Woodin 基数的上确界，$\Gamma=\mathrm{UB}_\lambda$。设 $g$ 为大小 $<\lambda$ 的地面偏序 $\mathbb P$ 的泛型。若

$$
 \forall s\in V[g]\quad
 s\text{ 是可数序数集}\ \Longrightarrow\
 \exists t\in V\ (t\text{ 在 }V\text{ 中可数且 }s\subseteq t),
 \tag{CC}
$$

则对每个 $Y\in\mathrm{UB}^{V[g]}_\lambda$，都有 $A\in\Gamma$ 和扩张中的非扩张 $f:B_g\to B_g$ 满足
$$
 Y=f^{-1}[A_g].
 \tag{P}
$$

这里 $B_g=(\omega^\omega)^{V[g]}$。(P) 不使用上方可测基数。将 $\lambda$ 在真类多个 Woodin 中取得足够大，立即得到全部泛 Baire 集的版本。特别地，proper 力迫有 (CC)，从而满足 (P)。证明并不以 $\operatorname{cf}(\theta_{\mathrm{uB}})=\omega_1$ 为前提。

### 1.1 更精确的共同表示

写 $\Gamma'=\mathrm{UB}_\lambda^{V[g]}$。即使不假设 (CC)，对给定扩张也有一个地面字母表 $Z$，其中指定一个空标记 $\bot$，以及一棵地面树 $W$，使两边各自满足
$$
 \begin{aligned}
 A_c&=\{x\in\omega^\omega:c\circ x\in p[W]\},
       \qquad c:\omega\to Z,\quad c(0)=\bot,\\
 \mathrm{UB}_\lambda
     &=\{f^{-1}[A_c]: c\text{ 如上},\
                  f:\omega^\omega\to\omega^\omega\text{ 非扩张}\}.
 \end{aligned}
 \tag{P0}
$$
所有序列、映射和投影都按所在的一侧解释。旧 $c$ 在新一侧所得的 $A_c$ 恰是地面 $A_c$ 的规范延拓。地面可以取 $|Z|<\lambda$，辅助字母表也有这个界。$Z,W$ 固定在所有待表示的实数集之前。选取它们时允许先知道两侧的稳定化界，未要求对所有未来扩张使用同一棵树。

### 1.2 高度与字母

小力迫保持给定序列充分高的 Woodin 余列，见[小力迫比较第 2 节](LAR_AD_PLUS_GENERIC.md#2-保持性和量词顺序)中关于 Woodin 的论证。用[稳定化 E1](LAR_AD_PLUS_EXPLORATION.md#1-可以只检查一个有界阶段)分别在地面和扩张中取界。选余列中的三项
$$
                        \nu<\delta<\Delta<\lambda
$$
使 $\nu$ 高于两边稳定化的相应后继基数、$|\mathbb P|$ 及地面 $2^{|\mathbb P|}$。两边的 $\nu$ 都强不可达，所以也高于各自的连续统。特别地，两边都有 $\mathrm{UB}_\nu=\mathrm{UB}_\lambda$。

在地面把 $Z$ 取为 $\bot$ 以及所有下述带标签的超滤
$$
       (k,n,v),\qquad 0<k<\Delta,\quad n<\omega,\quad
       v\text{ 是 } k^n\text{ 上 }\nu\text{-完备的超滤}.
$$
$k$ 是序数。每个条目都属于 $V_\Delta$，故 $|Z|\le\Delta$。两条目 $i\triangleleft j$ 表示底字母 $k$ 相同，前者维数较小，且是后者沿初段的投影。空标记不参加比较。

## 2. 新超滤的旧迹

**引理 P1。** 设 $I\in V$ 非空，$\mu$ 是 $V[g]$ 中 $I$ 上的 $\nu$-完备超滤。则
$$
 u=\mu\cap\mathcal P(I)^V\in V,\qquad
 \mu=\{D\subseteq I:\exists E\in u\ E\subseteq D\}.
$$
$u$ 在地面 $\nu$-完备。

**证明。** 在一个迫使超滤性质的条件 $p$ 以下工作。若有 $r\le p$，使没有任何加强能同时判定所有旧子集是否属于 $\dot\mu$，便可在地面对每个 $q\le r$ 选一个未被 $q$ 判定的旧子集 $E_q$。按对所有 $E_q$ 的隶属模式分割 $I$。分块在地面给出，至多 $2^{|\mathbb P|}<\nu$ 块，并且在扩张中仍覆盖同一个 $I$。所以 $r$ 迫使某一块有测度一。加强到 $q\le r$ 决定具体分块，则 $q$ 已决定 $E_q$ 的测度，矛盾。因此能同时判定的条件稠密。取泛型中的一个这样的条件，按其力迫关系在地面分离出 $u$。对旧列的完备性由 $\mu$ 立即得到。关于小力迫和高完备超滤，也可参见 [Steel 命题 4.4](https://math.berkeley.edu/~steel/papers/dm.pdf#page=20)。

反之，对地面的 $\nu$-完备超滤 $u$ 和新子集名 $\dot D$，在任意给定条件下对每个 $i\in I$ 加强以决定 $i\in\dot D$。因条件数 $<\nu$，同一条件会在一个 $u$-大集上决定同一侧。泛型命中该稠密要求，故 $D$ 或其补集包含旧 $u$-大集。这也证明扩张超滤由迹唯一决定。$\square$

记这样生成的提升为 $u^g$。根据同一论证，初段投影关系在取迹和提升时都保持。还将使用如下版本。若 $h:I\to\beta$ 是新序数值函数，则存在旧 $h_0:I\to\beta$ 与之在 $u^g$-大集上一致。只需把上段的逐点决定成员性改成逐点决定函数值。先按所用条件分组，各点的序数值允许不同。

对任意大小 $<\nu$ 的力迫，提升仍 $\nu$-完备。给定一条短的新大集列，逐项选择被包含的旧大集名。在固定列长和要求的条件下，每个位置的可能旧值至多为偏序大小。把所有位置的所有可能旧值在地面取交，仍为大集，且包含在新列每一项中。

## 3. 一棵树和它的可数限制

### 3.1 全部字母上的树

对每个 $k$，在地面取正则基数 $\chi_k$ 严格位于 $\max(|k|,\nu)$ 与 $\Delta$ 之间。小力迫后它仍是正则基数。固定地面编号，以 $\Delta$ 的元素表示所有要用的旧函数。给定 $z\in Z^\omega$，对 $z(i)\ne\bot$ 记其三个分量为 $k_i,n_i,v_i$。定义树 $W$，分支要求对每个非空位置 $i$ 指定地面函数
$$
                          h_i:k_i^{n_i}\to\chi_{k_i},
$$
并在 $z(i)\triangleleft z(j)$ 时要求
$$
       \{w\in k_j^{n_j}:h_j(w)<h_i(w\upharpoonright n_i)\}\in v_j .
       \tag{P1}
$$
空标记使用一个固定默认值。要求对所有成对出现的条目执行，不要求 $i<j$。有限节点核对所有已出现的对。每个函数都在地面 $V_\Delta$ 内，因而得到一棵 $Z\times\Delta$ 上的地面树。

对地面或任意大小 $<\nu$ 的扩张，将条目中的超滤在相应模型内提升。称 $z$ 有适当的链，若其值域包含一条无穷 $\triangleleft$ 链，且沿链的超滤**整列可数完备**。精确说，给每项指定一个测度一集合后，可以找到同一 $a\in k^\omega$ 在各相应长度都命中。则
$$
                          z\in p[W]\quad\longleftrightarrow\quad
                          z\text{ 没有适当的链}.
                          \tag{P2}
$$

若 $W_z$ 有分支且 $z$ 有适当的链，沿链取 (P1) 的下降大集，整列完备性给出无穷严格下降的序数列，矛盾。

反向固定 $z$，可允许它是新序列。仅在其**可数值域**上进行[半尺度篇第 3 节](LAR_AD_PLUS_SEMISCALE.md#3-为清单作一棵-martinsolovay-树)的良基秩构造。每条可能的链都没有整列完备性，取一份失败见证。经过一个固定条目的链至多有连续统多条，小于 $\nu$，故对应见证的交仍为大集。对同一个 $k$，在这些大集的各点上按相容延长取良基秩，得到取值小于 $\chi_k$ 的函数。对不同 $k$ 分开做，重复条目可用同一函数。

在扩张中这些秩函数可能是新的。由引理 P1 后的函数版本逐个换成在相应超滤下几乎处处相等的旧函数。相邻两项的替换因初段投影相容而仍满足下降要求。替换后的比较集是旧集合，故也属于对应旧超滤。只需每个函数是旧的，整列允许是新的。这给出 (P1)，从而 (P2) 成立。

### 3.2 每份可数清单都有互补树

固定旧 $c:\omega\to Z$，$c(0)=\bot$。$A_c$ 的正树直接把第一坐标逐位通过 $c$ 后使用 $W$。构造负树时，先对 $\operatorname{ran}(c)$ 中每条不满足整列可数完备的地面链，选一份失败见证。在每个条目处将所有有关的大集相交为 $F_i$，空交为全域。这里 $i$ 表示条目本身。清单可数，故仍只取小于 $\nu$ 个集合的交。

负树搜索一条出现在 $c\circ x$ 值域中的无穷 $\triangleleft$ 链和 $a\in k^\omega$，使沿链在相应维数都命中 $F_i$。每次还写下一个自然数见证该条目在输入中的位置，待该位已读时核验。各初段命中条件同样延迟至资料足够时核验。由此得到闭条件。

地面中负树若有枝，所选链不可能是预先排除的任一条坏链，故是适当的链。因此地面正负投影不交，纤维积的秩在任意扩张中继续排除交叠。任一大小 $<\nu$ 的扩张中，若新输入有适当的链，旧 $F_i$ 在提升超滤中仍为大集，故负树有枝。若无这样的链，(P2) 给出正树分支。于是该对树见证 $A_c\in\mathrm{UB}_\nu$，还证明 (P0) 所要求的规范延拓等式。

对扩张里才出现的 $c$，在扩张中重作本节。先用条目的提升超滤构造相应的树对。旧 $W$ 此时给出的实数集由 (P2) 与新构造一致。只需证明这个集合在扩张中属于 $\mathrm{UB}_\nu$，因此这里也可以用新函数编号作正树。这一步不要求扩张里的 $c$ 已在地面。结合稳定化，(P0) 右侧在两边都包含于左侧。

### 3.3 为什么每个局部泛 Baire 集都能这样表示

在任一边给定 $Y\in\mathrm{UB}_\lambda$。对它使用[半尺度篇的 (S02)](LAR_AD_PLUS_SEMISCALE.md#23-从整族超滤变为可数清单)。该论证可指定高塔高度为 $\Delta$，临界点 $k$ 取在 $\delta$ 和 $\Delta$ 之间。于是有一列 $k$-完备超滤 $w_i$，各自有维数 $n_i$，使 $x\notin Y$ 恰好表示存在一条有效且整列可数完备的无穷链。第 $i$ 项是否有效仅依赖 $x\upharpoonright n_i$。

在扩张中用引理 P1 逐项取迹，在地面就用原条目。这些都是 $Z$ 中的非空条目，投影关系在取迹和提升时等价。令 $c(0)=\bot$，$c(i+1)$ 为第 $i$ 个条目。取严格递增的自然数列 $t_i$ 使 $t_i\ge n_i$。令 $f(x)(t_i)=i+1$ 当且仅当该项有效，其他位置统填零。于是 $f$ 非扩张，且 $c\circ f(x)$ 的非空值域恰好是全部有效条目。由 (P2)，
$$
                   x\in Y\quad\Longleftrightarrow\quad f(x)\in A_c .
$$
这完成了 (P0) 的证明。所用 $Z,W$ 不依赖 $Y$。

## 4. 用一份旧的可数清单吸收新清单

回到给定的小扩张。若满足 (CC)，把表示新 $Y$ 的 $c$ 的值域用地面良序编号，取旧可数覆盖。于是有地面清单 $d:\omega\to Z$，$d(0)=\bot$，$\operatorname{ran}(c)\subseteq\operatorname{ran}(d)$。在扩张中取
$$
                    r(i)=\min\{j:d(j)=c(i)\}.
$$
逐个字母作用的映射 $x\mapsto r\circ x$ 是非扩张的，且 $d\circ r=c$。由第 3.2 节，
$$
             Y=f^{-1}[A_c]=\{x:r\circ f(x)\in(A_d)_g\}.
$$
两次非扩张映射复合仍然非扩张。$A_d$ 是地面 $\Gamma$ 成员，故得到 (P)。

### 4.1 适用的力迫

* **Proper 力迫。** 对一个可数序数列的名字，在足够大结构中取包含该名字和初始条件的可数初等子模型 $M$，再取 $M$-泛型加强。由逐位决定的稠密集，每个值都落在 $M$ 内。$M$ 的对应序数部分就是地面可数覆盖。仓库的[`proper_name_cover_l` 和 `proper_cover_dense_l`](../YesMetaZFC/Model/Forcing/Proper/Preservation/Cover.lean#L82) 已有这部分构造。
* **只需覆盖可能的值。** 若 $\mu=\max(\aleph_0,|\mathbb P|)$，每个新可数序数列的各位可能值合起来，在地面至多有 $\mu$ 个。故只需对 $\mu$ 的新可数子集要求 (CC)。当 $|\mathbb P|\le\aleph_1$ 且 $\omega_1$ 保持时，这一条件自动成立。
* **有限层的基数界。** 若 $|\mathbb P|\le\aleph_n$，其中 $n<\omega$，并且每个旧 $\aleph_i$（$1\le i\le n$）在扩张中的共尾性仍不可数，则也有 (CC)。对 $i$ 归纳，把新可数子集先界在某个旧 $\alpha<\aleph_i$ 内，再用地面单射把 $\alpha$ 送入 $\aleph_{i-1}$。有限次便降到 $\omega$。这个归纳不能直接越过 $\aleph_\omega$。
* **不增加可数序数列。** 此时清单 $c$ 及非扩张函数的实数码都是旧的，输入实数也都是旧的，所以 $\Gamma'=\Gamma$。这比单独假定不增加实数更强。

若力迫把某个旧的不可数正则基数的共尾性变为 $\omega$，则新共尾列不可能被旧可数集覆盖。这说明为什么只用“保持平稳集”不能直接套用本证明。

## 5. 取消 (CC) 后剩下的精确问题

给定此次选取的 $Z,W$，由 (P0)，[Wadge 共尾性 (B)](LAR_AD_PLUS_BOUNDING.md#1-局部版和全局版)等价于
$$
 \forall c\in(Z^\omega)^{V[g]}\quad
 \exists d\in(Z^\omega)^V\qquad A_c\le_W (A_d)_g .
 \tag{P3}
$$
这里只量化首位为 $\bot$ 的清单。正向用 (B) 找到一个旧 $A$，在地面对 $A$ 应用 (P0)。旧连续归约在扩张中仍成立，见[小力迫比较第 4.3 节](LAR_AD_PLUS_GENERIC.md#43-并映射及其实数集作用)。反向把新 $Y$ 写成 $A_c$ 的非扩张原像即可。

还可把 (P3) 中的连续归约全部加强为非扩张归约。若 $u$ 是从 $A_c$ 到 $(A_d)_g$ 的连续归约，逐步读取输入并输出 $u$ 的值。每轮最多写一位真正输出。若下一位尚未由已读输入决定，就填零。由连续性和自然数归纳，每一位真正输出最终都会写到。新映射非扩张，除添入空标记外，$d$ 所读到的非空值域完全相同。由 (P2) 归属不变。

给定一份 $c$ 的名字，逐位取决定其值的极大反链，可以把该名字所有可能用到的字母限制在一个大小至多为 $\max(|\mathbb P|,\aleph_0)$ 的旧子表内。要从 (P3) 推到一般 SSP，需要控制这种子表上新增的可数选择。不存在旧可数覆盖只排除了第 4 节的直接重编号，尚不能排除别的非扩张归约。

## 6. 对单谓词并模型的含义

若 (B) 成立，每个新 $Y$ 都由一个 $A_g$ 和一个新实数编码的连续函数定义。故
$$
 \mathcal U'=\bigcup_{A\in\Gamma} L(A_g,B_g)^{V[g]} .
$$
在[共同映射 (U7)](LAR_AD_PLUS_UNION.md#5-对每一个指定模型同时初等)的前提下，$J:\mathcal U\to\mathcal U'$ 对 $\Sigma_1$ 公式双向保真。正向在一个共同单谓词模型中选取见证，使用该模型上的初等性及有界绝对性。反向，目标中的见证属于某个 $L(A_g,B_g)$。将原参数所在的有限多个旧模型和 $C_A$ 用标记并合到一个旧 $C_F$。其目标模型已含这份见证，故原 $C_F$ 中有相应见证。再次用有界绝对性即可。

这仍不意味着任意交替量词的真值都能传递。特别是不能在目标模型的见证选定后，把遍历整个新点类的全称量词限制到某个单谓词模型。

## 7. 用较大字母表限制可能的反例

下面的限制用前五节和双树决定性。与第 6 节的共同映射无关。其出发点是把许多可数清单放到一次博弈中比较。

### 7.1 基数条件

固定 $\mu=\max(\aleph_0,|\mathbb P|)^V$。令 $\rho$ 是小于 $\lambda$ 的无限地面基数。只在 $\rho$ 上要求
$$
    u\in V[g],\quad u\subseteq\rho,\quad |u|^{V[g]}\le\aleph_0
    \quad\Longrightarrow\quad
    \exists w\in V\ (u\subseteq w\subseteq\rho,\ |w|^V\le\aleph_0).
    \tag{P4}
$$
例如 $\rho=\omega$ 时自动成立。$\rho=\omega_1^V$ 且 $\omega_1$ 保持时，新可数子集在旧 $\omega_1$ 下有界，故也成立。

把第 1.2 节的 $\nu$ 取得更高，使另有一枚原列中的 Woodin 基数 $\epsilon$ 满足 $\max(\rho,\mu)<\epsilon<\nu$。记 $\mathrm{UB}_\nu(\rho)$ 为 $\rho^\omega$ 上有一对 $<\nu$ 绝对互补树的集合族，$\rho$ 取离散拓扑。以下 $\operatorname{cof}_W$ 表示在连续归约关系下共尾子族的最小基数。这里不需要先证明全部 Wadge 度良序化。

**定理 P2。** 假设 (P4)。若本次扩张不满足 (B)，则在地面有
$$
 \boxed{\quad
 \rho<\operatorname{cof}_W(\mathrm{UB}_\nu(\rho))
 \ \le\ \operatorname{cof}([\mu]^{\le\rho},\subseteq) .
 \quad}
 \tag{P5}
$$
右边是按包含共尾的子集族的最小大小。以上结论对原列中所有足够高的 $\nu$ 都适用。

### 7.2 严格下界

这里不需要反例假设。对任意非空的至多 $\rho$ 个 $\mathrm{UB}_\nu(\rho)$ 集合，添重复项后按 $\rho$ 枚举，以首字母作标签取并为 $D$。正负树分别按相同标签取并，故 $D\in\mathrm{UB}_\nu(\rho)$。每个分量都可连续归约到 $D$。

把 $\rho$ 重新编号为一个等待符号和 $\rho$ 个真正字母。记 $J(D)$ 为所有真正字母出现无穷多次、且删去等待符号后所得序列不在 $D$ 中的输入。这个集合仍在 $\mathrm{UB}_\nu(\rho)$。正侧用依次出现的真正字母的位置和 $D$ 负树的分支作见证。负侧或从某个位置起全为等待，或同样用序列位置和 $D$ 的正树分支。位置记录须检验其间所有略去的字母都是等待符号。这些都是可由有限节点核验的条件，且扩张中仍穷尽两侧。

若 $f$ 连续且 $J(D)=f^{-1}[D]$，递归构造一个输入 $z$。已写了 $m$ 个真正字母时，将当前有限串临时延长为其余各位全等待的无限序列。由连续性，只要再补有限个等待符号即可决定 $f$ 的第 $m$ 位。接着把该位的真正字母写入 $z$。极限时删去等待符号所得序列恰为 $f(z)$。于是 $z\in J(D)$ 当且仅当 $f(z)\notin D$，矛盾。故任何至多 $\rho$ 个集合都不共尾。

### 7.3 把一份新反例放到一个旧字母表

取 $Y\in\Gamma'$，它不能连续归约到任何旧解释。由 (P0)，在扩张中有 $Y=f^{-1}[A_c]$。用第 5 节逐位取反链的办法，得到含 $\bot$ 的地面 $S\subseteq Z$，大小至多为 $\mu$，且 $\operatorname{ran}(c)\subseteq S$。在地面写
$$
                        D_S=p[W]\cap S^\omega .
$$
第 3.2 节的证明逐字适用于这个可能不可数的字母表。关键计数为 $|S|^\omega<\nu$，由 $\mu<\nu$ 和强不可达性成立。所有经一个条目的坏链的见证仍可取交。故 $D_S$ 在 $S^\omega$ 上有 $<\nu$ 绝对互补树，并且在 $V[g]$ 中按同一个 $W$ 解释。

**断言。** 没有地面 $B_0\in\mathrm{UB}_\nu(\rho)$ 和地面连续 $h:S^\omega\to\rho^\omega$ 使 $D_S=h^{-1}[B_0]$。

否则，将 $h$ 的有限前缀表带到扩张。每个输出长度所对应的“仍未决定”输入树在地面无枝，良基秩排除新枝，因此表在新输入上仍全域连续。地面的归约等式也保持。若有相反的两侧分支，在地面将两树和前缀表的有限一致性条件同步所得的无枝树就有了新枝。

于是在 $V[g]$ 中，$x\mapsto h(c\circ f(x))$ 连续地把 $Y$ 归约到 $(B_0)_g$。该映射所有输出用到的**字母**至多可数。对每一位，不同输出字母对应不交的非空开集，每个这样的开集有不同的自然数基指标。用 (P4) 给全部字母取地面可数覆盖，取旧枚举 $e:\omega\to\rho$ 覆盖它们。将输出每位换成 $e$ 的最小原像，仍是连续函数。它把 $Y$ 归约到旧集合
$$
                \{x\in B:e\circ x\in B_0\}
$$
的新解释。该旧集合属于 $\mathrm{UB}_\nu(\omega)=\Gamma$，直接逐位拉回互补树就给出解释等式。这与 $Y$ 的选取矛盾。

### 7.4 第一方胜策的值域

任取地面 $B_0\in\mathrm{UB}_\nu(\rho)$。在地面作无等待的博弈。第一方逐位写 $s\in S^\omega$，第二方逐位写 $z\in\rho^\omega$，第二方目标为
$$
                      s\in D_S\quad\longleftrightarrow\quad z\notin B_0 .
$$
此博弈决定。把两类字母用同一个小于 $\epsilon$ 的序数及两个满射解码，两方各自在自己的回合使用对应满射。可在地面预定两个截面，因而编码博弈的胜策能传回原博弈。收益由两对树作有限布尔运算及逐位读取而得，树在大小 $<\nu$ 的力迫下仍互补。由于 $\epsilon<\nu$，条件恰可使用 [`td_determinacy_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L714)。重编号使着法集本身位于 $V_\epsilon$，未要求超滤条目的秩都这么低。

第二方不能胜，否则它会把 $D_S$ 连续归约到 $\rho^\omega\setminus B_0$，与上一节断言矛盾。因此第一方有胜策。让第二方输入任意 $z$，第一方输出 $s$，得
$$
                         z\in B_0\quad\longleftrightarrow\quad s\in D_S .
$$
这个应答连续，且仅由第二方的有限历史决定，所有可能输出字母落在某个地面 $S_0\subseteq S$，$|S_0|\le|\rho^{<\omega}|=\rho$。

取 $[S]^{\le\rho}$ 中按包含共尾的一族 $\mathcal C$，大小至多为 (P5) 右侧，可由把 $S$ 单射到 $\mu$ 后取逆像得到。给各成员添上 $\bot$，固定满射 $e_C:\rho\to C$。形成
$$
               D_C^*=\{z\in\rho^\omega:e_C\circ z\in D_S\}
                        \qquad(C\in\mathcal C).
$$
每个 $D_C^*$ 都在 $\mathrm{UB}_\nu(\rho)$ 中。选 $C$ 包含第一方胜策的 $S_0$，再对第一方输出逐位取 $e_C$ 的最小原像，便把 $B_0$ 归约到 $D_C^*$。这族集合在 $B_0$ 选定以前已固定，故它共尾。定理 P2 得证。$\square$

### 7.5 两个代入

* 取 $\rho=\omega$。若采用主证明的可测上界，$\operatorname{cof}_W(\Gamma)=\operatorname{cf}(\theta)$，由 U1 的严格比较和不存在最大单谓词模型可知。因此 $\operatorname{cof}([\mu]^{\le\omega},\subseteq)<\operatorname{cf}(\theta)$ 足以推出 (B)，不必要求 (CC)。
* 取 $\rho=\omega_1^V$。若力迫保持 $\omega_1$ 且 $\mu\le\aleph_2$，一旦 (B) 失败，必有 $\mu=\aleph_2$ 且 $\operatorname{cof}_W(\mathrm{UB}_\nu(\omega_1))=\aleph_2$。因为当 $\mu\le\aleph_1$ 时右界为一，而 $[\aleph_2]^{\le\aleph_1}$ 有由所有真初段组成的共尾族。更一般地，若 $\mu=\rho^+$ 且 (P4) 成立，失败就迫使这个较大字母表上的 Wadge 共尾数恰为 $\rho^+$。

若采用真类多个 Woodin 的全局版本，固定字母表后可给所有失败的互补树测试取共同界，所以 $\nu$ 也可大到使相应点类稳定到对所有大小都能取绝对互补树的版本。上述推论没有从 $\operatorname{cf}(\theta)=\omega_1$ 推出更大字母表的共尾数。任意 SSP 力迫不必有大小 $\aleph_2$ 的稠密子序。

## 8. 判定某种大小的力迫能否破坏共尾性

本节允许所有集合力迫，不附加保持平稳集的要求。固定无限基数 $\mu<\lambda$。对不同字母表的集合仍用 $\le_W$ 表示存在从左侧序列空间到右侧序列空间的连续归约。

### 8.1 两个关于字母表的事实

**固定字母表也稳定。** 对任意固定的无限基数 $\tau<\lambda$，有
$$
              \mathrm{UB}_{\delta_i^+}(\tau)=\mathrm{UB}_\lambda(\tau)
              \qquad\text{对所有充分大的 }i .
              \tag{P6}
$$
从第一项高于 $\tau$ 的 Woodin 开始使用[稳定化 E1](LAR_AD_PLUS_EXPLORATION.md#1-可以只检查一个有界阶段)的论证。具体地，有限布尔组合用树的有限积及标记并。连续原像按有限前缀表作树，未决定的输入树的良基秩保证力迫后仍全域，因而保留互补性。两个禁止等待的比较博弈改为各写一个 $\tau$ 中的字母，双树定理仍适用。若有无穷严格下降，两种相反符号的收缩映射将产生一个从 $2^\omega$ 到 $\tau^\omega$ 的连续映射，单比特翻转恰好翻转首个集合的原像。该原像有 Baire 性质，因为[定理 T 第 2 节](LAR_AD_PLUS_TREES.md#2-从互补树到连续原像)的反链论证只需能决定有限输出字母，源空间仍为可数基的 $2^\omega$。这就得到相同的矛盾。最后用带标签的树并取得共同树对。

**归约只需检查小字母子集。** 若 $D\in\mathrm{UB}_\lambda(\mu)$，$A\in\mathrm{UB}_\lambda(\rho)$，$\rho<\lambda$ 是无限基数，则
$$
 D\le_W A\quad\Longleftrightarrow\quad
 \forall S\in[\mu]^{\le\rho}\quad
     D\cap S^\omega\le_W A\ \text{（左侧空间为 }S^\omega\text{）}.
 \tag{P7}
$$
正向用限制。反向作允许第二方等待的 Wadge 博弈，第二方须写出无穷多个真正字母且两边归属相同。用第 7.2 节的位置轨表示去掉等待后的输出，故收益仍有互补树。取高于两个字母表的 Woodin 用双树决定性。如果第二方没有胜策，第一方策略的全部输出只用至多 $\rho$ 个字母，记其集为 $S$。在 $S^\omega$ 上的连续归约让第二方等到下一位已确定才写。每一位最终都会确定，因而击败第一方。故第二方有胜策，它给出连续归约。空子集不影响结论。

### 8.2 一个等价刻画

**定理 P3。** 以下三项等价。

1. 存在大小至多为 $\mu$ 的地面力迫和它的一次泛型扩张，使 (B) 失败。
2. $\operatorname{Col}(\omega,\mu)$ 迫使 (B) 失败。
3. 地面有 $D\in\mathrm{UB}_\lambda(\mu)$，使每个 $A\in\Gamma$ 都满足 $A\le_W D$。

$1\Rightarrow 3$。在第 7 节取 $\rho=\omega$。用 (P6) 将 $\nu$ 取得足够高，使两种固定字母表 $\omega,\mu$ 上的 $\nu$ 级都已稳定。按第 7.3 节取一个旧 $S$。第 7.4 节的第一方胜策直接给出每个 $A\in\Gamma$ 到同一 $D_S$ 的连续归约。用一个满射 $\mu\to S$ 将 $D_S$ 逐位拉回为 $D$，用地面截面将各归约转到 $D$。由 (P6)，$D\in\mathrm{UB}_\lambda(\mu)$。

$3\Rightarrow 2$。作坍缩并在扩张中取双射 $e:\omega\to\mu$。用旧互补树解释 $D_g$，令
$$
                         Y=\{x:e\circ x\in D_g\}.
$$
则 $Y\in\Gamma'$。因为坍缩后再接任意一个大小 $<\lambda$ 的偏序，对实际泛型先固定第二步的大小界，二步迭代仍有大小 $<\lambda$ 的稠密子序。旧树因而继续互补，沿 $e$ 拉回即可。

原连续归约按第 7.3 节的保持论证仍成立。再逐位用 $e^{-1}$，得每个旧 $A$ 都有 $A_g\le_W Y$。若 $Y\le_W B_g$ 对某个旧 $B\in\Gamma$ 成立，取第 7.2 节对 $B$ 所作的 $J(B)$。其树逐个大小可取，故 $J(B)\in\Gamma$，规范解释是 $J(B_g)$。于是 $J(B_g)\le_W B_g$，与同一对角构造在扩张中的结论矛盾。因此每个这样的坍缩扩张都使 (B) 失败。

$2\Rightarrow 1$ 由坍缩偏序的大小立即得到。$\square$

### 8.3 最小反例大小

加回主证明的可测上界，令 $\chi=\operatorname{cf}^V(\theta)=\operatorname{cof}_W(\Gamma)$，令 $\mu_*$ 为第 8.2 节第 1 项成立的最小无限基数。这个最小值存在且
$$
             \omega<\mu_*\le\chi<\lambda .
$$
可数偏序满足 (CC)。另一方面，选 $\chi$ 个 Wadge 共尾的旧集合，首位按 $\chi$ 标记，其余字母经固定满射 $\chi\to\omega$ 读取各自分量，得到 $\mathrm{UB}_\lambda(\chi)$ 的一个共同上界。由 P3 得到右侧不等式。$\chi<\lambda$ 也可直接从 $|\Gamma|\le 2^{2^{\aleph_0}}<\lambda$ 看出。

存在以下二择一
$$
         \mu_*=\chi\quad\text{或}\quad
         \operatorname{cf}(\mu_*)=\omega\text{ 且 }
                   \operatorname{cof}([\mu_*]^{\le\omega},\subseteq)\ge\chi .
         \tag{P8}
$$
证明时设 $\mu_*<\chi$，取 P3 的 $D$。若 $\operatorname{cf}(\mu_*)>\omega$，对每个非零初段 $\alpha<\mu_*$，将 $D$ 限制到 $\alpha^\omega$。该限制必能连续归约到某个地面 $A_\alpha\in\Gamma$。否则，对每个 $A\in\Gamma$ 与其补集比较，按第 7.4 节的博弈便有 $A$ 归约到这个限制。将字母重编号至 $\max(\aleph_0,|\alpha|)$，与 $\mu_*$ 的最小性冲突。

因 $\mu_*<\operatorname{cf}(\theta)$，这些 $A_\alpha$ 有共同的 Wadge 上界 $F\in\Gamma$。可取 $\theta_F$ 严格超过各 $\theta_{A_\alpha}$，再用 U1。每个可数字母子集包含于某个真初段，由 (P7) 得 $D\le_W F$。这使 $F$ 支配全部 $\Gamma$，与 $J(F)\not\le_W F$ 矛盾。因此 $\operatorname{cf}(\mu_*)=\omega$。另一条界由 (P5) 取 $\rho=\omega$ 得到。

特别地，若 $\chi$ 为某个有限下标的不可数 $\aleph_n$，则 $\mu_*=\chi$。当 $\chi=\omega_1$ 时，P3 提供的最小大小反例是坍缩 $\omega_1$ 的力迫。它不保持 $\omega_1$，故这个大小计算仍未回答 SSP 问题。
