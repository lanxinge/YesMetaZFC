# 从两次可数平稳塔到局部泛 Baire 半尺度

[第二个证明](LAR_AD_PLUS_BASIS.md) · [局部稳定化](LAR_AD_PLUS_EXPLORATION.md) · [仓库的平稳塔模块](../YesMetaZFC/SetTheory/Stationary/README.md)

设 $\lambda=\sup_n\delta_n$，其中 $\langle\delta_n:n<\omega\rangle$ 是严格递增的 Woodin 基数列。令 $B=\omega^\omega$、$\Gamma=\mathrm{UB}_\lambda$。本篇在 ZFC 中工作。上方可测基数未在这里使用。

**定理 S0。** 对每个 $X\in\Gamma$，有一列 $X$ 上的预良序 $\preceq_n$，其按自然数标记的比较关系属于 $\Gamma$，并满足
$$
 \begin{gathered}
    x_i\in X,\quad x_i\longrightarrow x,\quad
    \forall n\ \exists m\ \forall i,j\ge m\quad x_i\equiv_n x_j\\
    \Longrightarrow\quad x\in X .
 \end{gathered}
 \tag{S0}
$$
其中 $\equiv_n$ 是 $\preceq_n$ 的等价关系。实数对与自然数标签用固定交织读取。对 $B\setminus X$ 同样适用。

这是[第二个证明 B6](LAR_AD_PLUS_BASIS.md#6-只为单个-x-构造上方模型)实际使用的半尺度结论。文献中的完整尺度定理见 [Schlutzenberg–Steel 定理 1.1、1.2](https://arxiv.org/pdf/2406.02727#page=1)。以下按 [Steel 关于弱齐性、树生成和尺度的论证](https://math.berkeley.edu/~steel/papers/dm.pdf#page=11) 组织，保留一份**可数的超滤清单**。直接为清单形成 Martin–Solovay 树并比较它的序数标号，不需要先把弱齐性系统变成齐性系统。

**Lean 中使用的形式。** [`Tc_low_d.coded_scales_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/StableComparisons.lean) 对 B 篇选出的反例和补集使用共同的支撑界，位于原大基数假设中的可测基数以下。它编码的是严格比较 $x\prec_n y$，同阶由两个方向都不严格给出。两张表的实数码各自通过整列坍缩检验。这个局部结论足以完成 B6。上文对任意 $X\in\Gamma$ 的 S0 仍按纸面版本表述。

## 1. 所用的平稳塔结论

对 Woodin 基数 $\sigma$，使用高度 $\sigma$ 的可数平稳塔 $\mathbb Q_{<\sigma}$。支撑 $Z\in V_\sigma$，条件是 $[Z]^{\le\omega}$ 的平稳子集，换支撑时按交迹投影。可令支撑包含 $\omega$。塔的大小为 $\sigma$，因为 $\sigma$ 强不可达。设 $G$ 是该塔的泛型，写
$$
                   j:V\to N\subseteq V[G]
$$
为原始泛型超幂的传递坍塌。只用下列标准单塔结论。

1. $N$ 传递，$j$ 初等。每个值有地面代表，可写成 $[f]_G$，其中 $f$ 的定义域为某个支撑上的可数子集族。可以在一个条件外补默认值。每个这样的定义域在地面大小都小于 $\sigma$。
2. 对 $Z\in V_\sigma$，$j''Z\in N$，且 $N$ 认为该种子可数。以 $Z$ 为支撑的条件 $a\in G$ 满足 $j''Z\in j(a)$。在 $V[G]$ 内可把 $j$ 在任意指定地面集合上的限制作为集合使用。
3. $\sigma=\omega_1^{V[G]}$，且 $N$ 有 $V[G]$ 的全部实数，$j$ 固定原实数。

这是本文引用的平稳塔定理范围。仓库入口分别是 [Łoś 与初等性](../YesMetaZFC/SetTheory/Stationary/FullTowerLos.lean#L120)、[单塔良基性](../YesMetaZFC/SetTheory/Stationary/SingleTowerWellFounded.lean#L127)和[传递坍塌](../YesMetaZFC/SetTheory/Stationary/SingleTowerConstants.lean#L63)、[种子与坍塌判据](../YesMetaZFC/SetTheory/Stationary/SingleTowerSeedCollapse.lean#L23)、[地面常值表](../YesMetaZFC/SetTheory/Stationary/SingleTowerConstants.lean#L118)、[实数对应](../YesMetaZFC/SetTheory/Stationary/SingleTowerReals.lean#L25)及[高度计算](../YesMetaZFC/SetTheory/Stationary/SingleTowerHeight.lean#L37)。用传递闭包作较大支撑再取交，就从传递支撑得到一般小支撑。此处指向既有数学构造，下面关于超滤、比较树和半尺度的组合尚未形式化。

两个方便的推论如下。

* 若 $a\in N$ 在 $N$ 内可数，则扩张中的每个 $a$ 值可数列都在 $N$ 内。固定 $N$ 中的一份枚举，以最小下标将该列编码成实数即可。空集单独处理。
* 若 $\Delta>\sigma$ 强不可达，则 $j(\Delta)=\Delta$。对 $\xi<\Delta$，$j(\xi)$ 的每个前驱都有在某支撑上取值于 $\xi$ 的代表。各支撑大小小于 $\sigma$，支撑总数至多 $\sigma$，所以所有这些代表合计少于 $\Delta$ 个。小力迫保持 $\Delta$，故 $j(\xi)<\Delta$。取值于 $\Delta$ 的单个代表总有一个 $\Delta$ 以下的界，故 $j(\Delta)=\sup_{\xi<\Delta}j(\xi)=\Delta$。

由[稳定化 (E1)](LAR_AD_PLUS_EXPLORATION.md#1-可以只检查一个有界阶段)取 $m$，使 $\mathrm{UB}_{\delta_m^+}=\Gamma$。取列中更高两项 $\delta,\Delta$，满足
$$
                        \delta_m<\delta<\Delta<\lambda .
$$
E1 用的是双树决定性和 Baire 性质，没有使用尺度。以下在 $\Delta$ 处取得超滤，在 $\delta$ 处证明比较关系可由互补树表示。两次分别在地面使用相应塔的力迫定理。

## 2. 高塔给出弱齐性清单

从 $X\in\Gamma$ 取 $T,U$，使 $p[T]=B\setminus X$、$p[U]=X$，并且二者在 $\mathbb Q_{<\Delta}$ 后仍互补。这里 $|\mathbb Q_{<\Delta}|=\Delta<\lambda$。

### 2.1 树的字母可缩到 $\Delta$

每个塔扩张实数都属于 $j(B)$。它因而有一个取值于 $B$ 的地面代表，必要时在一个条件外补零实数。所有这样的代表都在 $V_\Delta$，故只需 $\Delta$ 多个实数名即可穷尽所有塔扩张实数。只用有界值计算商时，代表等于哪一个实数也可由逐位接受判定给出。

对每份名，用最大值原理选被迫给出一侧及该侧分支的名字。对各坐标在地面收集可能的见证字母，每份名每一位至多 $\Delta$ 个。两棵树只留这些字母和所需的有限初段，再重编号。缩小后的投影仍在塔扩张覆盖且互斥。它们在地面仍覆盖，因为地面实数的截面树若在地面无枝，序数秩会排除新枝。以下 $T,U$ 就指这些树，辅助字母为 $\Delta$。不再要求缩小后的树对任意其他力迫都互补。

### 2.2 高完备度与分支

把 $T$ 与标记 $\delta$ 一起编码为 $V_\Delta$ 上的一个谓词。取 [Woodin 谓词刻画](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L63) 的同一个临界点 $k$。标记唯一，取一致高度超过标记时，它被固定，故 $k>\delta$。若有 $k\le\delta$，则 $i(k)>\delta$ 与 $i(\delta)=\delta$ 冲突。$k$ 可测，例如以 $k$ 为种子从一次移动它的嵌入导出正规测度，故它强不可达。

对 $k<\xi<\Delta$，取一致高度超过 $\xi+\omega$ 的见证 $i:(V_\Delta,\in,T,\delta)\to(M,\in,T',\delta)$，用标签还原谓词。给每个 $(s,u)\in T\cap V_\xi$ 指定 $k^{|s|}$ 上的超滤
$$
             D\in\Sigma_\xi(s,u)\quad\longleftrightarrow\quad u\in i(D).
             \tag{S01}
$$
$u$ 是 $i(k)$ 以下的串。由初等性及谓词一致，$u\in i(T_s\cap k^{|s|})$，其中 $T_s=\{u:(s,u)\in T\}$。所以该超滤集中在 $T_s\cap k^{|s|}$ 上。每个超滤 $k$-完备，有限串延长给出超滤之间的初段投影。

称维数为 $n$ 的相容超滤列 $v_n$ **整列可数完备**，若对任意 $D_n\in v_n$，有 $a\in k^\omega$ 满足 $a\upharpoonright n\in D_n$ 对全部 $n$ 成立。沿 $T\cap V_\xi$ 的每条地面分支 $(x,f)$，(S01) 给出整列可数完备的超滤。否则取见证 $D_n$，要求所有已到初段都落入指定 $D_n$ 所得的树无枝。该树及其良基秩都在 $V_\Delta$，而 $f$ 给出像树的一条枝，冲突。这一论证不需要把 $f$ 本身放在 $M$ 中。

### 2.3 从整族超滤变为可数清单

在地面令 $\mathcal M$ 为所有 $k^n$ 上的 $k$-完备超滤的带维数并。$\mathcal M\in V_\Delta$。在高度 $\Delta$ 的塔扩张中取第 1 节的嵌入 $j$。于是 $j''\mathcal M$ 属于 $N$ 且在其中可数。

在 $N$ 内给定 $x\in p[j(T)]$。它在 $V[G]$ 中必须属于 $p[T]$。否则由覆盖性它在 $p[U]$ 内。对 $U$ 的分支逐个有限节点作 $j$，得到 $j(U)$ 的分支，第一坐标仍为 $x$。这与 $N$ 中 $j(T),j(U)$ 的纤维积具有良基秩矛盾。

在 $V[G]$ 取 $(x,f)\in[T]$。因 $\Delta=\omega_1^{V[G]}$，可取 $k<\xi<\Delta$，使所有节点属于 $T\cap V_\xi$。记 $f'(n)=j(f(n))$。$f'$ 取值于 $j''\xi$，由第 1 节的可数列推论，$f'\in N$。因此 $(x,f')$ 是 $N$ 中 $j(T\cap V_\xi)$ 的分支。由第 2.2 节最后的地面全称断言及初等性，使用 $j(\Sigma_\xi)$ 沿此分支得到一座在 $N$ 内整列可数完备的塔。每个超滤恰为
$$
                   j\bigl(\Sigma_\xi(x\upharpoonright n,f\upharpoonright n)\bigr),
$$
因为所用有限节点均为地面节点。这些超滤都在清单 $j''\mathcal M$ 中。

反向，若有整列可数完备的相容序列，各项集中在对应树截面上，取这些截面本身作测度一集即可得到分支。因此在 $N$ 中，“存在这样一份可数清单”对 $j(T),j(k)$ 为真。由初等性回到地面，对 $T,k$ 得到一份可数清单 $\mathcal L$。

用地面选择将清单补足全部初段投影，必要时加上各维的主超滤，并将不同的带维数条目编号为 $v_i$，$i<\omega$。这些补充不改变刚刚证明的双向判据。记 $n_i$ 为维数，$I_i=k^{n_i}$。写 $i\triangleleft j$，若 $n_i<n_j$ 且 $v_i$ 为 $v_j$ 沿初段映射 $p_{ji}:I_j\to I_i$ 的像。对 $x\in B$，称 $i$ 有效，若
$$
                     T_{x\upharpoonright n_i}\cap I_i\in v_i .
$$
于是
$$
 \begin{aligned}
 x\in p[T]\ \longleftrightarrow\
 &\text{有一条由有效条目组成的无穷 }\triangleleft\text{ 链，}\\
 &\text{链上的超滤整列可数完备。}
 \end{aligned}
 \tag{S02}
$$
链可以跳过一些维数。整列可数完备的定义只在所列维数上要求命中。由于维数严格递增，这样得到的分支仍经过树的所有层。它是 [Woodin 弱齐性定理的清单形式](https://math.berkeley.edu/~steel/papers/dm.pdf#page=12)。

## 3. 为清单作一棵 Martin–Solovay 树

对每个 $i$，按 $v_i$ 作序数值函数的良序商
$$
                L_i={}^{I_i}\Delta/v_i .
$$
可数完备性排除严格下降列。其序型恰为 $\Delta$。常值函数给出下界。每个函数的值有统一界 $<\Delta$，每个固定界以下的函数又少于 $\Delta$ 个，故各初段序型均小于 $\Delta$。以下把 $L_i$ 与 $\Delta$ 作唯一的良序识别。若 $i\triangleleft j$，记
$$
              \ell_{ij}:L_i\to L_j,\qquad [f]\longmapsto [f\circ p_{ji}].
$$

在 $\omega\times\Delta$ 上作树 $W$，分支 $(x,a)$ 要求
$$
   i\triangleleft j,\quad i,j\text{ 均对 }x\text{ 有效}
      \quad\Longrightarrow\quad a(j)<\ell_{ij}(a(i)).
      \tag{S03}
$$
当 $i,j$ 两个标号及所需长度 $n_i,n_j$ 的实数初段都已读到时就执行检查。这是闭条件。注意 $i,j$ 的自然数编号不必反映维数大小。

**断言。** $p[W]=X$。

若有 (S02) 中的链和 (S03) 的标号，为各标号取代表函数。链中每一相邻对的严格下降不等式在后一超滤的大集上成立。整列可数完备给出同时命中这些大集的一条序列，产生无穷严格下降的序数列，矛盾。

反之，若没有这种链，对每条有效无穷链选一列测度一集合，见证无法同时命中。链的数量至多为 $2^{\aleph_0}<k$。对每个有效 $i$ 把所有经过 $i$ 的链在该项给出的集合取交，得到 $E_i\in v_i$。没有这样的链时取全空间。对 $u\in E_i$ 考虑带标号的点 $(i,u)$。令 $(j,w)$ 低于 $(i,u)$，当且仅当 $i\triangleleft j$ 且 $p_{ji}(w)=u$。此关系良基，否则沿下降列合并有限串将命中该链被选出的所有集合。

点集大小至多 $k$，故取值于 $k^+$ 的秩函数，将第 $i$ 项在 $E_i$ 外补零为 $r_i:I_i\to\Delta$。若 $i\triangleleft j$ 均有效，$w\in E_j$ 且 $p_{ji}(w)\in E_i$ 在 $v_j$ 意义下几乎处处成立，因此 $[r_j]<\ell_{ij}([r_i])$。无效项给零，得到整套标号。由 (S02)，这证明断言。此处是[弱系统的 Martin–Solovay 秩构造](https://math.berkeley.edu/~steel/papers/dm.pdf#page=8)。

## 4. 低塔固定这棵特制的树

改用高度 $\delta$ 的塔，泛型记为 $g$，嵌入记为 $j:V\to N\subseteq V[g]$。此时
$$
                   |\mathbb Q_{<\delta}|=\delta<k<\Delta,\qquad j(\Delta)=\Delta .
$$
将要证明的是 $j(W)=W$，不需要 $j(T)=T$。这个区别使得按最左分支取秩成为可能。这里给出[超滤与塔交换](https://math.berkeley.edu/~steel/papers/dm.pdf#page=21)所需的序数值版本。

固定一个清单条目 $v$ 及其底集 $I$。在 $V[g]$ 中，记 $v^*$ 为由旧 $v$ 的成员生成的超滤。具体地，给定新子集名和一个条件，逐个 $u\in I$ 加强以决定成员性。由于条件数小于 $k$，有同一个加强在某个 $v$-大集上决定同一侧。这样的加强稠密，故新子集或其补集包含一个旧大集。对新函数 $a:I\to\Delta$，同样按决定值所用的条件分组，可在某个旧大集上换成旧函数。此时各点的值允许不同。

此外 $v^*$ 仍 $k$-完备。对长度 $\alpha<k$ 的新大集列，在泛型中的一个条件以下给每项取一个旧大子集的名字，固定列长。每个位置所有可能的旧大子集至多 $\delta$ 个，合计少于 $k$，其地面交仍是大集。因而扩张中小于 $k$ 个部分的分割也有一块大。

### 4.1 从像超滤读回地面超滤

若 $D\in N$、$D\subseteq j(I)$，则
$$
               D\in j(v)\quad\Longleftrightarrow\quad
               \{u\in I:j(u)\in D\}\in v^* .
               \tag{S04}
$$
取地面代表 $D=[d]_g$，其每个值都是 $I$ 的子集。在地面按点 $u$ 对全部 $d(z)$ 的成员模式分割 $I$。因代表定义域大小 $<\delta$，分块数 $<k$。故存在 $E\in v$，对每个 $u\in E$ 和每个代表坐标 $z$，有
$$
                         u\in d(z)\quad\Longleftrightarrow\quad d(z)\in v.
$$
对坐标取塔的 Łoś 判断，(S04) 立即成立。

### 4.2 良序商的同构和满性

在 $N$ 中的像良序商与地面商之间定义
$$
 \Phi_v:\left({}^{j(I)}\Delta/j(v)\right)^N\longrightarrow
                         ({}^I\Delta/v)^V,\qquad
 [h]\longmapsto [u\mapsto h(j(u))].
$$
右边先按 $v^*$ 取商，再换成旧代表。两种旧代表在 $v^*$ 下相等当且仅当在 $v$ 下相等。由 (S04) 作用于等号集和严格比较集，$\Phi_v$ 定义良好且严格保序。

**满性。** 取地面 $f:I\to\Delta$。对每个 $u\in I$，序数 $f(u)<\Delta=j(\Delta)$ 在 $N$ 中有取值于 $\Delta$ 的地面代表。在 $V[g]$ 中选出代表的支撑 $Z_u$ 和 $p_u\in g$，使 $p_u$ 迫使该代表的坍塌值为 $\check{f(u)}$。此处是关于有界商及其传递坍塌的一阶力迫断言。支撑和条件的可能对数至多为地面的 $\delta$。由 $v^*$ 的完备性，同一对 $(Z,p)$ 适用于一个 $v^*$-大集。

现在回到地面，取集合
$$
 E=\{u\in I:\text{在支撑 } Z\text{ 上存在一个由 }p
                 \text{ 迫使坍塌值为 }f(u)\text{ 的代表}\}.
$$
$E\in v$，因为它是旧集合并包含上面的大集。在地面逐个 $u\in E$ 选取这样的代表 $d_u$，都在共同的坐标域上定义，域外需要时补零。对 $u\notin E$ 也用常零函数。由地面函数
$$
                  z\longmapsto (u\longmapsto d_u(z))
$$
取得塔值 $h$。它属于 $N$ 且从 $j(I)$ 映入 $\Delta$。因 $p\in g$，每个 $u\in E$ 都有 $h(j(u))=f(u)$。这证明满性。只固定支撑和决定条件，未假定在扩张中起初选出的整列代表属于地面。

两端良序都以同一个 $\Delta$ 为序型，同构在序数识别下必为恒等。取清单下标 $i\triangleleft h$。对初段投影 $p_{hi}$，有 $j(p_{hi})(j(u))=j(p_{hi}(u))$，所以各 $\Phi$ 与初段投影所诱导的良序映射交换。于是
$$
                    j(\ell_{ih})=\ell_{ih}\qquad (i\triangleleft h).
$$

清单的维数表、投影关系以及每个有限实数串所通过的有效性检验合起来都能编码为一个实数，故被固定。由 (S03) 的有限节点定义，得
$$
                                  j(W)=W .
                                  \tag{S05}
$$

## 5. 对最左分支比较作查询树

对 $x\in p[W]$，沿 $W_x$ 每步取仍能延长为分支的最小字母，所得最左分支记为 $b_x$。定义
$$
 R(n,x,y)\quad\longleftrightarrow\quad
  x,y\in p[W]\ \land\
  b_x\upharpoonright n\le_{\rm lex} b_y\upharpoonright n .
 \tag{S06}
$$
取固定的实数编码，把该式写成 $\varphi(z,W)$。若两传递 ZFC 模型有同一棵树和同样的查询实数，一方包含于另一方，则对该查询答案相同。因为每个有限节点有分支或有良基秩，二者都向上保存。逐位取最小值也因此一致。由 (S05)，低塔扩张与 $N$ 对全部查询的答案相同。

下面只为 $P=\operatorname{Col}(\omega,\delta_m)$ 生成一对树。论证是 [Woodin 树生成引理](https://math.berkeley.edu/~steel/papers/dm.pdf#page=18) 的固定偏序情形。

### 5.1 好的可数子结构包含一个闭无界集

取比 $\Delta$ 更高的一项 Woodin 基数 $\chi$，$W\in V_\chi$。取传递模型 $M$ 和反坍塌 $s:M\to V_\chi$，使其初等，$s(\bar W)=W$，$|M|<\delta$，并让它逐点固定 $V_\zeta$，其中 $\zeta<\delta$ 足够大，使 $V_\zeta$ 含 $P$、所有稠密子集和所有逐位反链形式的 $P$-实数名字。可取包含 $V_\zeta$ 全部元素和所需参数的初等子结构后坍塌。由传递性和 $\delta$ 的正则不可达性，$M\in V_\delta$。

称含 $P,\bar W$ 的可数 $L\prec M$ 为好，若对其传递坍塌 $\bar L$ 的每一个相应 $P_L$-泛型 $h$ 及 $\bar L[h]$ 的每个实数 $z$，有
$$
                 \bar L[h]\models\varphi(z,W_L)
                 \quad\Longleftrightarrow\quad V\models\varphi(z,W).
                 \tag{S07}
$$
$P_L,W_L$ 为 $P,\bar W$ 的坍塌像。这里的好坏先在地面判断。若坏的 $L$ 构成平稳集，可取低塔泛型 $g$ 包含这一个坏集条件。于是 $j''M$ 在 $N$ 中为坏，且它坍塌回 $M$，相应参数回到 $P,\bar W$。$N$ 中比较的外侧参数是 $j(W)$。

但 $N$ 中任一这样的 $h$ 都是 $V$ 上的 $P$-泛型，因为所有旧稠密集均在 $M$ 中。$s$ 逐点固定 $P$，故可提升到 $M[h]\to V_\chi[h]$，并固定实数。对 $z\in M[h]$ 有
$$
 \begin{aligned}
 M[h]\models\varphi(z,\bar W)
 &\ \longleftrightarrow\ V_\chi[h]\models\varphi(z,W)\\
 &\ \longleftrightarrow\ V[g]\models\varphi(z,W)\\
 &\ \longleftrightarrow\ N\models\varphi(z,j(W)).
 \end{aligned}
$$
第二步用 $V_\chi[h]\subseteq V[h]\subseteq V[g]$ 和上面的截面树绝对性，最后一步用 (S05)。这排除 $N$ 内的坏见证，矛盾。因此可固定一族可数多个有限元闭包函数，使对它们封闭的可数子结构全都好。这里用的是平稳集的闭无界集刻画。

### 5.2 生成正负树

在地面分别为 $\varphi$ 与 $\neg\varphi$ 造树。分支记录输入 $z$，以及下列资料。

* 列举 $M$ 中一份可数值域 $L$，其中含常数 $P,\bar W$，对第 5.1 节的函数和 $M$ 的 Skolem 函数封闭。
* 在值域中指定名字 $\dot z$ 和条件 $p$。按 $M$ 中的力迫关系，$p$ 迫使该名为实数并满足相应符号的 $\varphi(\dot z,\bar W)$。
* 给出值域内一列从 $p$ 以下开始的下降条件。第 $n$ 项决定 $\dot z(n)=z(n)$，且当枚举的第 $n$ 个值为稠密开集时，同时落在该稠密开集内。

封闭性用给定函数值的枚举位置作见证，逐步核对已读到的有限要求，详见[第二个证明 B3](LAR_AD_PLUS_BASIS.md#4-单个实数查询与所有小力迫)。地面分支的坍塌条件生成 $\bar L$ 上的泛型，名字判定和 (S07) 保证该符号正确。因此两树在地面投影不交，纤维积秩保持它们在任何扩张中不交。

对 $P$ 的真实地面泛型 $H$，$V[H]$ 的每个实数都由一份 $M$ 中的好名字给出。$H$ 对 $M$ 也泛型，两个模型按同一名字求得同一实数。由 $M[H]$ 的真值引理取条件及符号。在 $V[H]$ 中选带有 $H$ 谓词和指定闭包函数的 $M$ 的可数初等子结构，含该名及条件。泛型性和初等性让我们逐步在这个子结构内选出满足全部要求的下降条件。故有某侧分支。这里新子结构只用于**覆盖**，没有假定它在地面已是好子结构。

大小至多为 $\delta_m$ 的每个偏序都能由 $P$ 吸收。按[第二个证明 B3 的最后一步](LAR_AD_PLUS_BASIS.md#4-单个实数查询与所有小力迫)，其扩张中的实数在进一步的 $P$ 扩张中有某侧分支，再由截面树的良基秩把分支存在性降回。取平凡偏序得到地面覆盖。故同一对树证明 $R\in\mathrm{UB}_{\delta_m^+}=\Gamma$。

## 6. 半尺度与依赖检查

用 (S06) 的第 $n$ 个截面作为 $X$ 上的 $\preceq_n$。有限序数元组的字典序为良序，故这些关系是预良序。若 $x_i\to x$ 且对每个 $n$ 最终属于同一等价类，$b_{x_i}$ 的每个有限初段都最终固定。这些初段相容，合成 $b$。每个长度上，$(x,b)$ 的节点最终等于某个 $(x_i,b_{x_i})$ 的节点，故 $(x,b)\in[W]$，$x\in X$。这就证明了 (S0)。$\square$

本篇从主证明和第二个证明中仅复用乘积吸收的稠密子序论证，以及把可数枚举与下降条件写成树的编码方法。两者都是 ZFC 构造，不调用 B4 至 B8 或派生模型定理。局部稳定化另用第一枚 Woodin 的双树决定性。两次可数平稳塔都使用第 1 节所列的数学结论，不能把它们替换为任一普通初等嵌入。特别是 (S05) 依赖第 4.2 节良序商比较的满性。
