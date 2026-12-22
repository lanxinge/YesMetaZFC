# 从序数子集的局部反射到带谓词的 Woodin 见证

[Steel Definitions 6.7–9 和 Theorem 6.10](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=55) 对两条分支共有的 $A\subseteq D$ 给反射。仓库的 [Woodin_d](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 则对每个 $B\subseteq V_D$ 要求带谓词的集合嵌入，并要求目标含指定秩段。这一篇在两者之间只用共同层中的有限元表。下一篇[直接复合这些表](MS_BRANCH_COMPOSE.md)。

## 1　把一次反射写成集合条件

$P=M(\mathcal T)$ 为高度 $D$ 的被动共同层。沿用通常的可接受性，$D$ 是 $P$ 中基数的极限。因而每个给定的小序数都低于 $P$ 的某个后继基数层，该层可作集合递归。取固定的 Gödel 序数配对 $\langle u,v\rangle$，按最大坐标分组、组内依次比两坐标，再取前驱序型。它在传递结构间绝对，值不小于两个坐标，在任一无限基数上封闭。每个有界段的配对图都能在上述更高后继层计算。

给 $A\subseteq D$，称 $d$ 通过 $A$ 的反射检验，若 $d$ 是 $P$ 中不可数基数，$A\cap d\in P$，且对任意 $\xi<D$，可取 $P$ 中的基数 $\max(d,\xi)<l<D$ 和一张属于 $P$ 的表 $G$，满足以下条件。写 $G_m(X)\subseteq l^m$，其中 $m<\omega$，$X\in P$，$X\subseteq d^m$。允许坐标重复，省略下标时由元数确定。

1. 每个 $G_m$ 保持空、全、交、补，和任意有限坐标代入交换。等号、序关系、常量 $c<d$ 的单点关系均按原意解释，特别是 $G_1(\{c\})=\{c\}$。序数配对的图送到 $l$ 上的同一配对图。
2. 对 $R\subseteq d^{m+1}$ 和 $i<m$，有
   $$
   G_m(\{u:\exists v<u_i\ R(u,v)\})
     =\{a:\exists b<a_i\ (a,b)\in G_{m+1}(R)\}.
   \tag{1.1}
   $$
   这里只用被一个已有坐标界住的投影。
3. 对 $P$ 中一列 $(a_j,X_j)_{j<\omega}$，若 $a_j\in G(X_j)$，则有一个在 $P$ 中的指派 $h:\bigcup_j\operatorname{ran}(a_j)\to d$，使 $h\circ a_j\in X_j$ 对所有 $j$ 成立。
4. $G_1(A\cap d)=A\cap l$。

这四项只量化 $P$ 中的对象，外加对所给 $A$ 的成员测试。无界高度的多张表无须组成 $P$ 中的一列。可将升序支撑改为元组形式，对每个元组先取不重复的升序列，再按记录的有限位置代入。第 1 项使两种读法相同。

## 2　先证明没有新的低子集

设 $M$ 是含 $P$ 的传递模型，满足纯集合语言的 $\mathrm{ZFC}^-$ 与良序选择，或是被动真类续接 $L[P]$。假设每个 $A\subseteq D$、$A\in M$ 都在 $P$ 中通过 §1 的检验。接下来的结论在 $M$ 中作。

给任意 $\alpha<D$，每个 $A\subseteq\alpha$、$A\in M$ 都属于 $P$。用第 4 项取 $l>\alpha$ 即得。利用有界的序数配对，任一较小序数上的关系也没有增加。故 $P$ 的每个基数在 $M$ 中仍为基数，否则坍缩图已在 $P$ 中。于是 $D$ 是 $M$ 的极限基数。给定无限 $\lambda<D$，$P$ 中已有其全部子集及大小不超过 $(\lambda^+)^P$ 的编号，用可接受性的低层幂集计算，参见 [Steel §2，p. 10](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=10)。这仍是 $M$ 中的完整幂集，所以 $D$ 是强极限。

还有一个用途。§1 第 3 项在 $M$ 中仍对所有可数列成立。对固定 $d,l$，坐标、有限元数和一个序列中全部 $X_j$ 的比特，都可用一个有界于 $D$ 的序数子集编码。用高于 $l$ 的一个后继基数层作有限元组编号，再在同一低层逐项解码即可。因而该列已属于 $P$。这个论证在证明 $D$ 正则**以前**就能用，它没有断言任意可数序数列在 $D$ 中有界。

## 3　把正则性也编码进一次检验

反设 $g:\lambda\to D$ 共尾，$\lambda<D$。给 $\lambda$ 和 $g$ 加不同标签，取
$$
 A=\{\langle 0,\lambda\rangle\}\ \cup\
 \{\langle 1,\langle t,g(t)\rangle\rangle:t<\lambda\}.
$$
取通过 $A$ 检验的同一个 $d$。若 $\lambda\ge d$，$A\cap d$ 里没有标签 $0$ 的条目。取 $l>\langle0,\lambda\rangle$。由第 1 项的配对、代入和常量规则，像中也没有标签 $0$ 的条目，违反第 4 项。这里可直接看二元关系 $(t,y)\mapsto\langle0,t\rangle=y\land y\in A$，不必作无界投影。

因此 $\lambda<d$。取 $t<\lambda$ 使 $g(t)\ge d$。在 $A\cap d$ 中没有以 $1,t$ 开头的码。再取 $l$ 超过 $\langle1,\langle t,g(t)\rangle\rangle$，用同一计算和 $t$ 的固定性又得矛盾。故 $D$ 正则。

现在 $M$ 中的 $X=V_D$ 是集合且 $X=P$（指被动载体）。为避免在没有幂集公理的模型中先取 $V_D$，可先对遗传大小作计算。$P$ 每个成员的传递闭包由某个较小层编号，大小小于 $D$。反过来，$M$ 中任意遗传大小小于 $D$ 的对象可用较小序数上的带根关系码表示。码属于 $P$，在容纳它的后继基数层中坍塌即可。由不可达性，秩小于 $D$ 与遗传大小小于 $D$ 等价。具体地，递归到每个 $\alpha<D$ 时，前一秩段大小小于 $D$，通过编号和 §2 的低幂集构造下一段，极限用正则性。这就给出 $V_D^M=P$。规范的有限序数名字还给出 $|P|^M=D$。

## 4　表给出的单坐标确为原序数

在 $M$ 中取任意 $B\subseteq X$，暂固定一张 §1 的表。用 $a\in l^m$ 和 $f:d^m\to X$、$f\in X$ 作名字。按
$$
  (a,S)\text{ 为真}\iff a\in G_m(S)
$$
读点态表。不同支撑先连接再投影。公式只在集合结构 $(X,\in,B)$ 中求值，每张关系表属于 $X$。存在步在 $X$ 上取最早见证，$D$ 正则且定义域大小小于 $D$，见证函数仍在 $X$。故有完整的带谓词 Łoś 定理。若有可数下降列，取相邻隶属的正表，用 §2 和第 3 项的同一个指派得到 $X$ 中的真实下降列，矛盾。传递坍塌给
$$
 j:(X,\in,B)\longrightarrow(Y,\in,B').
$$

对 $\delta<l$ 记 $z_\delta$ 为单坐标 $\delta$ 上的恒等投影。第 1 项给出它们严格递增且小于 $j(d)$。若 $[a,f]<z_\delta$，将 $\delta$ 并入支撑，记对应位置为 $i$。取关系 $R(u,v)$ 表示 $v=f(u)<u_i$（先按原支撑投影）。由 (1.1) 有 $\beta<\delta$ 在目标表上满足该等式，故 $[a,f]=z_\beta$。因此 $z_\delta=\delta$。常量规则给 $j(c)=c$ 对 $c<d$，而 $j(d)\ge l>d$。并且对每个 $S\subseteq d$、$S\in X$，
$$
                  j(S)\cap l=G_1(S).
 \tag{4.1}
$$

给定 $\alpha<D$，$j(\alpha)$ 的名字可截为 $\alpha$ 值函数。非零 $\alpha$ 时这类名字至多有 $\max(\omega,|l|,|\alpha|^{|d|})<D$ 个，故 $j(\alpha)<D$。任一代表的值秩有界于 $D$，从而它在商中的秩小于某个 $j(\alpha)$。故 $Y\subseteq X$，又由 $j(\alpha)\ge\alpha$ 有 $D\subseteq Y$。不必先假定所有支撑的超幂有共同目标。

## 5　用保序的成员编号恢复整个谓词

在 $M$ 中取双射 $e:D\to X$，要求
$$
                    e(u)\in e(v)\ \Longrightarrow\ u<v .
$$
按秩排列，同秩内任取良序。每一项的前驱总数小于 $D$，故序型恰为 $D$。以一个 $A\subseteq D$ 同时编码带标签的两种事实
$$
 e(u)\in e(v),\qquad e(u)\in B.
$$
用 §3 的同一配对。先为这个 $A$ 取 $d$，以后不换临界点。给定 $\xi<D$，取 $\gamma<D$ 严格界住 $e^{-1}[V_\xi]$，这是因为 $|V_\xi|<D$。取 $l$ 同时超过 $\xi,\gamma$ 和 $\gamma$ 上全部所需的配对码。作 §4 的 $j$。置 $h=e\restriction d$。$h$ 的图秩有界于 $D$，取值域传递，故 $h\in X$。

在源中，$A\cap d$ 对 $h$ 的成员和谓词判定正确，因为 $d$ 对配对封闭。把这条一阶断言沿 $j$ 送出。由 (4.1) 和第 4 项，$j(A\cap d)$ 在 $l$ 以前与 $A$ 相同。Gödel 配对由初始良序的序型定义，在两边计算一致。于是 $j(h)$ 和 $e$ 在 $\gamma$ 以前的成员图及谓词位完全相同。

对 $v<\gamma$ 归纳。$j(h)(v)$ 的任一成员都由某个 $u<v$ 编号，因为传递值域和成员先于集合的条件已送出，不会出现由更晚位置给出的额外成员。由成员图相同及归纳假设得 $j(h)(v)=e(v)$。所以 $V_\xi\subseteq Y$ 且 $B'\cap V_\xi=B\cap V_\xi$。结合 $j(d)\ge l>\xi$，逐项得到 [Wd_witness_d](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)。这证明 $M\models\operatorname{Woodin}(D)$。

**取逆否的两处。** 若 $M=L[P]$，无 Woodin 内模型就给出一个 $A\subseteq D$ 在 §1 的检验失败。若 $M$ 是第一条活动行的被动索引段，用[分支篇 §1](MS_BRANCH_ABSOLUTENESS.md)的无 Woodin 结论也得到这样一个 $A$。两处的失败都只在给定 $P,A$ 上量化，不要求取壳后再比较两个宇宙的完整类。
