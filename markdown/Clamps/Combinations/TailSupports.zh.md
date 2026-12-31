# 谁能同时读出一族限制

**问题。** 一条泛型枝 $x$ 沿许多旧坐标集留下了限制。把能读出所有这些限制的单生成模型全部取交，哪些额外的信息必然回来？

这一问把[逐行遗忘](../Forcing/RandomTails.tex)和[中间模型的支撑](NonstationarySupports.tex)接了起来。下面给出纸面候选证明。第 1–4 节只用相干树的性质，不依赖上一稿的类选择判准。[后续的临界长度](TailLengths.zh.md)另列。本文没有做首创性判断或 Lean 形式化。

## 1　观察者和支撑

沿用[中间模型稿第 2–5 页](NonstationarySupports.tex)的设置。外部地模型 $V$ 中 $\kappa$ 强不可达，$U=V_\kappa$，$T\subseteq 2^{<\kappa}$ 是高 $\kappa$ 的正规树，按端延长力迫，满足 $\kappa$ 链条件。每层恰是一个有限修改等价类。$x$ 是 $T$ 泛型枝，$G$ 是其初段滤。所有支撑、理想和以下正交运算在 $V$ 中取。记 $R\subseteq^* S$ 为 $R\setminus S$ 有界。

$T$ 不加长度小于 $\kappa$ 的序数序列。事实上，决定各项的极大反链的高度一起有界。特别地 $U$ 不变，$x$ 的有界片段均旧。带高度的投影树 $T_S$ 来自 $t\mapsto(\operatorname{lh}(t),t\upharpoonright S)$。在 $V[x]$ 内记

$$
 \mathcal C(S)=\mathcal P(U)^{V[x_S]},\qquad
 \mathcal C[I]=\bigcup_{R\in I}\mathcal C(R),\qquad x_S=x\upharpoonright S .
$$

图编码保留定义域。$I$ 为含全部有界集的旧理想，允许全幂集。对旧 $R,S$，

$$
 x_R\in\mathcal C(S)\quad\Longleftrightarrow\quad R\subseteq^* S.
 \tag{1}
$$

向左补上旧的有界片段。向右若有无界遗漏，取迫使 $x_R$ 等于一个投影名字的条件，在其高度外翻转一个遗漏位即矛盾。又因 $V[x]$ 中任一 $T_S$ 枝都与 $x_S$ 只差有限位，知道任一枝就足以得到 $x_S$。否则可数多个差异会在某个高度同时出现。

对任意 $y\subseteq U$ 属于 $V[x]$，用 $\mathcal D(y)$ 表示在 $U$ 上以 $y$、有限多个地类和集合参数一阶可定义的所有类。称之为一个单生成观察者。允许 $y$ 任意混合坐标。显然 $\mathcal D(x_S)=\mathcal C(S)$，因为地模型中的投影判定表可以由 $x_S$ 的初段直接求值。

对任意旧族 $\mathcal A$ 记

$$
 \mathcal A^\perp=\{R\subseteq\kappa:\ \forall A\in\mathcal A,\ R\cap A\text{ 有界}\}.
$$

**主张。** 在上述固定扩张内部，

$$
 \boxed{\displaystyle
 \bigcap\{\mathcal D(y):y\in\mathcal P(U)^{V[x]},\
              \mathcal C[I]\subseteq\mathcal D(y)\}
   =\mathcal C[I^{\perp\perp}].}
 \tag{2}
$$

更强地，每个包含 $\mathcal C[I]$ 的单生成观察者，内部都有一个仍包含 $\mathcal C[I]$ 的坐标观察者。这个细化可以逐个做，因此能控制表示一个交所需的观察者数目。

## 2　任意多坐标观察者的交

给定非空的地模型集合族 $(S_i:i\in J)$。令 $A_i=\kappa\setminus S_i$，则

$$
 \bigcap_{i\in J}\mathcal C(S_i)=
 \mathcal C[\{A_i:i\in J\}^\perp].
 \tag{3}
$$

右到左由 (1) 成立。反向取公共类 $Z=\tau^G$。每个 $i$ 都有地模型投影码 $L\subseteq U\times T_{S_i}$ 在实际泛型上读出 $Z$。对于每个 $i$，这些可能的码都属于一个固定的旧集合。用真值引理一次取 $p\in G$，迫使对所有 $i\in\check J$ 都存在这样的旧码。

在 $V$ 中对每个 $i$ 取 $p$ 下的极大反链，每一项指定一个码并迫使等式成立。由链条件和正则性，有地函数 $h:J\to\kappa$ 逐个界住该反链所有节点的高度。记实际遇到的节点为 $p_i$。不要求 $(p_i)$ 是旧序列。令

$$
 R=\{\xi<\kappa:\ \forall i\in J\ (h(i)\le\xi\ \Longrightarrow\ \xi\in S_i)\}.
$$

于是 $R$ 是旧集且 $R\setminus S_i\subseteq h(i)$。在 $R$ 外有限翻转实际枝时，**从高到低**翻。轮到 $\xi$ 时取见证 $\xi\notin S_i$ 且 $h(i)\le\xi$。此前翻转的点都高于 $\xi$，故当前枝和翻转后的枝都延长 $p_i$，且有同一 $S_i$ 投影。两条枝都泛型，该码保证 $\tau$ 的值不变。

因此在 $V[x_R]$ 内可由下式复原 $Z$，

$$
 u\in Z\quad\Longleftrightarrow\quad
 \exists t\in T\ \bigl[t\upharpoonright R=x_R\upharpoonright\operatorname{lh}(t)
       \ \land\ t\Vdash_T\check u\in\tau\bigr].
$$

左到右用真值引理。反向用同层相干性，从实际枝只需在 $R$ 外翻有限位就能经过 $t$。右边的强迫表是旧集合。这一步避免了要求所有 $p_i$ 有共同加强。

## 3　从一个任意编码抽出一份旧坐标集

**细化引理。** 若 $\mathcal C[I]\subseteq\mathcal D(y)$，则有 $S\in V$ 满足

$$
 \mathcal C[I]\subseteq\mathcal C(S)\subseteq\mathcal D(y).
 \tag{4}
$$

先说明可以在外部子扩张中做选择。令 $\mathbb B=\operatorname{RO}(T)^V$，$\mathbb A$ 是由 $\|\check u\in\dot y\|$（$u\in U$）生成的完全子代数。令 $H$ 为 $G$ 诱导的 $\mathbb A$ 泛滤。则

$$
 \mathcal D(y)=\mathcal P(U)^{V[H]}.
 \tag{5}
$$

左到右因为 $y$ 由 $H$ 给出。反向，每个 $\mathbb A$ 元素都有一个属于 $U$ 的良基布尔表达式，由上述原子、常量、补和小于 $\kappa$ 元的并组成。确实，这些表达式的值对小并和补封闭，且任一旧族的并由其小于 $\kappa$ 个成员给出。后一事实由在该并下取细化此族的极大反链得到。故表达式的值构成完全子代数。表达式可以在 $U$ 中编码，因为 $\kappa$ 正则且各次拼合都只用小于 $\kappa$ 个旧表达式。

对 $Z\subseteq U$ 的一个 $\mathbb A$ 名字，在地模型为每个 $u$ 的成员布尔值选一个表达式，以一个地类记录此表。泛性保证旧并在 $H$ 上按析取求值。每个表达式的求值是 $U$ 内的集合递归，所需的 $y$ 的小片段都在 $U$ 中。于是有一个以 $y$ 及该地表为参数的一阶定义。这证明 (5)。

**第一步，缩短需要同时处理的清单。** 对每个 $p\in T$，在 $V$ 中令

$$
 S_p=\{\xi<\kappa:\exists a\in\mathbb A\
        (p\wedge\|\dot x(\xi)=1\|=p\wedge a)\}.
$$

这里把条件视为布尔值。为每个入选位置在地模型选一个见证 $a$。若 $p\in G$，用 $H$ 求值就得到 $x_{S_p}\in V[H]$。反之，每个旧 $R$ 若 $x_R\in V[H]$，取其 $\mathbb A$ 名字。某个 $p\in G$ 迫使该名字等于 $\dot x_R$，逐位比较即得 $R\subseteq S_p$。这样，哪怕 $I$ 的大小超过 $\kappa$，也只需处理 $|T|=\kappa$ 个候选集。

**第二步，消除对实际泛滤的依赖。** 在 $V[H]$ 中取 $P=\{p\in T:T_{S_p}\text{ 有共尾枝}\}$，为每个 $p\in P$ 选一条枝 $z_p$。有 $G\subseteq P$，无须知道 $P$ 中哪些点真的在 $G$ 里。每条 $z_p$ 在 $V[x]$ 中与 $x_{S_p}$ 只差有限位。存在一个旧函数 $g:T\to\kappa$ 逐个界住全部这些误差。具体地，在 $V[x]$ 把每项误差的截止高度列成函数，在 $P$ 外填零。取一个条件迫使该名字为函数，逐项用极大反链和 $\kappa$ 链条件给出地上界。

现在

$$
 D=\bigcup_{p\in P}(S_p\setminus g(p)),\qquad
 x_D=\bigcup_{p\in P} z_p\upharpoonright(S_p\setminus g(p))
$$

都属于 $V[H]$，且每个 $R\in I$ 都满足 $R\subseteq^*D$。此时 $D$ 仍可能是新集。

**第三步，把定义域也换成旧集。** 取 $q\in G$ 迫使每个 $R\in\check I$ 都模有界地包含于 $\dot D$，在 $V$ 中令

$$
 S=\{\xi<\kappa:q\Vdash\check\xi\in\dot D\}.
$$

对每个固定的 $R\in I$，在 $q$ 下取决定 $R\setminus\dot D$ 的一个界的极大反链。其所有答案共同有界，故 $R\subseteq^*S$。实际有 $S\subseteq D$，从而 $x_S\in V[H]$。由 (1)、(5) 得 (4)。

## 4　表示定理及一个反差

由 (4)，求 (2) 的交只需考虑全部包含 $\mathcal C[I]$ 的坐标观察者。由 (1) 它们恰为 $\mathcal C(\kappa\setminus A)$，其中 $A\in I^\perp$。代入 (3) 即得 (2)。又由 (1) 有 $\mathcal C[I]\subseteq\mathcal C[J]$ 当且仅当 $I\subseteq J$，所以

$$
 \mathcal C[I]\text{ 可以表示为单生成观察者的交}
  \quad\Longleftrightarrow\quad I=I^{\perp\perp}.
$$

**逐行遗忘。** 把 $\kappa$ 分成 $\kappa$ 个无界旧行 $B_\xi$。每次再删一行。交集对应逐行有界的理想 $\{B_\xi:\xi<\kappa\}^\perp$。每行都消失了，交中仍有每行取一点的完整泛型限制。这类中间层可以由单生成模型取交得到。

**非平稳支撑。** 每个无界旧集都含无界非平稳旧子集。递归取严格递增连续的共尾序列，使其后继项都在给定集合里，再取全部后继项即可，它们避开极限指标处的闭无界集。因此 $\mathrm{NS}_\kappa^\perp$ 仅含有界集。由 (2)，任一单生成观察者，只要能读出每份旧非平稳支撑上的限制，便能读出整条 $x$。这不要求观察者一开始持有一张统一检索表。

这两种中间层按上一稿判准都能有完整类选择并且不能单生成。用所有单生成上界再取交，前者保持不变，后者跳到整个上端。这个区别只用本稿的支撑论证就能看到。

## 5　下一步要改变什么

方程 (2) 针对输入为 $\mathcal C[I]$ 的情形。混合信息本身还没有被分类。把坐标两两配对，记录每对的异或 $y$。单独翻一个远位可知 $y$ 是新的。对任何无界旧 $R$，在足够远处选一对与 $R$ 相交的坐标，同时翻转两个位置，$y$ 不变而 $x_R$ 改变。故 $\mathcal D(y)$ 和地模型能读出的旧坐标限制完全一样，前者却有一个新类。

[固定分块稿](BlockReadings.zh.md)把闭包定理推广到每块任意函数，包含上述异或例子。[换边实验](SwitchingRows.zh.md)则给出了整个固定分块方法仍然看不见的读数。
