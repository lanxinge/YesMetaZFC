# 探索 04　所有单谓词模型的并与共同序数

[主证明](LAR_AD_PLUS.md) · [真值表与封闭性](LAR_AD_PLUS_SHARP.md) · [小力迫下的逐模型映射](LAR_AD_PLUS_GENERIC.md)

本篇使用前两篇探索稿的结论。下面同时比较所有单谓词模型，但只对每个指定模型主张初等性。最后说明这一量词限制为何重要。

## 1. 单谓词模型排成一条链

固定 $\Gamma=\mathrm{UB}_\lambda$，沿用原可测上界。对于 $A\in\Gamma$ 写
$$
 C_A=L(A,B),\quad \theta_A=\Theta^{C_A},\quad
 \theta=\sup_{A\in\Gamma}\theta_A,\quad
 \mathcal U=\bigcup_{A\in\Gamma} C_A .
$$
真类并按 $\exists A\in\Gamma$ 相对定义。$\theta$ 的定义采用各个单谓词模型的实数满射界，未预设包络模型满足 AD。

**引理 U1。** 对 $A,F\in\Gamma$，
$$
 C_A\subseteq C_F\quad\Longleftrightarrow\quad \theta_A\le\theta_F .
$$

在 $C_{A\oplus F}$ 中由 AD 作 Wadge 比较，$A$ 是 $F$ 的连续原像，或 $F$ 是 $A$ 的补集的连续原像，适当互换两方也得到等价的比较形式。连续映射的实数码在各模型中都有，故两模型可比较。包含给出满射界的弱不等式。

若 $C_A\subsetneq C_F$，则 $F\notin C_A$。对任意 $Z\in\mathcal P(B)\cap C_A$，在 $C_F$ 中比较 $Z$ 和 $F$。$F$ 不能连续归约到 $Z$ 的补集，否则 $F\in C_A$。所以 $Z\le_W F$。在 $C_F$ 中以实数编码连续映射，从而覆盖全部这样的 $Z$。特别地，覆盖了 $C_A$ 中实数预良序的比较关系。每个 $\alpha<\theta_A$ 都是某个这样的预良序中一个实数的秩。读出连续映射码和该实数所给的秩，将无效输入及超界秩送到零，就在 $C_F$ 中得到满射 $B\twoheadrightarrow\theta_A$。所以 $\theta_A<\theta_F$。这也证明了逆向。

**推论。** 由[真值表篇 (S) 和第 6.1 节](LAR_AD_PLUS_SHARP.md#61-一个严格的界)，
$$
 \mathcal P(B)\cap\mathcal U=\Gamma,\qquad
 \theta_A<\theta_{D_A}\quad(A\in\Gamma).
$$
后一式用到 $A\in C_{D_A}$，这由真值表中直接查询 $x\in A$ 得到。因此没有最大的单谓词模型。$\Gamma$ 对可数标记并封闭，任意可数多个 $C_{A_i}$ 同时包含在 $C_{\bigoplus_i A_i}$ 中。故 $\operatorname{cf}^V(\theta)>\omega$。另有 $\theta\le (2^{\aleph_0})^+$，因为每个 $\theta_A$ 以下的非零序数都是实数的满射像。

## 2. 这个并中有什么

$\mathcal U$ 是传递类，有全部序数和实数。对其中的每个实数集，取包含它的一个 $C_A$，其中的整数步胜策仍对全部实数对局有效，$\infty$-Borel 码也仍有效。码的良基性有原模型中实际的秩函数保护。

若 $\gamma<\theta$，取 $C_A$ 使 $0<\gamma<\theta_A$，零序数单独处理。对任意 $F\in\Gamma$，在 $C_{A\oplus F}$ 中应用[下传证明的 D1](LAR_AD_PLUS_TRANSFER.md#3-所需的-moschovakis-编码引理)，得
$$
 \mathcal P(\gamma)\cap\mathcal U=\mathcal P(\gamma)^{C_A}\in C_A.
 \tag{U1}
$$
对 $\gamma^{<\omega}\times\gamma$、$\omega\times\gamma$ 也一样。于是给定 $\mathcal U$ 中的 $X,f$ 和从 $B$ 到 $\gamma$ 的满射，在某个共同的单谓词模型中可得到序数步胜策。由 (U1)，它对整个并仍是胜策。给定实数上的依赖选择问题也一样。因此把 $\mathrm{AD}^+$ 的各条写成明确的一阶公式，以满射表达序数界时，这些公式在 $\mathcal U$ 中成立。

更一般地，$\mathcal U$ 中任一给定的非空集合上的依赖选择实例都有解。取同时包含集合、起点和关系的 $C_A$。在 $C_A$ 中该集合有以一个序数和一个实数为参数的满射呈示。每一步只记下一个实数，按此前历史及此实数解出下一个对象。具体地，对当前对象先取允许后继的最小序数索引，再允许任意能给出此后继的实数。合法的有限实数历史可编码为实数，应用 $\mathrm{DC}_{\mathbb R}$ 后解码。整个构造在这个 $C_A$ 中完成。

**幂集公理在 $B$ 处失败。** 若 $\mathcal U$ 有内部实数幂集，它只能是 $\Gamma$。若 $\Gamma\in\mathcal U$，则 $\Gamma\in C_A$ 对某个 $A\in\Gamma$ 成立。由传递性，$D_A\in C_A$，与严格性矛盾。故不能把以上逐条性质称为一个新的 $\mathrm{ZF}+\mathrm{AD}^+$ 内模型。特别是
$$
 \bigcup_{A\in\Gamma}L(A,B)\ \ne\ L(\Gamma,B).
$$
这个区别即使在包络恰好没有多出实数集时也存在。

## 3. 合并应当先于坍塌

以下固定一个足够大的共同正则高度 $\Omega$，以及[真值表篇第 2 节](LAR_AD_PLUS_SHARP.md#2-两个可比较的测度表示)的同一套地面资料 $(V_\chi,\kappa,U)$、同一条临界序列 $I=\{c_i:i<\Omega\}$。其首项 $c_0=\kappa$，因为在真实测度上正规性把恒等种子以下的各个序数项化为常值，恰好得到 $\kappa$ 的所有前驱。

对 $A\in\Gamma$，记
$$
 M^A=J_\Omega(\operatorname{TC}(\{A,B\})),\qquad
 K^A=\operatorname{Hull}^{M^A}(A,B,B\text{ 的各元素},I\text{ 的各元素}),
$$
后者仍指用所列参数作唯一定义得到的壳。前篇证明了 $K^A\prec M^A$ 且 $K^A$ 的传递坍塌为 $M^A$，尤其 $M^A$ 中每个实数子集均在 $K^A$ 中。设
$$
 K=\bigcup_{A\in\Gamma}K^A,\qquad \mathcal U_\Omega=\bigcup_{A\in\Gamma} M^A.
$$

若 $F=A\oplus C$，则 $M^F$ 中得到 $A$，并在其内部以参数 $A,B$ 计算出相对并类 $M^A$。$K^F$ 含 $A$，把 $K^A$ 中对象的唯一定义相对化到这个内部并类，即得 $K^A\subseteq K^F$。对 $C$ 同理。因而这些壳有共同上界，且 $K$ 上的隶属关系外延。具体说，两个不同对象在某个共同壳里就已有区别它们的成员。

固定 $A$。有
$$
 K\cap M^A\prec M^A .
 \tag{U2}
$$
对有限个参数，取包含这些参数以及 $A$ 的共同壳 $K^F$。将待满足的存在公式在 $M^F$ 中相对化到 $M^A$，借 $K^F\prec M^F$ 取得仍在 $M^A$ 中的见证。这就是 Tarski–Vaught 检验。

$K\cap M^A$ 在 $K$ 内对取成员封闭。其坍塌固定种子，且序数高度为 $\Omega$，因为它含有整条 $I$ 的各点。依 (U2) 及共同层识别，坍塌恰为 $M^A$。故对 $K$ 作一次传递坍塌 $\pi_\Omega$，就同时有
$$
 \pi_\Omega[K]=\mathcal U_\Omega,\qquad
 \pi_\Omega[K\cap M^A]=M^A\quad(A\in\Gamma).
 \tag{U3}
$$

若先分别坍塌 $K^A$，其中的某个序数的编号可能随 $A$ 改变。(U3) 统一了所有编号。

## 4. 共同壳在 $\kappa$ 下的截口

这一步识别 (U3) 赋给 $\kappa$ 的编号。先单独对 $K^A$ 作坍塌 $\pi_A$，写
$$
 d_A=\pi_A(\kappa)=\operatorname{otp}(K^A\cap\kappa).
$$

**引理 U2。** $K^A\cap\kappa$ 本身就是序数 $d_A$，且
$$
 \theta_A<d_A<\theta_{D_A}.
 \tag{U4}
$$

**证明。** 设 $\alpha\in K^A\cap\kappa$，由参数 $A,B$、有限个实数和 $I$ 中有限多个点唯一定义。添加一个无关点可保证用了至少一个指标，并把指标升序排列。该定义的值小于所用的第一个点。由 [S1 的不可分辨性](LAR_AD_PLUS_SHARP.md#3-真值比较引理)，若改用最初的同样多个点，其值 $\beta$ 也小于第一个点 $\kappa$。

事实上，任意同长的递增指标元组给出的值都等于 $\beta$。把最初的有限指标送到该元组的保序代入诱导超幂的初等自嵌入。它固定旧 $V_\kappa$，故固定 $\beta$ 及全部实参数。于是 $\alpha=\beta$，且值与所选指标无关。

列 $\langle\pi_A(c_i):i<\Omega\rangle$ 仍在 $\Omega$ 内闭无界。它严格递增、长 $\Omega$，且在每个极限位置，原先的更早点已在壳中的该点以下共尾。坍塌后这一事实保留。取这条列与 $I$ 的交中同样多个递增点。用原列看，这个定义的值是 $\alpha$。用坍塌列看，由坍塌同构及 $K^A\prec M^A$，它在同一个 $M^A$ 中的值是 $\pi_A(\alpha)$。故 $\pi_A(\alpha)=\alpha$。因为 $\pi_A$ 把 $K^A\cap\kappa$ 满映到 $d_A$，该截口没有遗漏任何前驱。

由[跨高度初等链](LAR_AD_PLUS_GENERIC.md#42-跨高度相容)，$M^A\prec C_A$ 按逐公式意义成立。因此 $M^A$ 内算出的 $\Theta$ 就是 $\theta_A$。它在该层无参数可定义，且 $\theta_A\le(2^{\aleph_0})^+<\kappa$，所以 $\theta_A<d_A$。

为证另一边，在 $C_{D_A}$ 内取全部如下任务的代码。它们从有限个实参数和一个非空递增指标元组唯一定义一个小于首点的序数。有效性用 $D_A$ 的公式查询读取。比较两个值时，两份定义分别使用同一个较长指标元组的前若干个点，再用另一个公式询问两值的大小关系。前述不变性保证这个预良序的序型正好是 $d_A$。编码任务的实数在 $C_{D_A}$ 中全有。该模型内部的良序商序型与外部一致，故它有从 $B$ 到 $d_A$ 的满射。这证明 (U4)。$\square$

于是
$$
 K\cap\kappa=\bigcup_{A\in\Gamma} d_A=\theta,
 \qquad\pi_\Omega(\kappa)=\theta.
 \tag{U5}
$$

一个有用的检验是，对每个 $A\in\Gamma$，$\theta$ 在 $C_A$ 中具有与 $\kappa$ 在 $M^A$ 中对应的带实参数的一阶性质。更精确地，对固定公式 $\varphi$ 以及实参数 $\vec x$，
$$
 M^A\models\varphi(\kappa,A,B,\vec x)
 \quad\longleftrightarrow\quad
 M^A\models\varphi(\theta,A,B,\vec x).
$$
这是 (U2)、(U3)、(U5) 的直接应用。$J_\kappa(\operatorname{TC}(\{A,B\}))\prec M^A$ 由真实高层超幂在初始低层上逐点固定而得。对每个固定公式把这一初等性写成以高度为参数的相对化语句，再把高度从 $\kappa$ 换为 $\theta$，得到
$$
 J_\theta(\operatorname{TC}(\{A,B\}))\prec L(A,B).
 \tag{U6}
$$
特别地，$\theta$ 在每个 $C_A$ 内是正则基数。**这没有计算 $\operatorname{cf}^V(\theta)$。** 见证其在背景中奇异的序列不必在任何一个 $C_A$ 中。

## 5. 对每一个指定模型同时初等

令 $g$ 是 $<\lambda$ 大小的力迫所加的泛型。在扩张中用撇号表示对应的新模型、点类、壳和序数。固定两边共同的足够大正则高度 $\Omega$。对所有旧 $A$ 使用[小力迫比较稿](LAR_AD_PLUS_GENERIC.md)中的定义替换映射
$$
 h^A:K^A\longrightarrow (K')^{A_g}.
$$
此时不要对单个 $K^A$ 作坍塌。

对 $F=A\oplus C$，$h^F$ 送 $A$ 到 $A_g$。这是因为 $A$ 在 $M^F$ 内是一个实数集，单个壳上的坍塌不改变实数集，故可应用前篇的 (G2)。对 $K^A$ 中任何对象，把它的定义相对化到 $L(A,B)$，再在目标中按 $A_g,B_g$ 解释。由唯一性，$h^F$ 在 $K^A$ 上与 $h^A$ 一致。因此诸 $h^A$ 的并 $h$ 有定义且为单射。

更一般地，
$$
 h\upharpoonright(K\cap M^A):
 K\cap M^A\longrightarrow K'\cap (M')^{A_g}
$$
是初等映射。给定任意有限参数元组，同第 3 节一样取共同壳 $K^F$，将公式相对化，在 $K^F$ 中用 $h^F$ 的初等性。随后用两边的 (U2) 回到所比较的子结构。这里不要求目标中的每个新谓词都有旧原像。

令 $J_\Omega=\pi'_\Omega\circ h\circ\pi_\Omega^{-1}$，其中两边的 $\pi$ 都是**合并以后**的坍塌。由 (U3) 和 (U5) 有
$$
 J_\Omega\upharpoonright M^A:M^A\longrightarrow (M')^{A_g}\text{ 初等},
 \qquad J_\Omega(\theta)=\theta'.
$$
后式因为测度的首个临界点在两边都是 $\kappa$，而 $h$ 按同一指标传送它。

当 $\Omega<\Xi$ 时，合并壳仍满足 $K_\Xi\cap\mathcal U_\Omega=K_\Omega$。若 $z\in K_\Xi^A\cap M_\Omega^C$，则对 $F=A\oplus C$ 有 $z\in K_\Xi^F\cap M_\Omega^F$，用前篇 (G5) 即得 $z\in K_\Omega^F$。因此一次坍塌的相容性仍成立。取并得到同一个类映射
$$
 \begin{gathered}
 J:\mathcal U\longrightarrow\mathcal U',\qquad J(\theta)=\theta',\\
 J\upharpoonright C_A:C_A\longrightarrow C'_{A_g}\ \text{初等}\quad(A\in\Gamma).
 \end{gathered}
 \tag{U7}
$$
$J$ 固定旧实数，且对每个 $Z\in\Gamma$ 有 $J(Z)=Z_g$。这些实数集在合并的坍塌下也逐个不变。两次小力迫的定义替换仍可复合。

这里 $J_\Omega$ 表示映射，带有种子参数的 $J_\Omega(S)$ 始终表示 Jensen 层。单独用 $K^A$ 坍塌得到的映射与 (U7) 在实数集上的作用相同，本文并不要求它们对高序数也相同。

## 6. 边界

(U7) 说明量词限制到任一指定 $C_A$ 后的公式得到保持。尚未证明 $J$ 对整个 $\mathcal U$ 的任意公式初等，也未构造从 $L(\Gamma,B)$ 到 $L(\Gamma',B_g)$ 的初等映射。尤其当量词遍历所有新谓词时，不能从每个旧 $A$ 对应的一条初等映射推出反向存在见证。即使 $J(\theta)=\theta'$，也不能由此直接断言 $\sup J''\theta=\theta'$。[下一篇](LAR_AD_PLUS_BOUNDING.md) 把这个差距与 Wadge 共尾性联系起来。
