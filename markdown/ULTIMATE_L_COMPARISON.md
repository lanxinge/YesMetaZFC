# Ultimate L 研究记录 · 超紧测度的比较与直接极限

第 2.3 节直接处理 Woodin 提出的一个中间目标。对 $\Theta$ 以内满足 ZFC 的确定性模型 HOD 秩段，可以在一个序数 $\nu$ 上考察两只含闭无界滤子的测度，并读出 Ketonen 最小均匀测度的完备度。当这些完备度在共尾多个 $\nu$ 上有共同上界时，秩段中有超紧基数，其最小值就是最终稳定的完备度。

第 2、3 节解决相应的局部比较问题。同一列良基超幂，向有限坐标的右端添一项，极限良基。向左端添一项，保持每个根模型元素的像完全相同，极限中却出现序数的无限下降链。对固定临界点、长度任意变化的超紧测度的有限独立积，这一差别由坐标极限次序完全决定。第 3.1 节也给出两个临界点不同时指定种子像的比较判据。

## 1. 有限坐标如何给出模型和比较箭头

在通常的外部 ZFC 中工作。每个标签 $s$ 带非空集合 $X_s$ 和其整个幂集上的可数完备超滤 $U_s$。取能容纳下文所用序数的传递集合 $A=V_\theta$。局部超幂使用全部外部集合函数。对于共有尾段的定理，$\theta\ge\gamma$ 已经足够。结论关于模型的外部隶属关系。

给一个集合大小的线序 $I$。有限支撑 $F=\{s_0<\cdots< s_{k-1}\}$ 上，在 $X_F=\prod_{s\in F}X_s$ 取 Fubini 超滤 $U_F$。按先 $s_0$、后 $s_1$ 的次序逐个量化，即

$$
 Y\in U_F \quad\Longleftrightarrow\quad
 (\forall^{U_{s_0}}x_0)\cdots(\forall^{U_{s_{k-1}}}x_{k-1})\
 (x_0,\ldots,x_{k-1})\in Y .
$$

$\forall^U$ 表示使后续命题成立的取值集属于 $U$。空支撑给出根结构 $A$。若 $F\subseteq G$，把 $f:X_F\to A$ 拉成 $f\circ\pi_{GF}$，未出现的坐标量词消去，故转移保持并反映所有公式的真值。不同代表先移到并支撑上比较。记这些初等超幂的直接极限为 $M(I)$。

这个表示也覆盖最初只给有限坐标表和箭头的情形。若在一个定向偏序上给有限线序及保序单射，各复合相容，箭头保留被传输坐标的 $X_s,U_s$，先形成坐标的直接极限 $I$。$I$ 中任意有限批坐标均来自同一个阶段。等号和隶属都拉到该阶段的共同坐标表上判定，所以模型图的直接极限恰是 $M(I)$。这是带给定测度的坐标传输，额外的初等嵌入需要分别证明有这样的表示。固定一个因子的维数超幂可对照 Enayat、Kaufmann 与 McKenzie 的构造。[论文 §3.2–3.4](https://arxiv.org/pdf/1702.03487#page=12)

## 2. 同一个可读出的序数给出良基性的充要判据

**命题。** 设有同一个极限序数 $\gamma$ 和实际函数 $h_s:X_s\to\gamma$，使每个 $\alpha<\gamma$ 都满足 $\{x:h_s(x)>\alpha\}\in U_s$。那么

$$
 M(I)\text{ 的隶属关系良基}\quad\Longleftrightarrow\quad I\text{ 是良序}.
$$

**从良序构造同时赋值。** 任取可数个有限支撑 $F_n$ 及约束 $B_n\in U_{F_n}$。在可数良序 $J=\bigcup_nF_n$ 上递归选择 $a_s\in X_s$。已经处理了一段初段时，对每个 $B_n$ 保持一个不变量，即将选定的坐标代入以后，其余坐标的 Fubini 量词仍给出真值。初始不变量正是 $B_n\in U_{F_n}$。轮到 $s$ 时，对每个含 $s$ 的约束，不变量展开后的首个未处理量词就是 $\forall^{U_s}x_s$。可选的 $x_s$ 因而组成一个 $U_s$ 大集。所有这些大集只有可数多个，取交后仍可选择 $a_s$。极限步中每个约束只依赖有限个既选值，已在较早步骤处理完这部分。递归终点得到 $a|F_n\in B_n$ 对每个 $n$ 成立。此方向只用了各个超滤的可数完备性。

若 $[F_{n+1},f_{n+1}]\in[F_n,f_n]$ 对每个 $n$ 成立，在 $F_n\cup F_{n+1}$ 上把这次隶属的逐点真值集作为第 $n$ 个约束。上述赋值给出

$$
 f_{n+1}(a|F_{n+1})\in f_n(a|F_n)\qquad(n<\omega).
$$

这与基础公理矛盾。在 ZFC 中集合上的非良基关系给出这样的可数下降链，故极限良基。

**从坏序读出下降链。** 对 $s< t$，固定 $x_s$ 后，$U_t$ 几乎处处有 $h_s(x_s)< h_t(x_t)$。因此 $[\{s\},h_s]\in[\{t\},h_t]$，这里函数值都是序数。任取 $I$ 中的严格下降列，其像就是所求的隶属下降列。□

**超紧测度实例。** 固定不可数正则基数 $\kappa$，允许每个 $s$ 使用不同的 $\lambda_s\ge\kappa$ 以及 $\mathcal P_\kappa(\lambda_s)$ 上不同的细、可数完备超滤。令 $h_s(x)=\sup(x\cap\kappa)$。正则性给出 $h_s(x)<\kappa$，细性给出每个尾段的逆像具有测度一。因此第 2 节覆盖一切已有的这类测度，特别是正规细超紧测度。此处用到的完备性只需支持可数交。

**同一组阶段上的正反例。** 固定一个可测基数 $\kappa$ 和一个正规测度 $U$，令每阶段有 $n=1,2,\ldots$ 个坐标，全用 $U$，取 $h=\mathrm{id}_\kappa$。每个阶段自身良基，且两套比较箭头在全部根常值上给出同一个像。

| 从 $n$ 到 $n+1$ 的坐标箭头 | 坐标极限 | 模型极限 |
| --- | --- | --- |
| $i\mapsto i$ | $\omega$ | 良基 |
| $i\mapsto i+1$ | $\omega^*$ | 各阶段第零坐标的序数依次严格下降 |
| 先固定 $q$ 个坐标，其余 $i\mapsto i+1$，从 $n>q$ 起算 | $q+\omega^*$ | 各阶段第 $q$ 个坐标的序数依次严格下降 |

取任意预先指定的有限 $q$ 都有第三行的例子。这些坏箭头是坐标取位诱导的初等映射。它们说明从局部初等性、根常值以及有限个已指定种子的保持来推导极限良基，缺少一个数学条件。

### 2.1 确定性模型内的 HOD 测度可以直接代入

设传递的背景 $D$ 满足 $\mathrm{AD}^++V=L(\mathcal P(\mathbb R))$，在 $D$ 中固定一个序数 $\omega$-列 $z$，令 $H=\mathrm{HOD}^D_z$。设集合编码的线序 $I$ 及整族 $(X_s,U_s)_{s\in I}$ 属于 $D$，各单项属于 $H$，并由 $H$ 判为可数完备超滤。取共同根 $V_\rho^H$，每个有限乘积和代表函数都用 $H$ 的数据，在 $D$ 中取极限。支撑内用位置 $0,\ldots,k-1$ 编码坐标，容许整张支撑表在 $H$ 外。

若 $I$ 良序，该超幂的隶属关系在 $D$ 中良基。若另有属 $D$ 的函数族 $(h_s)$，各 $h_s\in H$ 满足第 2 节的共同尾段条件，且 $\rho\ge\gamma$，则良基性仍等价于 $I$ 是良序。

证明只需把上面的逐坐标选择改在 $D$ 中进行。Goldberg 与 Sargsyan 的定理 2.9 给出在 $D$ 中扩张每个 $U_s$ 的可数完备真滤子。因此，任何 $D$ 中可数列的 $U_s$ 成员都有共同点，即使该列不属于 $H$。递归中保留每个约束的剩余 Fubini 真值时，每个截面单独都在 $H$，因为约束、这一项所涉及的有限个测度及有限个已选值全在 $H$。在各截面的交中，按 $H$ 的良序取最小值。这个选择只用于纸面存在证明，在 $D$ 中可定义，故无需 $D$ 对任意集合的选择公理。良序支撑下，全部代表也可在 $D$ 中良序化，先排列有限支撑，再用 $H$ 的一个足够高秩段的良序排列函数。故非良基时可递归取下降列，正向证明完毕。反向直接用 $s\mapsto[\{s\},h_s]$ 的保序嵌入。若 $D$ 是更外层宇宙的传递内模型，已在 $D$ 构成的集合关系带有 $D$ 的秩函数，外层仍判它良基。[Goldberg–Sargsyan，《Measures in Nairian models, I》，定义 2.1、定理 2.9](https://arxiv.org/pdf/2610.19088#page=9)

一个有明确定义的非主实例取满足 AD 的 $D=L(\mathbb R)$，$H=\mathrm{HOD}^D$，$\kappa=\omega_1^D$。由 Solovay 定理，$D$ 的闭无界滤子是 $\kappa$ 上的超滤，其在 $H$ 上的限制是 $H$ 中的可测性见证。取 $h=\mathrm{id}_\kappa$ 即得到两种箭头的正反例。对无参数 $H$，Woodin 2026 定理 9.18 在所列背景下甚至给出外部可数完备**超滤**扩张。上段递归只消费可数交非空，因而也能使用带序数列参数的定理。[Solovay 结论与 HOD 上的测度](https://arxiv.org/pdf/2603.20951#page=1) · [Woodin 2026，定理 9.18](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=84)

**允许更大宇宙选择约束的情形。** 若 $D$ 与外层 ZFC 宇宙 $V$ 有相同实数，设 $U\in H$ 且 $D$ 有从 $\mathbb R$ 到 $B\subseteq U$ 的满射，其中每个 $X\in U$ 都包含一个 $B$ 的成员。对 $V$ 中任意 $X_n\in U$，在 $V$ 选实数 $r_n$，使其代表的 $B_n$ 包含于 $X_n$。把 $(r_n)_{n<\omega}$ 编为一个实数，此实数在 $D$ 中。用同一满射解码，便有 $(B_n)_{n<\omega}\in D$。定理 2.9 给出其交非空，故 $V$ 也判 $\bigcap_n X_n\ne\varnothing$。若 $\Theta^D$ 在 $H$ 强不可达且载体 $X$ 在 $H$ 的势小于 $\Theta^D$，则 $H$ 判 $|\mathcal P^H(X)|<\Theta^D$。由 $\Theta^D$ 的定义，$D$ 有从实数到 $U$ 的满射，可取 $B=U$。特别，在真类个 Woodin 基数及普遍贝尔 $A$ 的背景中，Woodin 证明 $\Theta^{L(A,\mathbb R)}$ 在相应无参数 HOD 中是 Woodin 基数。上述范围内，各独立因子对 $V$ 的可数约束均可应用第 2 节的递归，即使整张图由 $V$ 选取。[Woodin 2017，定理 7.5、7.7](https://doi.org/10.1017/bsl.2016.34)

### 2.2 可数共尾性限定含超紧基数的 HOD 秩段高度

设 $D=L(A,\mathbb R)\models\mathrm{AD}^+$，其中 $A\subseteq\mathbb R$。在 $D$ 中有 $V=L(\mathcal P(\mathbb R))$，因为所取幂集包含 $A$ 和全部实数。固定 $z\in(\mathrm{Ord}^\omega)^D$ 与 $H=\mathrm{HOD}_z^D$。取 $D$ 的一个基数 $\omega<\lambda<\Theta^D$，以及 $H$ 的一个基数 $\omega<\kappa<\lambda$。则 **$H$ 中不存在其判为可数完备且细的 $(\mathcal P_\kappa(\lambda))^H$ 上的超滤**。

Woodin 在 2017 年 Remark 7.23 对每个这样的 $\lambda$ 和每个 $D$ 的 ZFC 内模型 $N$ 给出 $\lambda$ 以下共尾多个 $\gamma$，使得 $\gamma$ 在 $N$ 中强不可达，在 $D$ 中的共尾性为 $\omega$。令 $N=H$，取 $\kappa<\gamma<\lambda$ 以及 $D$ 中的序数列 $\beta_n\uparrow\gamma$。若有上述 $U$，则每个

$$
 C_n=\{x\in(\mathcal P_\kappa(\lambda))^H:\beta_n\in x\}
$$

都在 $U$。尽管 $\beta_n$ 的整列在 $H$ 中不能共尾，定理 2.9 使得存在 $x\in\bigcap_n C_n$。这个 $x$ 属于 $H$ 且在 $H$ 中的势小于 $\kappa$。另一方面 $\sup(x\cap\gamma)=\gamma$ 是绝对的序数运算，因此 $H$ 看到一个势小于 $\kappa$ 的集合在正则基数 $\gamma>\kappa$ 中共尾，矛盾。取载体 $(\mathcal P_\kappa(\gamma))^H$ 作同一论证，已经足够。超滤性供定理 2.9 使用。对锥的推导只需细性与可数交非空。[Woodin 2017，定理 7.22、Remark 7.23 及定理 7.24](https://doi.org/10.1017/bsl.2016.34) · [Goldberg–Sargsyan 2026，定理 2.9](https://arxiv.org/pdf/2610.19088#page=9)

**高度推论。** 设 $H\cap V_\tau\models\mathrm{ZFC}+$“$\kappa$ 超紧”，且 $\lambda=(|\kappa|^+)^D<\Theta^D$。则

$$
 \kappa<\tau<\lambda,\qquad |\tau|^D=|\kappa|^D.
$$

若 $\tau\ge\lambda$，取刚才的 $\kappa<\gamma<\lambda$。秩段中的超紧性给 $\gamma$ 这一长度的细、可数完备超滤。因该秩段满足 ZFC 且含 $\gamma$，它含 $\gamma+\omega$。载体、其幂集及可数测度一集合列都在这一秩界以内，所以 $H$ 对这只超滤给出同样判断。前段的共尾列立即导出矛盾。这个区间约束适用于 Woodin 2026 问题 6.16 中满足所示尺度条件的候选，也适用于序数列参数 $z$。$\tau$ 位于区间内时是否出现这样的模型仍有待解决。[Woodin 2026，问题 6.16、定理 9.19](https://doi.org/10.1007/s11537-026-2541-4)

### 2.3 用单个序数上的测度识别 HOD 秩段中的最小超紧基数

在 $D\models\mathrm{AD}^++V=L(\mathcal P(\mathbb R))$ 中令 $H=\mathrm{HOD}_z^D$，其中 $z$ 是 $D$ 的序数 $\omega$-列。令 $\xi\le\Theta^D$，并给定满足 ZFC 的秩段 $K=H\cap V_\xi$。对 $H$ 的无穷正规基数 $\nu<\xi$ 作以下计算。

1. 看 $\nu$ 上是否有两只不同的可数完备超滤，各自包含该模型的闭无界滤子。这叫两只不同的 *seminormal measures*。将满足此条件的正规基数收成 $E$。
2. 对 $\nu\in E$ 取 $\nu$ 上 Ketonen 次序最小的均匀可数完备超滤 $K_\nu$。记 $c(\nu)$ 为最少能取出多少个 $K_\nu$ 成员使交为空。这等于其超幂的临界点。

这些数据在 $H$ 计算。定理 2.8 给 $H\models\mathrm{UA}$，故最小测度唯一。上述测度、闭无界子集、长度不超过 $\nu$ 的可数完备性或失交见证、比较两个测度用的长度 $\nu$ 的 Ketonen 见证，全都在 $V_{\nu+\omega}^H$ 内。因 $K\models\mathrm{ZFC}$，$\nu+\omega<\xi$，故 $K$ 自身算得同样的 $E$ 和 $c$，这里 $E$ 和 $c$ 也可视作 $K$ 内的可定义类。[Goldberg–Sargsyan，定义 3.2、3.3、3.6](https://arxiv.org/pdf/2610.19088#page=10)

**判据。** $K$ 中有超紧基数，当且仅当存在 $\rho<\xi$ 使

$$
 \{\nu\in E:c(\nu)\le\rho\}\ \text{在}\ \xi\ \text{中共尾}.
$$

此时，所有充分大的 $H$-正规基数 $\nu<\xi$ 都属于 $E$，且 $c(\nu)$ 的最终常值恰好是 $K$ 的最小超紧基数。这里对 $\xi$ 只用给定秩段满足 ZFC。

**由测度恢复超紧性。** Goldberg–Sargsyan 定理 3.7 是 UA 下的大基数定理。对每个 $\nu\in E$，$c(\nu)$ 在 $H$ 中确实 $\nu$-超紧。一个相应正规细测度的秩小于 $\nu+\omega$，所以 $K$ 也看到同一个结论。若 $K$ 中每个不超过 $\rho$ 的不可数基数 $\beta$ 都未达到超紧，就在 $K$ 内为每个这样的 $\beta$ 取其第一个超紧性失败的基数长度 $\ell(\beta)$。替代公理给这些长度一个统一的序数上界 $\zeta<\xi$。在给定共尾集合里取 $\nu>\max(\zeta,\rho)$，置 $\beta=c(\nu)$。将其 $\nu$-超紧测度投影到 $\ell(\beta)\le\zeta$，便得到该失败长度的一只正规细测度，矛盾。这个有界化用的是 $K$ 自己的替代公理，适用于在外部共尾性很小的秩段。[Goldberg–Sargsyan，定理 3.7](https://arxiv.org/pdf/2610.19088#page=10)

**由超紧性界定最小测度的完备度。** 在 $K$ 中取最小超紧基数 $\kappa_0$，取任意正规 $\nu$ 满足 $\kappa_0<\nu<\xi$。在 $K$ 中选 $\nu$ 的两个不交平稳子集，例如共尾性为 $\omega$ 和为 $\omega_1^K$ 的两类序数。分别将闭无界滤子限制到这两个平稳集，得到两只 $\kappa_0$-完备真滤子。由 $\kappa_0$ 的强紧性，它们各扩张为 $\kappa_0$-完备超滤，且两只扩张因平稳集不交而不同。若从超紧见证直接验证滤子扩张，在 $K$ 内取高于滤子基数的超紧超幂 $j$，目标含小于 $j(\kappa_0)$ 个成员的像集 $j''F$，从其交取种子即可。故 $\nu\in E$。

再用 $K$ 中 $\nu$ 长度的超紧测度。它在 $H$ 中仍是细且可数完备的超滤。定理 2.9 表明，每个 $D$ 的可数 $\sigma\subseteq\nu$ 所对应的细性锥有共同点，所以 $\sigma$ 包含于一个 $H$-势小于 $\kappa_0$ 的 $H$ 中集合。对 $\nu<\Theta^D$，Goldberg–Sargsyan 引理 3.9 正是将这个覆盖性质转成 $c(\nu)\le\kappa_0$ 的定理。最后，对 $K$ 中所有 $\beta<\kappa_0$ 的候选重复上一段的首个失败长度论证。这些长度有界，超过界后 $c(\nu)<\kappa_0$ 会与定理 3.7 矛盾。故在整段正规基数尾部 $c(\nu)=\kappa_0$。□ [Goldberg–Sargsyan，定理 2.9 与引理 3.9](https://arxiv.org/pdf/2610.19088#page=10)

这一推导给出了 Woodin 问题 6.16 在指定秩段范围内可替换的目标。可直接寻找充分多对 $\nu$ 上的半正规测度，并研究由它们确定的最小测度的完备度。已有文献提供满足“两只测度”条件的实例。在 $\xi$ 于相应 Nairian 模型 $N_\xi^+$ 中强不可达时，Goldberg–Sargsyan 引理 3.10 对 $N_\xi$ 的充分大正规 $\nu$ 给出这样的测度对。其定理 3.33 给出另一组等价条件，以 $N_\xi$ 内的特定弱正规测度的完备度是否趋于无界来区分两种情形，命题 3.34、3.35 分别处理 $\mathrm{AD}_{\mathbb R}+\mathrm{HPC}$ 和 $\xi$ 是 $D$-基数的情形。上面的判据采用固定的 $H$，也适用于只知道 $H\cap V_\xi\models\mathrm{ZFC}$ 的高度。使完备度在实际正例中有界，仍是构造问题。[Goldberg–Sargsyan，引理 3.10、定理 3.33 与命题 3.34–3.35](https://arxiv.org/pdf/2610.19088#page=18)

## 3. 两个超紧测度的带名坐标何时可以换序

设 $U,W$ 分别是 $\mathcal P_\kappa(\lambda)$、$\mathcal P_\delta(\eta)$ 上细且分别 $\kappa$-完备、$\delta$-完备的超滤，$\kappa,\delta$ 为不可数正则基数，$\lambda\ge\kappa,\ \eta\ge\delta$。所谓交换，是将两个带名坐标对调后得到同一个超滤，亦即对**全部**二元集合两种 Fubini 次序真值相同。

**换序判据。** $U,W$ 可交换当且仅当

$$
 [\kappa,\lambda]\cap[\delta,\eta]=\varnothing .
$$

**证明。** 对称地令 $\kappa\le\delta$。若 $\lambda<\delta$，细性和 $\delta$-完备性沿 $y\mapsto\sup(y\cap\delta)$ 推出 $\delta$ 上的均匀 $\delta$-完备超滤，故 $\delta$ 可测并且是强极限。于是

$$
 |\mathcal P_\kappa(\lambda)|\le 2^{|\lambda|}<\delta .
$$

给定二元集合 $S$，针对每个第一坐标 $x$，取 $S_x$ 和其补集中属于 $W$ 的一个。所取集合少于 $\delta$ 个，它们的交 $B$ 仍在 $W$。在 $B$ 上，$S(x,y)$ 只依赖 $x$，两种次序显然相同。这也是 Kunen 交换超幂引理的截面论证。[Goldberg，《On products of ultrafilters》，定理 2.13](https://math.berkeley.edu/~goldberg/Papers/OnProductsOfUltrafilters.pdf#page=6)

若 $\kappa\le\delta\le\lambda$，令 $p(x)=\sup(x\cap\delta)$、$q(y)=\sup(y\cap\delta)$。两者均取值于 $\delta$，且在各自的超滤下避开每个有界初段。对 $R(x,y)\iff p(x)< q(y)$，先量化 $x$ 后量化 $y$ 得真值，先 $y$ 后 $x$ 得假值。这个具体二元集合识别了区间交于端点 $\delta=\lambda$ 的情形。□

**分段推论。** 将一族上述测度分为若干组，每组有共同临界点。假设不同组的所有区间两两不交。任取带名坐标线序 $I$，$M(I)$ 良基当且仅当每组坐标在线序 $I$ 中诱导的次序都是良序。必要性用各组的 $h_s$ 将其下降列嵌入超幂。充分性把各组按临界点递增排列并保留组内次序，得到良序。任一有限支撑从原次序变到此次序只需相邻交换不同组的坐标，每次都保持所有真值。因此两种标号下得到相同的极限关系，第 2 节的同时赋值适用。更一般地，只要不同组之间的带名超滤可交换，证明仍然成立。

例如取严格递增的可测基数 $(\kappa_n:n<\omega)$，每次在最左端添一个未使用过的 $\kappa_n$ 上的正规测度。同一取位图仍给出总次序 $\omega^*$，但每个基数只出现一次，各因子满足截面交换条件，模型极限良基。与第 2 节的第二行对读，两者有完全相同的取位图，差别来自可交换的因子。

### 3.1 指定种子像的比较到底存不存在

令 $S,T$ 各为一列有序的独立因子，源端各因子 $U_s$ 满足第 3 节的超紧测度条件。给定单射 $\iota:S\to T$，以及各自独立的目标坐标上的实际函数

$$
 r_s:X^T_{\iota(s)}\longrightarrow X^S_s,\qquad
 (r_s)_*U^T_{\iota(s)}=U^S_s.
$$

例如可取恒等，或用 $y\mapsto y\cap\lambda$ 把高长度的细测度投到低长度。取一个正则的 $\theta$，严格大于所有载体的秩和基数以及 $\omega$，用共同根 $V_\theta$。任一有限支撑代表函数的值域大小小于 $\theta$，值域的秩有界，故函数本身也在根中。用 $j_S,j_T$ 表示根嵌入，$e_s=[\{s\},\mathrm{id}_{X_s}]$ 表示整坐标种子。

**比较定理。** 存在初等映射 $k:M(S)\to M(T)$ 满足

$$
 k j_S=j_T,\qquad k(e_s)=[\{\iota(s)\},r_s]\quad(s\in S)
$$

当且仅当 $\iota$ 保持每一对**源测度区间相交**坐标的相对次序。若存在，$k$ 唯一。

**证明。** 对任一源有限支撑，把代表函数 $f$ 搬为

$$
 (y_{\iota(s)}:s\in F)\longmapsto f((r_s(y_{\iota(s)})):s\in F).
$$

在目标按目标次序量化这些坐标，利用每个 $r_s$ 的推前等式逐项去掉 $r_s$，所得是按目标诱导次序量化的源乘积。将它排序回源次序时，每个逆序对均由区间不交的源测度组成，有限次相邻交换保持任意真值集。于是上述搬运尊重等价类并保持全部公式。反向若颠倒了区间相交的一对，将上一节的区分集合 $R$ 作为根参数，用 $(e_s,e_t)\in j_S(R)$ 或其否定辨认两个方向。指定像在目标中给出相反真值，故这样的 $k$ 无法存在。最后，每个代表都等于 $j_S(f)$ 在对应种子元组的值，根和种子的像已唯一决定 $k$。□

对两个有限表，枚举单射造成的逆序对并检查各区间是否相交，就能判定给定箭头。取所有 $r_s=\mathrm{id}$、$\iota$ 为双射时，判定的是保持全部种子的同构。上述判据只处理已给出的边缘推前等式，并不选取未知测度。

## 4. 为什么还要读取联合测度

给 $\kappa$ 上的正规测度 $U$，令 $W$ 为 $t(\alpha)=\alpha+1$ 对 $U$ 的推前。考虑 $\kappa^2$ 上的两种联合超滤

$$
 E=(\mathrm{id},t)_*U,\qquad D=U\otimes W .
$$

它们有完全相同的两个一元边缘 $U,W$，都认为第一序数小于第二序数。对 $G=\{(\alpha,\beta):\beta=\alpha+1\}$，则 $G\in E$ 而 $G\notin D$，因为每个竖截面都是 $W$-零的单点。$E$ 就是实际超幂 $j_U$ 中由两个不同序数种子 $\kappa,\kappa+1$ 导出的二元分量。$D$ 来自两个独立的取样因子。两个有限超幂皆良基。

本例也给出消去一个依赖坐标的实际操作。在 $E$ 下，任意代表 $f(\alpha,\beta)$ 可以换成 $g(\alpha)=f(\alpha,t(\alpha))$，逆向给 $g$ 加一个不用的变量。两个替换在测度一集合 $G$ 上互逆，且保持根常值和隶属。对一个比较图逐阶段消去坐标，还须这些替换与给定投影在对应测度下一致。例中只要每次同时传输 $\alpha$ 和它的后继，这项要求就由逐点等式满足。变换用于 $D$ 时，恰好由 $G$ 的真值击破。

**同一个超紧嵌入的两种长度。** 取 $\kappa\le\lambda<\eta$，$W$ 为 $\mathcal P_\kappa(\eta)$ 上的正规细超紧测度，$p(y)=y\cap\lambda,\ U=p_*W$。$j_W$ 中两个实际种子 $j_W''\lambda,\ j_W''\eta$ 的联合测度是 $(p,\mathrm{id})_*W$。在该联合测度下 $x=y\cap\lambda$ 处处成立。在有相同边缘的 $U\otimes W$ 下，该式测度为零，因为对每个固定 $x$，其竖截面的 $W$ 测度等于单点 $\{x\}$ 的 $U$ 测度。取 $\xi\in\lambda\setminus x$，细性给出后者为零。第 3.1 节的单射条件正好排除了把两个独立因子同时投向这里同一个目标坐标的做法。

仓库现有的依赖载体和共同纤维允许直接表述这种二元约束，实际嵌入导出的超幂有到背景良基目标的求值因子。上面的比较在背景 ZFC 与实际全幂集上完成。在可数坍塌鼠模型中，内部测度的可数完备性只量化内部序列，需要另证外部可迭代性或构造同一背景目标。共同纤维与良基的经典关系见 Martin 引理 6.1.4–6.1.5。[仓库长扩张子记录 §2–4](TELE_EXTENDER_KERNEL.md) · [Martin，《Determinacy of Infinitely Long Games》，§6.1](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=328)

### 4.1 固定临界点时，无界长度的投影塔会失去集合样性

设 $D$ 是一族长度，每个 $\lambda\in D$ 有 $\mathcal P_\kappa(\lambda)$ 上的细超滤 $U_\lambda$，且对所有 $\lambda<\eta$ 有 $(y\mapsto y\cap\lambda)_*U_\eta=U_\lambda$。这里只研究给定相干族的后果。若只在集合长度 $\eta$ 以内工作，一个真正的高长度超紧测度连同其全部投影给出实例。取共同根 $V_\theta$，这里固定 $\theta>\kappa+\omega$ 即可，使用全部外部代表，容许载体在共同根以外。

每个 $\beta$ 只要小于某个塔长度，就定义一个落在 $j(\kappa)$ 中的类

$$
 d_\beta=[\lambda,\ x\mapsto\mathop{\mathrm{otp}}\nolimits(x\cap\beta)]\qquad(\beta<\lambda\in D).
$$

每个 $x$ 的大小小于 $\kappa$，故该序型小于初始序数 $\kappa$。投影复合保证 $d_\beta$ 与所取长度无关。对 $\beta<\gamma$，在某个共同高层上，几乎处处有 $\beta\in x$，所以 $x\cap\beta$ 是 $x\cap\gamma$ 的真初段，即 $d_\beta\in d_\gamma$。因此若 $D$ 是无界的可定义真类，则 $j(\kappa)$ 的前驱含有以全体序数为序型的子序，无法是集合。同一推导给出集合长度的结论。对任意序数 $\alpha$，只要 $D$ 有某个长度大于 $\alpha$，前驱就含有长为 $\alpha+1$ 的严格递增列。

另一方面，若各 $U_\lambda$ 在背景中可数完备且每个可数长度集合在 $D$ 中均有上界，任何可数下降尝试均可搬到一个 $U_\eta$，在该层取可数个真值集的交，再逐点求值得到矛盾。全局相干即使保证这种良基性，仍可在集合样性上失败。具体地，任何传递目标中的单一超紧嵌入一旦满足 $j''\lambda\in j(\mathcal P_\kappa(\lambda))$，目标便计算 $j''\lambda$ 的序型为 $\lambda$ 且基数小于 $j(\kappa)$，所以 $\lambda< j(\kappa)$。逐长度选择测度的原始目标与这项上界相容。

## 5. 已有迭代模型如何选出比较箭头

Goldberg、Sargsyan 与 Siskind 2026 年定理 3.11 在 $\mathrm{AD}+V=L(\mathbb R)$ 下给出一个直接连接超滤和分支的例子。对序数上的超滤 $U$，存在一棵遵循 HOD 短树策略的正规无降树，以 $\mathrm{HOD}\mid\Theta$ 为基础，有唯一共尾枝 $b$ 满足 $M_b=i_U(\mathrm{HOD})$ 和 $i_b=i_U|{\mathrm{HOD}}$。定理 3.5 在 $\mathrm{AD}_{\mathbb R}+V=L(\mathcal P(\mathbb R))+\mathrm{HPC}$ 下给出相应结果，其中 HPC 是 hod 对捕获假设。定理 3.6 对一个给定的、策略作用域为 HC 的 least branch hod pair 证明，其可数定向无降迭代族的直接极限是最小共同迭代。后一点的可比较性来自同一个已知策略及正规化。这些陈述来自 2026 年预印本。[Goldberg–Sargsyan–Siskind，定理 3.5、3.6、3.11](https://arxiv.org/pdf/2603.20951#page=8)

同年 10 月，Goldberg 与 Sargsyan 的定理 2.8 在 $\mathrm{AD}^++V=L(\mathcal P(\mathbb R))$ 下给出每一个 $\mathrm{HOD}_z$ 的内部超幂公理，定理 2.9 给出第 2.1 节所用的滤子扩张。其定理 2.5 在进一步规定 $V=L(\mathbb R,\mathrm{Hom})$ 时证明了一个更强结构的弱比较。该结构还带有含序数参数的 $\Sigma_2$ 理论谓词。文章在定理 2.5 后把一般背景中该结构的弱比较列作开放问题。定理 2.8、2.9 论证所援用的定理 2.6 在最大的 Suslin 基数的关键情形，原文注明其证明尚未发表。[《Measures in Nairian models, I》，§2](https://arxiv.org/pdf/2610.19088#page=7)

Sargsyan、Schindler 与 Schlutzenberg 在最小的可迭代真类鼠 $M_{\mathrm{sw}2}$ 上研究两对交错的 Woodin 基数和强基数。他们在 §4.3.2 定义 4.11 中取一个有限序数集 $s$，把符合指定条件的分支映射限制到壳 $H_s^P$。Zipper Lemma 给出同一壳上的映射一致。引理 4.13 给共同后继，引理 4.15 证明稳定参数的壳能覆盖各元素，式 (11) 以下把内部极限与已有的外部良基极限识别为同一个模型。这里的论证同时说明哪些参数足够和为什么所取路径一致。第 2 节的 $q+\omega^*$ 则精确描述只固定任意一个有限参数块时能发生什么。[《Varsovian models II》，定义 4.11、引理 4.13–4.15](https://ivv5hpp.uni-muenster.de/u/rds/varsovian_models_2.pdf#page=26)

文献在定理 5.75 陈述第二个 Varsovian 模型对自身策略封闭，在定理 5.79 及其后计算地幔和充分大坍塌后的 HOD。作者对 5.75 给出一个特例的证明，把完整证明所用的 $\star$-translation 另列。《Varsovian models $\omega$》也明确带有这种翻译与 P-construction 相配合的条件。2026 年的专门预印本发展了标准翻译和 Varsovian 变体，并在摘要注明用重叠的总扩张子直接产生序列扩张子的部分尚缺细节。[《Varsovian models II》，§5.7–5.8](https://ivv5hpp.uni-muenster.de/u/rds/varsovian_models_2.pdf#page=100) · [《Varsovian models $\omega$》，v2](https://arxiv.org/abs/2212.14878) · [《$\star$-translation for Varsovian models》](https://arxiv.org/abs/2602.08184)

Woodin 2026 的猜想 10.5 要求从可扩张基数 $\delta$ 得到一个满足相应逼近、覆盖、泛性条件的 ZFC 内模型，且该模型内部满足定义 9.1。要用局部迭代片段构造它，下一项数学义务是由实际的策略比较识别共同壳上**联合**测度和转移图，证明它们对每个需要的可数下降尝试给出共同纤维。第 2 节在独立积上给出完整构造，第 3 节给出明确的换序障碍，第 4 节的两个实模型指出联合测度携带的额外信息。一般策略的选枝、模型内部的反射和三项外部性质仍是独立的证明义务。[Woodin 2026，定义 9.1、猜想 10.5](https://doi.org/10.1007/s11537-026-2541-4)

## 6. 局部共尾列的 Vopěnka 强迫在原宇宙中有泛型

沿用 $D=D^*$、$K=\mathrm{HOD}^D\subseteq V$、$\delta=\omega_1^D$ 和 $\lambda=\omega_2^D$。预先固定一个无穷序数 $\nu<\lambda$，可取 $\nu=\delta$。短列定理给出 $\lambda$ 中平稳多个在 $K$ 强不可达的 $\gamma>\nu$，在原 $V$ 中各有一条正确型、上确界为 $\gamma$ 的 $\omega$-列 $s$，满足 $s\in D$ 且 $\mathcal P^{\mathrm{HOD}_s^D}(\nu)=\mathcal P^K(\nu)$。这里采用短列定理证明中关于 $\mathrm{OD}^D(s)$ 的结论。每个这样的 $\gamma$ 都有一张 **$K$ 中的集合强迫**，它迫使 $\mathop{\mathrm{cf}}\nolimits(\gamma)=\omega$ 并保持 $\mathcal P^K(\nu)$，而且它的一个 $K$-泛型滤子确实位于 $V$。[短列定理及其地模型构造](ULTIMATE_L_ROWS.md)

**取条件。** 在 $D$ 中令 $X_{\gamma,\nu}$ 由上述性质的全部 $\omega$-列组成，定义中只问它在 $D$ 中正确型、共尾于 $\gamma$ 且其相对 HOD 保持 $\mathcal P^K(\nu)$。地模型中的那条 $s$ 已见证非空。$X_{\gamma,\nu}$ 由 $\gamma,\nu$ 序数可定义。给每个非空 OD 子集取最小序数定义码，以这些码为偏序 $P_{\gamma,\nu}$ 的载体，按所编码集合的包含关系排序。定义码可用秩段、公式、有限序数参数及其固定良序给出。因为所有子集来自一个集合，最小码由替代收成一个集合。载体及排序都是 OD 的序数关系，所以整张偏序属于 $K$。条件所编码的点集可以含 $K$ 外的列。[Vopěnka 的 OD 集合强迫及其点泛型](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=5)

**点给出泛型。** 对每个 $s\in X_{\gamma,\nu}$，令 $G_s$ 由编码点集中含 $s$ 的条件组成。如果 $\mathcal A\in K$ 是极大反链，其各条件所编码集合的并在 $D$ 中仍是 OD。若余集非空，余集的最小码就是和整条反链不相容的新条件。因此 $G_s$ 相交于每个 $K$ 中的极大反链，且由有限交可知它是滤子。在 $K$ 中有按第 $n$ 项的取值 $\eta<\gamma$ 划分的反链，用非空纤维的最小码表示。由这些反链统一给出的名字在 $G_s$ 下恰取值 $s$。又因 $G_s$ 是在 $D$ 中从 $s$ 与序数定义的序数码集合，$G_s\in\mathrm{HOD}_s^D$。该模型含 $K$ 并对名字求值封闭，故

$$
 K[s]\subseteq K[G_s]\subseteq\mathrm{HOD}_s^D,\qquad
 \mathop{\mathrm{cf}}\nolimits^{K[G_s]}(\gamma)=\omega,\qquad
 \mathcal P^{K[G_s]}(\nu)=\mathcal P^K(\nu).
$$

**顶条件已作决定。** 任一非零条件都包含一个 $D$ 中的点 $t$，并属于对应的 $G_t$。若某条件强迫上述共尾性或幂集等式失败，$K[G_t]$ 就会违背刚证的等式。由强迫定理，$K$ 判定顶条件强迫两项同时成立，幂集等式中的旧幂集使用地模型名字 $\check{\mathcal P^K(\nu)}$。对短列定理已在 $V$ 中选出的 $s$，定义 $G_s$ 的序数公式只有地模型参数 $s,\gamma,\nu$。在齐性坍塌的强迫语言里逐个判定该序数码是否属于 $G_s$，用同一齐性论证得 $G_s\in V$。因此 $K[G_s]$ 本身就是 $V$ 内实现的泛型扩张。[派生 HOD 的地模型判定](ULTIMATE_L_REALS.md)

这样的 $\gamma$ 在 $D$ 中可数共尾。若 $K$ 在 $\gamma$ 上有均匀可数完备超滤，第 2.1 节的滤子扩张将使一列有空交的尾段具有共同点。这里的条件取自 $\lambda$ 上分划所筛出的短列。到达 $\lambda$ 本身时 $D$ 判 $\mathop{\mathrm{cf}}\nolimits(\lambda)=\lambda>\delta$，所以把点改成共尾于 $\lambda$ 的 $\delta$-列会得到空载体。终点的保实数共尾映射或满射仍待构造。

## 7. 一个正规测度同时分开所有较小超紧基数的派生 HOD

令 $D=D_\delta^*$，$K=\mathrm{HOD}^D$，$\Theta=\Theta^D$。在可拓 $\delta$ 的背景中，Woodin 的弱封闭定理把这个完整派生模型初等嵌入一次充分坍塌后的 $L(\Gamma^\infty)$。由目标满足 $\mathrm{AD}_{\mathbb R}+\mathrm{DC}$，源也满足它们，且 $D\models V=L(\mathcal P(\mathbb R))$。因此 $D$ 的 Solovay 序列在 $\Theta$ 中共尾且没有末个低于 $\Theta$ 的成员，$K$ 的 Woodin 基数在 $\Theta$ 中共尾。每个 Woodin 基数以下均有无界多个可测基数。以下只用这两种共尾性。[Woodin 2026，定理 6.3、6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4) · [Sargsyan，推论 2.4、定理 2.5](https://sites.math.rutgers.edu/~gs481/bsl.pdf#page=29)

**定理。** 对每个 $\beta<\Theta$，有 $\tau_\beta<\Theta$，使每个在 $K$ 可测的 $\mu\in(\tau_\beta,\Theta)$ 及其每个 $K$-正规测度 $U$ 满足

$$
           U\notin L[X]\qquad(X\in\mathcal P(\beta)^D).
$$

特别地，同一只 $U$ 可同时见证全部这些 $L[X]$ 均未包含 $K$ 的 $V_{\mu+2}$。

**证明。** 令 $\theta$ 为 $D$ 的 Solovay 序列中第一个超过 $\beta$ 的成员，有 $\theta<\Theta$。Woodin 的 Vopěnka 代数引理在 $K$ 给出完全布尔代数 $\mathbb B_\beta$，对每个 $X\in\mathcal P(\beta)^D$ 有 $K$-泛型 $G_X\in D$，使 $X\in K[G_X]$。同一引理将代数的载体取成序数 $\zeta$，并在 **$D$ 中** 证明 $|\zeta|\leq\theta$。因 $\Theta$ 是 $D$ 中的基数，$\zeta<\Theta$。转到 $K$ 即得 $|\mathbb B_\beta|^K<\Theta$。取 $\tau_\beta=\max(\beta,\zeta)$。[Caicedo、Larson、Sargsyan、Schindler、Steel、Zeman，引理 2.2](https://sites.math.rutgers.edu/~gs481/aim-pmax-square.pdf#page=6)

固定 $\mu,U,X$。在 $K$ 中，按 $\mu$ 上的 $U$ 取超幂 $j:K\to M$。代数以 $\zeta<\mu$ 及其上的有限元运算表示，所以 $j(\mathbb B_\beta)=\mathbb B_\beta$，可用同一个 $G_X$ 提升到 $j^*:K[G_X]\to M[G_X]$。其派生正规测度恰是 $U$ 生成的向上闭包。为见此，给 $A\in\mathcal P(\mu)^{K[G_X]}$ 取名字 $\dot A$。在 $K$ 考虑函数 $\alpha\mapsto\|\check\alpha\in\dot A\|_{\mathbb B_\beta}$；因值域大小小于 $\mu$，它在某个 $B\in U$ 上为常值 $b$。由 $b$ 是否属于 $G_X$，得 $B\subseteq A$ 或 $B\subseteq\mu\setminus A$。所以 $U$ 的向上闭包是超滤，又包含于由提升导出的正规超滤，二者相同。

倘若 $U\in L[X]$，因 $L[X]\subseteq K[G_X]$，便可在 $L[X]$ 中形成

$$
        \{A\in\mathcal P^{L[X]}(\mu):(\exists B\in U)\ B\subseteq A\}.
$$

它正是上述正规测度对 $L[X]$ 的限制，因而在 $L[X]$ 中非主、$\mu$-完备且正规。如果 $L[X]$ 有 $\beta$ 以上的可测基数，取其中最小者 $\rho$，在 $L[X]$ 内用其正规测度作超幂。嵌入固定 $\beta$ 和 $X\subseteq\beta$，目标按初等性满足 $V=L[X]$；由相对可构造层级的绝对性，目标与 $L[X]$ 相同。由参数 $\beta$ 定义的最小可测 $\rho$ 须被固定，这与临界点为 $\rho$ 矛盾。∎

**原宇宙中的统一见证。** 在同一定理中取 $\beta=\delta$，固定一次 $\mu$ 和 $U$。任取超紧 $\kappa<\delta$，由 Woodin 的 HOD 表示选 $Z_\kappa\subseteq\Theta_\kappa$ 使 $K_\kappa=L[Z_\kappa]$。在 $\kappa$ 的坍塌扩张中实数基数为 $\kappa$，所以 $\Theta_\kappa\leq(\kappa^+)^V<\delta$。而 $Z_\kappa\in K_\kappa\subseteq V$，它在 $\delta$ 的坍塌扩张中遗传可数，由该扩张的一个实数编码。完整派生模型 $D$ 含全部这些实数，故 $Z_\kappa\in D$。于是

$$
       U\in V_{\mu+2}^{K_\delta}
       \quad\text{且}\quad
       U\notin\bigcup_{\substack{\kappa<\delta\\
                                  \kappa \text{ 在 } V \text{ 超紧}}} K_\kappa .
$$

特别对每个这样的 $\kappa$，$K_\delta\nsubseteq K_\kappa$。同一个论证还说明，若 $Z\subseteq\Theta$ 生成 $K=L[Z]$，则 $\sup Z=\Theta$。此外，对同一 $D$ 中任何 $\beta<\Theta$ 与 $X\subseteq\beta$，都有 $Z\notin L[X]$。这给保实数并加入低处可测的新模型留下了一项具体检验：它必须同时容纳上式中的 $U$；直接取任一较小超紧基数的派生 HOD 都会丢掉它。[Ikegami–Trang 述 Woodin 定理 2.1](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=4) · [较小超紧基数处的共同低段](ULTIMATE_L_SEALING.md)

还能确定 $Z$ 的地面大小。由 Woodin 定理 6.19(3)、10.8，$D$ 可对实数索引的任意非空集合族同时选择。若某 $\gamma<\Theta$ 共尾于 $\Theta$，用实数满射到 $\gamma$，再逐实选择到相应非空初段的实数满射，即得 $\mathbb R^2$ 到 $\Theta$ 的满射。因此 $\Theta$ 在 $D$ 正则，$\mathop{\mathrm{otp}}\nolimits(Z)=\Theta$。结合 $\delta<\Theta<(\delta^+)^V$，可知每个上述 $Z$ 在 $V$ 中的势都恰为 $\delta$。[Woodin 2026，定理 6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4) · [Levinson–Trang，定理 4.12](https://arxiv.org/pdf/2501.05954#page=10)

**正规迭代的整个轨道。** 上述固定的 $U$ 也不属于以下任何实际迭代像。任取超紧 $\kappa<\delta$ 及 $V$ 中 $\kappa$ 上的正规测度 $F$。在 $V$ 中沿 $F$ 及其逐次像作正规迭代，记 $j_\eta:V\to M_\eta$ 为第 $\eta$ 步，$\kappa_i=j_i(\kappa)$。存在一个 $\xi<\delta$ 及 $Y\in\mathcal P(\xi)^V$，使对所有序数 $\eta$ 同时有

$$
           K_{j_\eta(\kappa)}^{M_\eta}
              =L[j_\eta(Z_\kappa)]\ \subseteq\ L[Y],
           \qquad U\notin L[Y].
$$

而且在 $\eta=\delta$ 时，$j_\delta(\kappa)=\delta$ 且

$$
                \delta<(\delta^+)^{M_\delta}<(\omega_2)^D .
$$

为证，在地面把下列资料用一个带有指定元素的良基关系编码：$Z_\kappa$、$\sigma=(\kappa^+)^V$、各个有限幂 $F^{\otimes n}$、所有地面函数 $f:\kappa^n\to\sigma$。这些资料及它们的传递闭包都在某个 $\rho<\delta$ 的 $V_\rho$ 内，由 $\delta$ 强不可达，可将该关系编为上述有界序数集 $Y$。在 $L[Y]$ 内解码得原对象。第 $\eta$ 步的 $j_\eta(\sigma)$ 以下，每个序数都有表示

$$
        j_\eta(f)(\kappa_{i_0},\ldots,\kappa_{i_{n-1}})
                  \qquad(i_0<\cdots<i_{n-1}<\eta).
$$

在后继步把新超幂坐标接到已有支撑末端。若旧代表在测度意义下取函数值 $\kappa\to\sigma$，可统一在其余点改为常零函数，再把最后的求值并入 $f$。极限步的每个元素均来自某个前步。两个代表提升到它们支撑的有序并后，按对应有限 Fubini 幂测试函数值的相等与大小；以同样方式测试函数值是否属于 $Z_\kappa$。这就给出带有 $j_\eta(Z_\kappa)$ 成员标记的良序商。全部测试均在 $L[Y]$ 对固定的地面资料进行，且真正良序的塌缩是绝对的。因此在 $L[Y]$ 中用同一公式和序数 $\eta$ 可算出 $j_\eta(Z_\kappa)$。对 $K_\kappa=L[Z_\kappa]$ 的地面定义用初等性，即得第一个等式。$Y\in D$ 且 $Y\subseteq\delta$，前一定理对同一个 $U$ 给出余下的排除。即使用整条 $\eta\mapsto j_\eta(Z_\kappa)$ 的图作相对可构造层级的谓词，各秩段仍可在同一 $L[Y]$ 中构造。[Kunen，正规迭代的有限支撑表示](https://doi.org/10.1016/0003-4843(70)90013-6)

最后，针对 $j_i(\kappa)$ 把这些函数的值域缩到 $\kappa$，可得 $|\kappa_i|^V\leq\max(2^\kappa,|i|,\aleph_0)<\delta$ 对所有 $i<\delta$ 成立。临界序列在极限处连续且严格递增，故 $\kappa_\delta=\delta$。在 $D$ 中整套地面资料都有一个实数码，而支撑为 $\delta$ 的有限子集。故 $D$ 有从 $\omega\times[\delta]^{<\omega}$ 到 $j_\delta(\sigma)$ 的满射。$\delta$ 可良序且为无限基数，这个积在 $D$ 的基数是 $\delta$。初等性给 $j_\delta(\sigma)=(\delta^+)^{M_\delta}>\delta$，于是得到所述严格上界。这些迭代像保留 $K_\kappa$ 的全部实数，因为 $j_\eta$ 固定 $\mathcal P(\mathbb R)$ 中的每个地面元素。它们共有的实数与把临界点送到 $\delta$ 的事实，均不能恢复上述固定的正规测度。

**包含整个 $K$ 时新参数必须有多长。** 若 $X\in\mathcal P(\beta)^D$，$\beta<\Theta$，且 $W=K[X]$ 判某个 $\rho<\delta$ 可测，则 $|X|^W\geq\rho$。设相反，令 $\alpha=\mathop{\mathrm{otp}}\nolimits(X)$。在 $W$ 中 $\mathop{\mathrm{Col}}\nolimits(\omega,\alpha)$ 大小小于 $\rho$，在 $D$ 中 $\alpha$ 已可数。取 $D$ 中一个给此偏序的枚举。$W$ 的全部稠密子集在 $W$ 内可良序，借该枚举可在 $D$ 注入实数。因此这族稠密集在 $D$ 可数，由 $\mathrm{DC}$ 可在 $D$ 中取一条 $W$-泛型枚举 $f:\omega\to\alpha$。有限或空的 $X$ 已属于 $K$，可先排除。该小强迫保留 $\rho$ 的可测性。将 $f(n)$ 和 $X$ 的第 $f(n)$ 项交替排列，得到取值有界于 $\Theta$ 的单个 $\omega$-序数列 $s$。由它可恢复 $X,f$，所以 $W[f]=K[s]$。Chan–Jackson–Trang 的推论 1.4(2) 在 $D\models\mathrm{AD}_{\mathbb R}$ 给 $K[s]=\mathrm{HOD}_s^D$。Goldberg–Sargsyan 定理 2.9 因而把该模型在 $\rho$ 上的正规测度延拓成 $D$ 中可数完备的真滤子。$D$ 中可枚举的 $\rho$ 上所有余单点都在该滤子，产生矛盾。这一长度下界适用于原地给 $K$ 添加序数集的尝试，其假设甚至允许该次添加产生新实数。[Chan、Jackson、Trang，推论 1.4(2)](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=2) · [Goldberg–Sargsyan，定理 2.9](https://arxiv.org/html/2610.19088v1#S2)

## 8. 在原宇宙同时保留整个派生 HOD 并补入低处的正规测度

仍令 $K=K_\delta=L[Z]$。对每个在 $V$ 可测的 $\kappa<\delta$，固定 $V$ 中 $\kappa$ 上一个正规测度 $F$，令 $\tau=((2^\kappa)^+)^V$。在 $V$ 中存在 $X\subseteq\tau<\delta$ 及传递 ZFC 内模型 $W=K[X]$，使得

$$
            K\subseteq W\subseteq V,\qquad
            F\cap\mathcal P^W(\kappa)\in W .
$$

右侧的集合在 $W$ 中是 $\kappa$ 上的正规测度。这个构造将是否增加实数归结为一套在 $K$ 的单个固定秩段中已存在的全部名字。

**构造与终止。** 设 $a_\alpha$ 编码此前按序数索引的历史，$a_0=\varnothing$，$M_\alpha=L[Z,a_\alpha]$。在 $M_\alpha$ 中用相对可构造良序选择双射 $\pi_\alpha:\lambda_\alpha\longrightarrow\mathcal P^{M_\alpha}(\kappa)$，其中 $\lambda_\alpha=(2^\kappa)^{M_\alpha}$。在 $V$ 记录

$$
        b_\alpha=\{\xi<\lambda_\alpha:\pi_\alpha(\xi)\in F\}.
$$

到下一步把 $(\lambda_\alpha,b_\alpha)$ 添进历史，极限步把此前整个带索引序列编码起来。$|\lambda_\alpha|^V\leq 2^\kappa$，故 $\lambda_\alpha<\tau$。对 $\alpha<\tau$，用规范的序数有限元组配对，把所有座标及各列长度编为 $\tau$ 的一个子集 $a_\alpha$。该码在每个后续模型中均可恢复各前步，故 $M_\alpha$ 按包含递增。

若对所有 $\alpha<\tau$ 都有 $\mathcal P^{M_\alpha}(\kappa)\subsetneq\mathcal P^{M_{\alpha+1}}(\kappa)$，则可在 $V$ 每步取一个刚出现的子集，从而把 $\tau$ 注入 $\mathcal P^V(\kappa)$。故在某个 $\alpha<\tau$ 两个相邻幂集相等。取 $X=a_{\alpha+1}$、$W=M_{\alpha+1}$。$W$ 可由 $Z,a_\alpha$ 重新计算 $\pi_\alpha$，所以 $u=\pi_\alpha[b_\alpha]\in W$。幂集相等给 $u=F\cap\mathcal P^W(\kappa)$。对 $W$ 中的任一小于 $\kappa$ 长序列、退缩函数或对角交，由 $F$ 在 $V$ 中的完备性与正规性立即得到 $u$ 在 $W$ 中的对应性质。∎

取首次稳定阶段，所得 $W_F$ 对指定的 $F$ 还是最小的。若 $K\subseteq N\subseteq V$ 且 $N\models\mathrm{ZFC}$、$F\cap\mathcal P^N(\kappa)\in N$，在 $N$ 中用该迹取代 $F$，按同一规则递归。由超限归纳，给定已相同的历史，$L[Z,a_\alpha]$、其中的规范双射及其每一值在两边相同，对每一值查询测度也相同。极限处 $N$ 的替代公理将其递归的历史作为一个集合收集。因此 $N$ 与 $V$ 得到相同的首次稳定阶段及末端码，$W_F\subseteq N$。于是下面的实数条件对含 $K$、接受这一只 $F$ 的迹的保实数模型既充分又必要。

每一单步对短序列的作用可以直接计算。若 $\langle A_i:i<\xi\rangle\in M_\alpha$ 且 $\xi<\kappa$，$A_i\subseteq\kappa$，则 $\{i<\xi:A_i\in F\}\in M_\alpha$。按实际决定对每个 $i$ 取 $A_i$ 或其补，所有所取的集合在 $F$ 中，故有共同元素 $\gamma<\kappa$。所求集合恰为 $\{i<\xi:\gamma\in A_i\}$。这条性质控制直接向测度查询的短列。即使在第一步，允许全部名字时也有区别：若把初始模型换为 $L$，$F\cap L$ 便能在添加其码的模型中定义 $L$ 的非平凡良基超幂。其目标为 $L$，由 Kunen 对 $0^\#$ 的刻画，出现了 $L$ 外的实数。[Kunen，迭代超幂与 $L$ 的自嵌入](https://doi.org/10.1016/0003-4843(70)90013-6)

**实际候选的所有实数名字。** 第 7 节的 $\mathbb B_\delta\in K$ 可同时用于全部上述 $X$。因为 $X\in V$ 且有界于 $\delta$，它在大坍塌后遗传可数并属于 $D$。在 $D$ 内，Chan–Jackson–Trang 推论 1.6 和 Vopěnka 引理给

$$
            W=K[X]=\mathrm{HOD}_X^D=K[G_X].
$$

取一个 $K$-可测基数 $\mu<\Theta$，高于 $\delta$ 及 $\mathbb B_\delta$ 的序数载体。在 $K$ 中 $\mu$ 强不可达，因而 $\mathcal N=({}^{\omega}\mathbb B_\delta)^K$ 属于 $V_\mu^K$。写 $Q=\mathbb R^K$，对每个实际候选都有完整的等价式

$$
 \mathbb R^W=Q\quad\Longleftrightarrow\quad
  (\forall b\in\mathcal N)\ \{n<\omega:b(n)\in G_X\}\in Q .
$$

因为每个实数名字的第 $n$ 位都可取布尔值，而每个这样的布尔值列也定义一个实数名字。$V_\mu^K$ 在 $K$ 中大小为 $\mu$，在 $V$ 中大小恰为 $\delta$：一方面 $\delta<\mu<\Theta\leq(\delta^+)^V$，另一方面 $K$ 中给出的双射在 $V$ 仍有效。具体到 $\mathcal N$，代数中询问“$\alpha\in X$”的不同条件已有 $\delta$ 个，因此在 $V$ 中所有这些名字的集合也恰有 $\delta$ 个元素。该定理提供了真测度与整个 $K$ 的相容扩张、短列读数以及固定的实数名字集合。尚缺的是为某个地面 $F$ 证明上式右侧。[Chan、Jackson、Trang，推论 1.6](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=3) · [Caicedo 等，引理 2.2](https://sites.math.rutgers.edu/~gs481/aim-pmax-square.pdf#page=6)

## 9. 在原宇宙保住预定幂集，补入 $\delta$ 以下的 Woodin 基数

**定理。** 固定 $V$ 中的可拓基数 $\delta$ 及其完整派生 HOD $K=K_\delta$。每给 $\nu,\eta<\delta$，原 $V$ 中都有 $\beta<\delta$、$X\subseteq\beta$、$\max(\nu,\eta)<\rho<\zeta<\delta$，使 $P=K[X]$ 满足

$$
    K\subseteq P\subseteq V,\qquad
    \mathcal P^P(\nu)=\mathcal P^K(\nu),\qquad
    P\models\text{“$\rho$ 可测，$\zeta$ 是 Woodin 基数”}.
$$

可以将 $\nu$ 增大到 $\omega$，故 $\mathbb R^P=\mathbb R^K=Q$。这里的 $\rho,\zeta$ 是 $P$ 的大基数。此构造对测度在 $V$ 中能否延拓为正规测度没有要求。

**锥上的幂集。** 在 $D=D_\delta^*$ 中工作。由第 7 节，$D\models\mathrm{AD}_{\mathbb R}+\mathrm{DC}$。取 $Z\in K$、$K=L[Z]$。对实数 $y$ 令

$$
          M_y=L[Z,y],\qquad H_y=\mathrm{HOD}^{M_y}_{Z}.
$$

每个 $H_y$ 含 $Z$ 及所有序数，从而含整个 $K$。$y$ 与 $t$ 若生成同一 $L[Z,y]$，就给出同一个 $H_y$。现证在一个 Turing 锥上 $\mathcal P^{H_y}(\nu)=\mathcal P^{K}(\nu)$。若失败的 $y$ 构成的度不变集合含有一锥，在该锥上由 $H_y$ 的规范定义良序选最小 $a_y\subseteq\nu$，满足 $a_y\in H_y\setminus K$。可把选择统一定义于全部失败的 $y$。对每个 $i<\nu$，陈述“$y$ 失败且 $i\in a_y$”由 Martin 锥测度决定。因 $\nu<\omega_1^D$，这些决定与失败锥有共同的子锥。子锥上的 $a_y$ 恒为 $\{i<\nu:\text{第 }i\text{ 项的肯定决定含锥}\}$。该集合在 $D$ 从 $\nu,Z$ 和序数可定义，$Z\in\mathrm{HOD}^D$，所以它属于 $K$，矛盾。对度不变的成败两侧再用锥定理即得所述锥。[Ketchersid，定理 3.1 及普通锥与 $Z$-锥的关系](https://ivv5hpp.uni-muenster.de/u/rds/MoreStructure.pdf#page=8)

**锥上的大基数。** Koellner–Woodin 定理 5.40 适用于任意序数类 $S$，断言在 $S$-锥上 $(\omega_2)^{L[S,y]}$ 是 $\mathrm{HOD}^{L[S,y]}_S$ 的 Woodin 基数。取 $S=Z$。$Z$-锥以 $c\in L[Z,y]$ 为条件，包含以同一 $c$ 为基的普通 Turing 锥。因此可与上段得到的锥相交。[Koellner–Woodin，《Large Cardinals from Determinacy》，定理 5.40](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=139)

同一个模型在另一锥上还把 $\rho_y=(\omega_1)^{M_y}$ 判为可测。给出较低强度部分的直接证明。在 $D$ 中，若 $M_y$ 内有从 $Z$、序数可定义而内部未确定的自然数博弈，用其规范定义码选第一个收益 $A_y$；对其余 $y$ 置 $A_y=\varnothing$。用秩段、公式和序数参数编码定义，使这项选择对 $y$ 由一个固定公式给出，并仅依赖 $M_y,Z$。玩一个普通长度 $\omega$ 的自然数博弈，每方各步同时报实际走法和一个辅助数字，以完整盘的实码 $t$ 选定 $A_t$，第一方恰在实际盘属于 $A_t$ 时赢。该收益属于 $D$，故有实数编码的胜策。若坏模型含锥，取 $y$ 同时计算锥基与胜策。让对手的辅助流固定为 $y$，在 $M_y$ 中递归模拟胜方的实际策略。对 $M_y$ 中按该策略所下的每一实际盘，完整盘 $t$ 属于 $M_y$ 且计算 $y$，故 $L[Z,t]=M_y$，实际收益恰为 $A_y$。它遂在 $M_y$ 被确定，矛盾。坏集度不变，故好集含锥。

在这样的 $M_y$ 内，将 Turing 锥按 $r\mapsto\omega_1^{\mathrm{CK},r}$ 推到 $\rho_y$，只测量 $H_y$ 中的子集。对每个此类子集，原像是从 $Z$ 及序数可定义的度不变集合，刚证的内部确定性使其或其补含锥。每个尾段的原像含锥，因为 $M_y$ 中有实数可编码给定的较小序数。至多可数多个锥基可在 $M_y\models\mathrm{ZFC}$ 中联结成一个实数，而 $H_y$ 中长度小于 $\rho_y$ 的族在 $M_y$ 可数。因此得到 $\rho_y$-完备的均匀超滤。其定义从 $Z$ 及序数给出，所有成员均在 $H_y$，故超滤本身在 $H_y$。在 $H_y$ 中正规化即可。[Koellner–Woodin，序数可定义博弈和锥测度](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf)

在 $D$ 中，$M_y$ 的实数可良序，因而可数，故 $\rho_y<\delta$。又因 $\rho_y$ 在 $D$ 可数，$\mathcal P^{M_y}(\rho_y)$ 可在 $D$ 注入实数；该族有 $M_y$ 中的良序，故也在 $D$ 可数。由 $M_y$ 中的选择公理，$\zeta_y=(\omega_2)^{M_y}$ 注入此族，所以 $\zeta_y<\delta$。

**降回原宇宙。** 固定上面各锥的一个共同基 $c$。在给出 $D$ 的大坍塌 $V[G]$ 中，由 $\delta$ 正则，$c=\dot c^g$ 已落在某个初段 $g=G\restriction\xi$ 中，$\xi<\delta$。取其地面的 nice 名字，用 $A\subseteq\alpha<\delta$ 对名字及解码所需的有限个指定元素作良基编码。令 $N_0=K[A]\subseteq V$。预指定 $\nu,\eta$ 后，选 $\max(\xi,\alpha,\nu,\eta)<\gamma<\delta$ 并取 $G$ 在坐标 $\gamma$ 的泛型 $f$，它满射 $\omega\to\gamma$。$h=(g,f)$ 对 $V$ 是初段坍塌和 $\mathop{\mathrm{Col}}\nolimits(\omega,\gamma)$ 的乘积泛型；按有限序数条件表示，该乘积在 $N_0$ 中计算相同，且可由序数定义、弱齐性。在 $N_0[h]$ 中，$A,g,f$ 都已有实数码，且 $c=\dot c^g\in N_0[h]$。取一实数 $y$ 编码该三元组并和 $c$ 联结。它属于 $D$ 的全体实数，计算 $c$，且

$$
                         M_y=K[y]=N_0[h].
$$

一个方向由解码得到 $A,h$ 后对 $N_0$ 的名字求值，另一个方向由 $Z,y\in N_0[h]$ 得到。因此上面的两个大基数及幂集结论在 $H_y$ 同时成立，而 $f\in M_y$ 还给出 $\gamma<\rho_y$。

因为 $Z\in N_0$，弱齐性给 $H_y=\mathrm{HOD}^{N_0[h]}_Z\subseteq N_0\subseteq V$。具体地，若一个序数集可在扩张中从 $Z$ 和序数定义，逐位的强迫断言就由顶条件决定，地模型因而有这个集合；遗传序数可定义的任意对象可用上述序数集编码。对地面对象 $a\in N_0$ 是否属于 $H_y$ 也可用顶条件判定，所以此类在 $N_0$ 中以 $Z$ 和强迫偏序作参数可定义。此处新实数 $y$ 只用于证明其性质。

固定初始锥基、名字和 $A$ 后，可计算所得两个大基数的位置。对每个充分大的 $V$-基数 $\gamma<\delta$，在 $N_0$ 中上述乘积大小为 $\gamma$，把 $\gamma$ 坍至可数并保留其后继与二次后继。因此 $\rho_y=(\gamma^+)^{N_0}$、$\zeta_y=(\gamma^{++})^{N_0}$。同一个地面类 $N_0$ 适用于所有这样的 $\gamma$。

**保留 Woodin 基数的有界码。** 写 $\rho=\rho_y$、$\zeta=\zeta_y$。在 $H_y$ 内用选择公理给 $V_{\zeta+\omega}^{H_y}$ 及其成员关系取带根的序数码 $X$。因 $H_y\subseteq V$，$\zeta+\omega<\delta$，且 $\delta$ 在 $V$ 强不可达，此秩段在 $V$ 的大小小于 $\delta$。取 $H_y$ 的初始基数为编码载体，其在 $V$ 的大小也小于 $\delta$，因此整个关系可编为某个 $\beta<\delta$ 的子集。现在 $P=K[X]\subseteq H_y$，且解码得 $V_{\zeta+\omega}^P=V_{\zeta+\omega}^{H_y}$。$\rho$ 上的正规测度、$\zeta$ 以下见证 Woodin 性的短扩展子及对各个 $A\subseteq V_\zeta$ 的测试都在该共同秩段计算。具体地，采用“对每个 $A\subseteq V_\zeta$，有 $\kappa<\zeta$ 对 $A$ 强至 $\zeta$”的刻画，每个 $\lambda<\zeta$ 所需的 $(\kappa,\lambda)$ 扩展子、其有限支撑函数及关于 $V_\lambda,A\cap V_\lambda$ 的超幂计算均可在此段完成。因此 $\rho$ 可测而 $\zeta$ 是 $P$ 的 Woodin 基数。由 $K\subseteq P\subseteq H_y$ 又得预定幂集等式。∎

上述证明还可从已取得的 $K[X_0]$ 出发，其中 $X_0$ 是 $\delta$ 的有界子集且属于 $V$。在 $D$ 内由 Chan–Jackson–Trang 推论 1.6，$\mathrm{HOD}_{Z,X_0}^D=K[X_0]$。用 $(Z,X_0)$ 的序数码代替 $Z$ 重复该证明，取 $\nu<\delta$ 大到足以在旧模型中编码需保存的整个旧秩段。幂集等式使该秩段的全部子集及其扩展子测试继续相同。于是对每个指定的有限 $n$，一个原位模型可同时保有 $n$ 个逐次新增的 $\delta$ 以下 Woodin 基数及原来的全部实数。要在一个模型中统一至 $\delta$，仍要控制极限处综合各次选择所产生的序数码。[Chan–Jackson–Trang，推论 1.6](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=3)

可数次选择已可在一个模型内统一。长度 $\omega^2$ 的博弈给出对整条度尾列的幂集保护，同时可把任何指定的 $\delta\leq\theta<(\omega_2)^D$ 的双射装入同一有界码。可数 Woodin 序列的上确界仍小于原 $\delta$。[可数叠加及同时保留双射的证明](ULTIMATE_L_WOODINS.md)

<a id="woodin-stack"></a>

## 10. 任意预定长度 $\tau<\delta$ 的保幂集 Woodin 序列

**定理。** 给原宇宙中的 $\tau,\nu,\eta<\delta$ 及 $\delta\leq\theta<\lambda=(\omega_2)^D$。存在原 $V$ 中有界于 $\delta$ 的序数集 $X$，使 $K[X]$ 保 $\mathcal P^K(\nu)$ 及全部 $K$-实数，包含一条严格递增、长度为 $\tau$ 的 Woodin 基数序列，其各项位于 $(\eta,\delta)$，且 $L[X]$ 已有双射 $\delta\leftrightarrow\theta$。$\tau$ 可在原宇宙中不可数。以下将 $\nu$ 预先增大到至少 $\omega$，并可取 $\tau>0$。

用有界参数压缩定理，先取地面 $B$ 使 $L[B]$ 已有指定双射且 $K[B]$ 保 $\mathcal P^K(\nu)$。在 $D$ 将 $Z,B$ 合为序数集 $S$，于是 $\mathrm{HOD}^D_S=L[S]=K[B]$ 且 $\mathrm{HOD}^D_{S,y}=L[S,y]$ 对实数 $y$ 成立。仍用 $d(y)=\{z:L[S,z]=L[S,y]\}$ 记 $S$-度，$\mathcal D_S$ 为这些度组成的集合。每个度在 $D$ 遗传可数。[有界参数压缩](ULTIMATE_L_ROWS.md) · [相对 HOD 与 $S$-度](ULTIMATE_L_WOODINS.md)

**固定长度的博弈。** 在 $D$ 内，令 $0<\alpha<\omega_1^D$。对 $A\subseteq\mathcal D_S^\alpha$ 玩长度 $\omega\cdot\alpha$ 的自然数博弈。第 $i$ 个 $\omega$ 块两方交错下成实数 $r_i$，第一方恰在 $\langle d(r_i):i<\alpha\rangle\in A$ 时赢。此博弈确定。由 $D\models\mathrm{DC}+\mathrm{AD}_{\mathbb R}$，每个实集在 $D$ 中有尺度。Martin 和 Woodin 的固定可数长度定理从 AD 及全部实集有尺度，得到每个固定可数序数长度的自然数博弈均确定。长度 $\omega\cdot\alpha$ 及每种所需尾长都在这个定理范围内。[Woodin 2026，定理 3.55](https://doi.org/10.1007/s11537-026-2541-4) · [Neeman 述 Martin–Woodin 的固定可数长度定理，第 1 页](https://www.math.ucla.edu/~ineeman/int.pdf/#page=1)

记 $\mathcal U_\alpha$ 为第一方可赢的那些 $A$。它是由 $S,\alpha$ 定义的可数完备超滤，证明依赖以下事实。给可数多份上述同长度游戏的策略，每份任意指定为第一方或第二方策略，均可为它们造出一盘遵守各自策略的棋，使全部棋局产生**同一条度列**。

在第 $i$ 块开始时，为每份策略保留已经实际下出的那一份历史。在这一固定历史上，策略对随后单个 $\omega$ 块的截面只需在自然数的有限序列上取值，故有实数码。选实数 $y_i$ 同时计算所有当前截面码。在各盘中都让未指定策略的一方用自己的轮次抄写 $y_i$，另一方照其截面策略下。各盘的新块实码都可由 $y_i$ 计算，且每个块都计算 $y_i$，所以具有同一 $S$-度。即使 $i$ 是无限极限，也只处理每份策略的一份既成历史。在 $D$ 中固定 $\alpha$ 的实数编码以及所给策略的枚举，所有阶段的实际盘及并行历史都是实数可编码的数据。定理 6.19(3) 的实数索引选择允许对这些数据统一选取下一步所需的实数，再作 $\alpha$ 步递归。[Woodin 2026，定理 6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4)

若第二方能在收益 $A$ 的博弈中赢，则第一方能在收益 $A^c$ 的博弈中赢；否则第二方也能在后一个博弈中赢，同时实现这两份策略给出矛盾。又若第一方能分别赢每个 $A_n$，第二方却能在收益 $\bigcap_n A_n$ 的博弈中赢，同时实现这些策略也给出矛盾。结合确定性、空集不能赢及向上封闭性，即得所述超滤。

**一次保护整条尾列。** 设 $p$ 为一个 $D$-可数长的度前缀，$\xi<\delta$，$\alpha$ 是剩下的非零尾长。对每个 $v\in\mathcal D_S^\alpha$，取在 $\mathrm{HOD}^D_{S,p,v}$ 中而不在 $\mathrm{HOD}^D_{S,p}$ 中的第一个 $\xi$ 子集，若无则取空集。沿 $\mathcal U_\alpha$ 逐位取多数，所得集合由 $S,p$ 及序数定义，属于 $\mathrm{HOD}^D_{S,p}$。因 $\xi$ 在 $D$ 可数，可数完备性给出第一方的一份胜策，使每一盘遵守它的尾列都满足

$$
        \mathcal P(\xi)^{\mathrm{HOD}^D_{S,p,v}}
                   =\mathcal P(\xi)^{\mathrm{HOD}^D_{S,p}} .
$$

空尾直接满足同一结论。初始时取 $\xi=\nu$。产生一个新的 Woodin 基数 $\zeta_i$ 后，用此时的前缀另取一份保护 $\mathcal P(\zeta_i)$ 的尾策略。

**在原 $V$ 安排全部 $\tau$ 步。** 取 $\mathop{\mathrm{Col}}\nolimits(\omega,{<}\delta)$ 的名字作地面递归。第 $i<\tau$ 步的前缀 $p$ 在 $D$ 遗传可数，故 Koellner–Woodin 定理 5.43 给一整个 $S$-锥的 $y$，使

$$
       \zeta_i=(\omega_2)^{\mathrm{HOD}^D_{S,p,y}}
           \quad\text{在 }\mathrm{HOD}^D_{S,p,d(y)}\text{ 中是 Woodin。}
$$

该定理只要求 $p\in H(\omega_1)^D$。相同 $S$-度的实数相互从 $S$ 及序数可定义，故加上同一 $p$ 后，所计算的 $\zeta_i$ 也相同。选锥基时还可要求 $L[S,y]$ 含有 $\max(\eta,\sup_{j< i}\zeta_j)$ 的可数良序码，以保证严格增长。$\zeta_i<\delta$ 同样来自 AD 背景的 $\omega_1$ 在每个 ZFC 内模型中强不可达。[Koellner–Woodin，定理 5.43、引理 6.16 及后文](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=146)

另把所有仍在进行中的尾策略各自**当前实际历史**的下一块截面码联结为一个实数。对外层 $V[G]$，指标 $i<\delta$ 也是可数的，故即使整族高秩策略并未作为同一集合落在 $D$，这些截面实码仍可在 $V[G]$ 编成单个实数，而 $D$ 含有它。将此实数与所需锥基、良序码合并。由强迫最大原理，在 $V$ 取它的 nice 名字，链条件使其支撑有界于 $\delta$。把该名字及解码所需的地面偏序编为 $A_i\subseteq\gamma_i<\delta$。同可数叠加的下降步骤，选包含其支撑的初段泛型 $g_i$ 与更大的独立坍塌 $f_i$，取 $y_i$ 使

$$
               L[S,y_i]=L[S,A_i][g_i,f_i]
$$

且 $y_i$ 计算所合并的实数。在各份仍进行的策略游戏中让对手抄写 $y_i$，逐个计算该盘的实际新块，所有块度都等于 $d_i=d(y_i)$。每份策略仅在自己的起始时刻加入。在极限阶段保留各盘到此时的实走历史即可；这些实走名字可以随泛型变化。所有已完成的固定可数长棋局均可由实数编码，确实是 $D$ 中的棋局。对下一步仍用同一办法选择名字。地面中 $|\tau|<\delta$ 且 $\delta$ 正则，递归中的各个低支撑以及最终所需的秩始终有共同的 $\delta$ 以下上界。[可数叠加的地面名字构造](ULTIMATE_L_WOODINS.md)

对每一步，$A_i$、初段切点及独立因子均由 $V$ 中的名字递归选定。重排全部坍塌因子自然数输入的同一个有限置换属于 $L$，故在每个 $L[S,A_i]$ 中都把这两个泛型送到产生同一扩张的泛型。可直接用右侧模型定义 $d_i$ 为生成它的实数的全集，所以整条 $\vec d=\langle d_i:i<\tau\rangle$ 的名字在该弱齐群下保持。由齐性，

$$
          H=\mathrm{HOD}^D_{S,\vec d}\ \subseteq V
$$

且 $H$ 可由地面名字在 $V$ 定义。各前缀由 $\vec d$ 定义，故相应的相对 HOD 均按包含进入 $H$。初始尾策略保留了 $\mathcal P^K(\nu)$，以后每份策略都保护了对应的 $\mathcal P(\zeta_i)$ 直到终局。旧模型中 $\zeta_i$ 强不可达；两模型在它的幂集相同，则它们计算同一 $V_{\zeta_i}$ 及其幂集，故原 Woodin 性在 $H$ 内保留。$\langle\zeta_i:i<\tau\rangle$ 由 $\vec d,S$ 及序数定义，整列属于 $H$。它在 $V$ 中的上确界小于 $\delta$。在 $H$ 中给一个容纳 $B$、整列及所有 $V_{\zeta_i+\omega}^H$ 的秩段取带根序数码，并标记 $B$ 与该列，其载体小于 $\delta$。所得 $X\in V$ 还原这些资料，所以 $K[X]$ 与 $L[X]$ 分别满足所述结论。∎

此定理可为每个 $\tau<\delta$ 单独提供模型。这里对一个有界码存在刚性的上界。由第 7 节末的长度引理，对 $X\subseteq\beta<\delta$，$K[X]$ 中每个低于 $\delta$ 的可测基数均不超过 $|X|^{K[X]}\leq\beta$。每个 Woodin 基数是可测基数的极限，故该模型在 $\delta$ 以下的每个 Woodin 基数也不超过同一个界。特别地，上述各次构造必须有 $\sup_{i<\tau}\zeta_i\leq |X|^{K[X]}$。任何单一有界码都无法产生 $\delta$ 以下无界的 Woodin 基数。
