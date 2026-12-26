# 探索 09　旧真值表的统一识别与新满射界的不动点限制

[真值表篇](LAR_AD_PLUS_SHARP.md) · [共同坍塌](LAR_AD_PLUS_UNION.md) · [同实数包络](LAR_AD_PLUS_ENVELOPE.md)

本篇继续使用给定的 Woodin 列和上方可测基数。沿用 $B,\Gamma,\theta_A,\theta$ 以及 $C_A=L(A,B)$、$E=L(\Gamma,B)$。所用的是地面 $\Gamma$。主定理不依赖下述探索。

[定理 N3](LAR_AD_PLUS_ENVELOPE.md#3-不增加实数时的精确限制) 已知，若不增加实数的扩张有新的 $Y\in\Gamma'\setminus\Gamma$，就有 $\theta<\theta_Y$。这里把这个不等式加强为**闭包条件**。从旧点类构造一个严格递增、在非零极限处连续的序数函数 $b_\Gamma$，它满足
$$
 b_\Gamma(0)=\theta,\qquad
 b_\Gamma(\theta_Y)=\theta_Y,\qquad
 b_\Gamma(\theta')=\theta'
 \tag{F1}
$$
后两式针对上述存在新谓词的情形。函数在地面定义，不使用新点类。

## 1. 先把整族真值表放进包络

**引理 F1。** $E$ 含有函数
$$
                         \mathcal D:\Gamma\to\Gamma,\qquad A\longmapsto D_A .
                         \tag{F2}
$$
对于这一项不必假定 $E\models\mathrm{AD}$。逐个 $D_A\in E$ 是前提的一部分，还须证明它们可在 $E$ 中统一识别。

取[真值表篇第 2 节](LAR_AD_PLUS_SHARP.md#2-两个可比较的测度表示)的真实地面表示 $W=V_\chi$，一个共同正则高度 $\Omega>|W|$，以及相应临界点列 $\langle c_i:i<\Omega\rangle$。固定旧 $A\in\Gamma$，记
$$
 M^A_\Omega=J_\Omega(\operatorname{TC}(\{A,B\})),\qquad
 K^A_\Omega=\operatorname{Hull}^{M^A_\Omega}
        (A,B,\text{全部实数},\text{各个 } c_i).
$$
如[真值表篇第 6 节](LAR_AD_PLUS_SHARP.md#6-为什么每个相对可构造的实数集都由真值表读出)，壳取所有从指定有限参数唯一定义的对象。它是初等子结构，其传递坍塌 $\pi_A$ 的像恰为 $M^A_\Omega$。

### 1.1 在 $C_{D_A}$ 中恢复一条闭无界列

先不用 $c_i$ 本身作参数。以公式号、实参数及 $\Omega$ 以下的有限递增**指标**元组为定义项代码。由 $D_A$ 可以判断一个项是否唯一定义一个序数。合并两个项的指标，按共同指标表改写公式，就能判断两项所给序数的大小及相等。每次查询用的是指标之间的次序关系，无需实际求出对应的 $c_i$。

在 $C_{D_A}$ 中有 $A$、全体实数、每个指标元组以及 $D_A$。因此上述比较和有效项域均为该模型中的集合。背景中它们的良序商正是 $K^A_\Omega\cap\mathrm{Ord}$ 按原序排列，序型为 $\Omega$。较小模型也见它良基，计算的各项之秩相同。特别地，定义“取第 $i$ 个指标所对应的序数参数”的投影项有秩
$$
                 d_i^A=\operatorname{otp}(K^A_\Omega\cap c_i)=\pi_A(c_i).
$$
由替换，整列 $\langle d_i^A:i<\Omega\rangle$ 属于 $C_{D_A}$。

该列在 $\Omega$ 中闭无界。严格递增和共尾性由序型保证。若 $i$ 是非零极限，每个在壳中小于 $c_i$ 的序数都低于某个 $c_j$，$j<i$，而这些较早的点全在壳中，故坍塌后仍有连续性。对任意有限递增元组，$K^A_\Omega\prec M^A_\Omega$ 及其坍塌同构表明，$d_i^A$ 诸点在 $M^A_\Omega$ 中给出的查询答案，仍是 $D_A$。两次读取用的是同一个集合结构。

### 1.2 用唯一性取代对序列的同时选择

在 $E$ 内定义 $\operatorname{Tab}_\Omega(A,D)$ 如下。$D\subseteq B$，无效任务均取负，且存在 $I\subseteq\Omega$ 闭无界，使 $M^A_\Omega$ 中每个有效任务在 $I$ 的任一相应长度的递增元组上都得到 $D$ 指定的答案，实参数遍历全部 $B$。检查用集合满足关系。

由第 1.1 节和 $C_{D_A}\subseteq E$，$D_A$ 满足该条件。若还有别的 $D$，两条证明该条件的闭无界集在背景正则基数 $\Omega$ 内交为闭无界，取其中任意指定有限个递增点，两份查询必相同。所有有关集合结构的计算在 $E$ 中绝对。故 $D_A$ 唯一。现在在 $E$ 中对 $\Gamma$ 用替换就得到 (F2)。没有在 $E$ 中为不可良序的整个 $\Gamma$ 选择闭无界集。$\square$

## 2. 从共同坍塌得到一个序数函数

沿用[共同坍塌 (U2) 至 (U5)](LAR_AD_PLUS_UNION.md#3-合并应当先于坍塌)。对给定序数 $\xi$，取 $\Omega$ 如前，另要求 $\xi+\omega<\Omega$。写
$$
 K_\Omega=\bigcup_{A\in\Gamma} K^A_\Omega,\qquad
 b_\Gamma(\xi)=\operatorname{otp}(K_\Omega\cap c_\xi).
 \tag{F3}
$$
所有壳用**同一条** $c_i$ 序列。若改为更高的比较高度，短壳与长壳在短层内有相同的元素，短高度以下的临界点不动。每个小于 $c_\xi$ 的序数均已在短层，故 (F3) 与所取充分大的高度无关。也可由下面的纯项比较直接得到无关性。

各 $c_i$ 都在壳中，所以 $b_\Gamma$ 严格递增。极限处重复第 1.1 节的共尾计算，可见它连续。由 (U5) 有 $b_\Gamma(0)=\theta$。

**引理 F2。** $b_\Gamma$ 可以只从 $\Gamma,\mathcal D$ 计算。对给定 $\xi$，只需比较以 $A\in\Gamma$、一个实数、自然数和 $\xi+\omega$ 以下有限指标为资料的项。

**先限制指标。** 给定 $z\in K^A_\Omega\cap c_\xi$ 的一个定义。保留不超过 $\xi$ 的指标，将其余有限多个指标按次序换成 $\xi+1,\xi+2,\ldots$。取 $\Omega$ 到自身的严格保序映射，固定 $\xi$ 及以下各点，把所换的一段送回原来的高指标。指定段后仍有序型 $\Omega$ 的余段可用。

这次支撑代入诱导高层超幂的初等自嵌入，且保持 $M^A_\Omega$。由[支撑消去](LAR_AD_PLUS_SHARP.md#21-有限支撑超幂)，$z<c_\xi$ 有支撑全在 $\xi$ 以下的超幂表示，所以它被固定。替换后的定义仍有唯一解，其像是 $z$。由单射性，其解就是 $z$。这里所消去的是**高层超幂表示**中的支撑，原来在相对模型中的定义经代入和单射性才得到相同值。

**再比较不同谓词。** 是否为合格的序数项及是否小于 $c_\xi$，均可加上指标 $\xi$ 后由 $D_A$ 检验。对两份分别含 $A,F$ 的项，令 $H=A\oplus F$。在 $M^H_\Omega$ 中可以恢复 $A,F$，并分别相对化到 $M^A_\Omega$ 和 $M^F_\Omega$。合并指标后，序数比较就是对 $D_H$ 的一次查询。引理 F1 在 $E$ 中统一提供这张表。

所得预良序的良序商按构造正是 (F3) 右侧。$E$ 和任何包含 $E$、具有同样序数和实数的传递 ZF 模型都能作此计算，结果相同。若 $\xi$ 变化，只需在同一套参数上使用同一公式。$\square$

## 3. 哪些序数必须是不动点

**定理 F3。** 设 $M$ 如[引理 N1](LAR_AD_PLUS_ENVELOPE.md#1-一个上界模型可以找回整个旧点类)，且 $\mathcal P(B)^M$ 严格包含 $\Gamma$。写 $\tau=\Theta^M$。则
$$
       \theta<\tau,\qquad
       \forall \xi<\tau\quad b_\Gamma(\xi)<\tau,\qquad
       b_\Gamma(\tau)=\tau .
       \tag{F4}
$$

**证明。** 取 $Y\in\mathcal P(B)^M\setminus\Gamma$。由 N1 有 $E\subseteq M$、$\theta<\theta_Y\le\tau$，且每个旧 $A$ 都是 $Y$ 的连续原像。因此 $M$ 中有 $B\twoheadrightarrow\Gamma$。逐个读取连续映射码，若原像属于 $\Gamma$ 就输出该集合，否则输出空集。检验可以使用 $M$ 中的集合 $\Gamma$。

给定 $\xi<\tau$，$M$ 中有实数满射到 $\xi+\omega$，自然数标签负责末尾的 $\omega$ 段。用有限交织和刚取得的 $\Gamma$ 的实数满射，便能覆盖引理 F2 的全部项资料。读出有效项在良序商中的秩，无效项输出零。这给出 $M$ 中的实数满射到非零序数 $b_\Gamma(\xi)$。由定义 $b_\Gamma(\xi)<\tau$。

$\tau$ 是极限序数，故连续性给出 $b_\Gamma(\tau)\le\tau$。严格递增的序数函数总满足 $b_\Gamma(\tau)\ge\tau$，于是得到等号。$\square$

**推论。** 对不增加实数的相应大小力迫，若有新谓词 $Y\in\Gamma'\setminus\Gamma$，则每个这样的 $\theta_Y$ 都是旧函数 $b_\Gamma$ 的不动点。在扩张中对 $M=C_Y$ 使用 F3 即可。新谓词的各 $\theta_Y$ 在 $\theta'$ 中共尾，由连续性得 $b_\Gamma(\theta')=\theta'$。这证明了 (F1)。

还能给出一个更强的显式下界。从任意 $\alpha<\theta_Y$ 出发，在 $C_Y$ 内反复应用 $b_\Gamma$，取这条 $\omega$ 列的上确界。它仍小于 $\theta_Y$。因为 $C_Y$ 满足 DC，如果 $\Theta$ 有一条可数共尾列，就能为每项同时取实数满射，合并成到 $\Theta$ 的实数满射，矛盾。所得上确界一定是不动点。由此 $b_\Gamma$ 的不动点在 $\theta_Y$ 以下共尾。特别地
$$
             \theta < b_\Gamma(1) <
             \sup_{n<\omega} b_\Gamma^{\,n}(0) < \theta_Y.
             \tag{F5}
$$
中间严格不等号来自 $1<b_\Gamma(0)$ 和严格递增性。迭代与上确界在 $C_Y$ 中的计算与背景相同。

## 4. 包络内部如何识别原来的 $\Gamma$

这里给出一个不使用 $\Omega$ 作指定参数的识别方法，另外假设 $E\models\mathrm{AD}$。对 $A\in\mathcal P(B)^E$，在 $E$ 内检验下述条件。

* 存在极限序数 $\zeta$，使 $M^A_\zeta$ 是传递的 ZF 集合模型，在其中按 $A,B$ 重作的相对并类就是自身，且 $\mathcal P(B)^{C_A}\subseteq M^A_\zeta$。
* 存在 $I\subseteq\zeta$，序型为 $\zeta$，对该集合模型中以 $A,B$ 和任意实数为参数的全部公式，$I$ 的任意两个同长递增元组给出相同真值。

则这两个条件的合取恰好刻画 $A\in\Gamma$。正向取足够高的正则 $\Omega$，盖过 $C_A$ 全部实数子集的出现层。第 1.1 节的坍塌列就是 $E$ 中所需的 $I$。这里不要求 $E$ 知道该高度在外部是正则的。

反向，若 $A\notin\Gamma$，由[定理 N2](LAR_AD_PLUS_ENVELOPE.md#2-若-e-满足-ad它有哪两种形式)有 $E=C_A$。若存在这样的 $M^A_\zeta,I$，在 $E$ 内取它们生成的真值表 $D$。对由 $A,B$、全部实数和 $I$ 中的点生成的唯一定义壳，重复[真值表篇第 6 节](LAR_AD_PLUS_SHARP.md#6-为什么每个相对可构造的实数集都由真值表读出)的论证。该壳初等，坍塌固定种子，因 $I$ 的序型为 $\zeta$，坍塌高度为 $\zeta$，故坍塌恰为同一层。于是该层的每个实数集均由一个任务截面表示。不可分辨性使得只需任务的公式号、元组长度和实参数，无需把序数本身编码为实数。

由第一项的覆盖，$D\in E$ 的实数截面将枚举 $\mathcal P(B)^E$，实数对角取补矛盾。检验中的 ZF 满足关系是对一个**集合**的语法递归，相对模型 $C_A$ 则只在“包含其全部实数子集”的固定公式中出现。

这给出了包络内部的可定义性和 (F4) 的必要条件。它没有从一个不动点构造新的泛 Baire 集，也没有证明所有保持 $\omega_1$ 上平稳集的力迫都有 Wadge 共尾性。
