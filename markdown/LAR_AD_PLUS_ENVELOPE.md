# 探索 08　不增加实数的力迫与旧点类生成的相对模型

[主证明](LAR_AD_PLUS.md) · [单谓词模型的并](LAR_AD_PLUS_UNION.md) · [Wadge 共尾问题](LAR_AD_PLUS_BOUNDING.md) · [可数覆盖](LAR_AD_PLUS_COVER.md)

固定 $B=\omega^\omega$ 和 $\Gamma=\mathrm{UB}_\lambda$，背景仍是一列 Woodin 基数共尾于 $\lambda$，上方有一个可测基数。记
$$
 C_A=L(A,B),\qquad \theta_A=\Theta^{C_A},\qquad
 \theta=\sup_{A\in\Gamma}\theta_A,\qquad E=L(\Gamma,B).
$$
$E$ 使用整个 $\Gamma$ 作为集合参数。它与逐个生成再取并的 $\mathcal U$ 不同。本篇使用[真值表篇的封闭性 (S)](LAR_AD_PLUS_SHARP.md#1-目标和方法)和[引理 U1 的严格比较](LAR_AD_PLUS_UNION.md#1-单谓词模型排成一条链)，不预设 $E$ 满足 AD。全局泛 Baire 版按[共尾问题第 1 节](LAR_AD_PLUS_BOUNDING.md#1-局部版和全局版)增大 $\lambda$。

## 1. 一个上界模型可以找回整个旧点类

**引理 N1。** 设 $M$ 是同序数、同实数的传递 ZF 内模型，满足 AD，且每个 $A\in\Gamma$ 都属于 $M$。允许 $M$ 位于一个不增加实数的外部扩张中。则
$$
 \Gamma=\{Z\in\mathcal P(B)^M:\Theta^{L(Z,B)}<\theta\}\in M .
 \tag{N1}
$$
若 $Y\in M$ 是一个不在 $\Gamma$ 中的实数集，则
$$
                E\subseteq C_Y\subseteq M,\qquad \theta<\theta_Y .
 \tag{N2}
$$

**证明。** 所有旧的相对模型在这里都由同一参数逐层重建。$M$ 的每个单谓词相对模型有相同的实数，故普通 AD 由策略的实数编码下传。对 $M$ 中任意两个谓词可在 $M$ 运用 U1 的证明，这一步只用 $M$ 的 AD。

每个 $A\in\Gamma$ 都满足 $\theta_A<\theta$，因为真值表 $D_A$ 给出严格更大的单谓词模型。反之，若 $\theta_Z<\theta$，取旧 $A$ 使 $\theta_Z<\theta_A$。于是 $Z\in C_A$。这个 $C_A$ 是原来的模型，由 (S)，$Z\in\Gamma$。这证明了 (N1)，它只用序数 $\theta$ 作参数，分离在 $M$ 内进行。

若 $Y\notin\Gamma$，对每个 $A\in\Gamma$ 都有 $Y\notin C_A$。由 Wadge 比较，$A\le_W Y$。连续归约码是实数，因此 $A\in C_Y$。对 $C_Y$ 重做 (N1)，得到 $\Gamma\in C_Y$，继而 $E\subseteq C_Y$。

还须验证 (N2) 的严格不等号。对每个 $\alpha<\theta$，选旧 $A$ 使 $\alpha<\theta_A$。$C_A$ 中有实数上的预良序，其中某个实数的秩为 $\alpha$。将这个预良序编码为实数集，它在 $\Gamma$ 中，故也能连续归约到 $Y$。在 $C_Y$ 中，以一个连续函数码和一个实数为输入，若该函数把 $Y$ 拉回成预良序且指定实数的秩小于 $\theta$，就输出这个秩。其余情况输出零。旧预良序的秩不会改变，因为它的秩映射仍在 $C_Y$ 中。此规则满射到 $\theta$，故 $\theta<\theta_Y$。$\square$

这里不能只从每个 $\theta_A<\theta_Y$ 就断言上确界也严格较小。最后这次统一编码正是补足严格性的步骤。

## 2. 若 $E$ 满足 AD，它有哪两种形式

先记录两个不以 $E$ 的 AD 为前提的事实。

* **$E\models\mathrm{DC}$。** 设 $W\in E$ 有起点及处处有后继的关系。相对层的有限参数呈示给出 $E$ 内一个从 $\zeta\times\Gamma^{<\omega}\times B$ 到 $W$ 的满射，其中 $\zeta$ 为某个序数。每步先取能给出后继的最小序数，再在背景 $V$ 选择一组有效的其余参数。所得可数列的全部实数可交织为一个实数，全部 $\Gamma$ 参数可用可数标记并编码为一个 $\Gamma$ 集合，有限元组的长度也由实数记录。这些码都在 $E$ 中。按同一最小序数规则在 $E$ 内递归解出原链。这个论证没有要求所有序数可数列都在 $E$ 中。
* **每个 $A\in\Gamma$ 在 $E$ 中都是 Suslin 且余 Suslin。** 由[半尺度定理 S0](LAR_AD_PLUS_SEMISCALE.md)，两侧半尺度的比较关系可以放在 $\Gamma$ 中。可数标记并把它们整列放入 $E$。在 $E$ 内重建良序商的秩，用实数列绝对性和 DC 作树，详见[引理 B6](LAR_AD_PLUS_BASIS.md#6-只为单个-x-构造上方模型)。

**定理 N2。** 若 $E\models\mathrm{AD}$，则恰好出现下列一种情况。

1. $\mathcal P(B)^E=\Gamma$。此时 $\Theta^E=\theta$ 且 $E\models\mathrm{AD}_{\mathbb R}$。
2. $\mathcal P(B)^E\supsetneq\Gamma$。此时对任意 $X\in\mathcal P(B)^E\setminus\Gamma$ 都有 $E=C_X$、$\Theta^E>\theta$ 及 $E\models\neg\mathrm{AD}_{\mathbb R}$。

**证明。** 第一种情况下，$E$ 的每个实数集都是 Suslin。由 [Martin–Woodin 定理，见 Steel 定理 8.1](https://math.berkeley.edu/~steel/papers/dm.pdf#page=47)，得到实数着法决定性。$E$ 中任一实数满射所给的预良序比较关系编码在 $\Gamma$ 内，因而在某个 $C_A$ 内就能算出同一序型，得 $\Theta^E\le\theta$。反向由所有 $C_A\subseteq E$ 得到。

第二种情况下，取 $M=E$，对 $X$ 使用 (N2) 即得 $E=C_X$ 及严格界。由[主证明第 6.1 节的对角论证](LAR_AD_PLUS.md#61-完整的依赖选择与实数着法的障碍)，AD 和单谓词生成已排除实数着法决定性。$\square$

第二种情况下若还知道 $E\models\mathrm{AD}^+$，那么 $X$ 就是一个满足下式的实数集
$$
 C_X\models\mathrm{AD}^+,\qquad
 \Gamma\subseteq\{A\subseteq B:C_X\models
                 \text{“}A\text{ 是 Suslin 且余 Suslin”}\}.
 \tag{N3}
$$
在全局版，这与 [Yasuda 报告最后的第 3 问](https://www.uni-muenster.de/IVV5WS/WebHop/user/tyasuda/blueprint%204.pdf#page=20) 中的数学条件相同。本推导没有构造一个同时满足 $\mathrm{MM}^{++}$ 的模型，也没有将包含加强为相等，或断言存在最大 Suslin 基数。

## 3. 不增加实数时的精确限制

令 $g$ 为大小 $<\lambda$ 的地面力迫所加的泛型，假设 $B^{V[g]}=B$。写 $\Gamma'=\mathrm{UB}_\lambda^{V[g]}$。旧树在扩张中仍给出相同的投影，因为每个实数已在地面且截面树良基性绝对。由[小力迫保持性](LAR_AD_PLUS_GENERIC.md#2-保持性和量词顺序)有 $\Gamma\subseteq\Gamma'$。

**定理 N3。** 在上述条件下，Wadge 共尾性 (B) 等价于 $\Gamma'=\Gamma$。若它失败，则地面已经有
$$
                   E\models\mathrm{AD}^++\mathrm{DC}.
                   \tag{N4}
$$
而且对每个 $Y\in\Gamma'\setminus\Gamma$，在扩张中有 $E\subseteq C_Y$ 和 $\theta<\theta_Y$。故 $\mathcal P(B)^E\subseteq\Gamma'$。

**证明。** 如果每个新集合都可归约到某个旧集合，那份连续归约码就是旧实数。因此集合本身是地面的连续原像，已在 $\Gamma$。反向显然。

若有 $Y\in\Gamma'\setminus\Gamma$，给定旧 $A$，在扩张的 $C_{A\oplus Y}$ 中用 AD 比较。$Y$ 不可归约到旧 $A$ 或其补集，故 $A\le_W Y$。于是 $C_Y$ 包含每个旧 $A$。在扩张中用主定理于保持下来的 Woodin 余列和可测上界，得 $C_Y\models\mathrm{AD}^+$。由 N1 及[同实数下传](LAR_AD_PLUS_TRANSFER.md)，$E\subseteq C_Y$ 且 $E\models\mathrm{AD}^+$。$E$ 的参数是同一个旧集合 $\Gamma$ 和同一份 $B$，所以其各层与地面逐层相同。固定公式在这同一个类上的相对化真值也相同，故结论在地面成立。DC 已在第 2 节给出。最后在扩张中对 $C_Y$ 使用 (S) 即可。$\square$

几个推论如下。

* 若 $E$ 中有不决定的实数集，或 $E$ 中有实数良序，则**所有**不增加实数的相应大小力迫都满足 (B)。这里无需可数覆盖。
* 若 (B) 失败且 $\Gamma'\cap V=\Gamma$，则由 $\mathcal P(B)^E\subseteq\Gamma'$ 必为 N2 的第一种情况。地面满足 $\mathcal P(B)^E=\Gamma$、$E\models\mathrm{AD}_{\mathbb R}+\mathrm{AD}^++\mathrm{DC}$。这只涉及地面这一个模型。
* 若 (B) 失败且 $\mathcal P(B)^E\ne\Gamma$，则必有某个**旧**实数集原先不属于 $\Gamma$，却在扩张中属于 $\Gamma'$。地面已有 (N3) 的见证。即使没有 $E$ 内的额外集合，只要已知 $\Gamma'\cap V\supsetneq\Gamma$，取其中任一额外的旧 $X$，$C_X$ 在两边相同，包含 $E$，也给出地面 (N3) 的见证。

上述结论没有证明 $\Gamma'\cap V=\Gamma$ 总成立，也没有把某个单一扩张的陈述升级为 Sealing。后者还涉及所有后续扩张及初等映射，定义可参见 [Sargsyan–Trang](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/exact-consistency-strength-of-the-generic-absoluteness-for-the-universally-baire-sets/73F3D4EB8E179062E423BD48672F03D5)。

## 4. 旧谓词的新可数列

同样假设不增加实数。有如下精确等价
$$
     \operatorname{cf}^{V[g]}(\theta)>\omega
     \quad\Longleftrightarrow\quad
     (\Gamma^\omega)^{V[g]}=(\Gamma^\omega)^V .
     \tag{N5}
$$
右边两处 $\Gamma$ 都是**旧点类**。

若共尾性不可数，给定扩张中的旧集合列 $\langle A_n:n<\omega\rangle$。各个 $\theta_{A_n}$ 仍是旧值，有一个共同严格上界 $\theta_F<\theta$，$F\in\Gamma$。由 U1 和 Wadge 比较，每个 $A_n$ 都可连续归约到 $F$。在扩张中选择这可数列归约码并交织成一个实数。它已在地面，和 $F$ 一起重建整列。

反之，若扩张中 $\operatorname{cf}(\theta)=\omega$，可沿共尾列从旧点类选出 $\theta_{A_n}$ 共尾的一列 $A_n$。它不在地面，因为[地面有 $\operatorname{cf}(\theta)>\omega$](LAR_AD_PLUS_UNION.md#1-单谓词模型排成一条链)。这证明 (N5)。同一论证还说明，共尾性不可数时没有新增 $\theta$ 以下的序数可数列。先取一个旧的 $\theta_F$ 严格界住整列，再在地面取由实数到某个更大 $\theta_{D_F}$ 以下合适序数的满射，用一个实数记录全列的原像即可。

特别地，若地面 $\operatorname{cf}(\theta)=\omega_1$，不增加实数就保持 $\omega_1$，故也保持这一共尾性。任何这样的非 bounding 扩张必须在**旧点类的可数列完全不变**的同时，引入一个超出旧点类的集合。与[测度塔的规约](LAR_AD_PLUS_COVER.md#5-取消-cc-后剩下的精确问题)结合看，缺口在于一张旧超滤表的大小可能远大于实数集或旧点类，(N5) 没有给出所有这类表的可数覆盖。
