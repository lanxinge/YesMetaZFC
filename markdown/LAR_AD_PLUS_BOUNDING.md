# 探索 06　Wadge 共尾性、序数可定义实数与 uB-bounding

[主证明](LAR_AD_PLUS.md) · [单谓词模型的并](LAR_AD_PLUS_UNION.md) · [小力迫比较](LAR_AD_PLUS_GENERIC.md)

**问题来源。** Taichi Yasuda 在 2025 年的[报告第 16 至 20 页](https://www.uni-muenster.de/IVV5WS/WebHop/user/tyasuda/blueprint%204.pdf#page=20)提出，当 $\operatorname{cf}(\theta_{\mathrm{uB}})=\omega_1$ 时，是否每个保持 $\omega_1$ 上平稳集的力迫都是 uB-bounding。这里给出一个额外条件下的正面推导，并指出该条件无法从目前的论证中删掉。**没有把一般问题宣布为已解。**

## 1. 局部版和全局版

局部版仍以 $\Gamma=\mathrm{UB}_\lambda$、$\Gamma'=\mathrm{UB}_\lambda^{V[g]}$ 工作，要求 $|\mathbb P|<\lambda$，假设一列 Woodin 基数共尾于 $\lambda$ 且上方有一个可测基数。全局版改以真类多个 Woodin 为背景，$\Gamma=\Gamma^\infty$、$\Gamma'=(\Gamma^\infty)^{V[g]}$，允许任意集合力迫。

为什么后一个版本可从前者读取？在 $V$ 中，对每个非泛 Baire 实数集，取一个反例源空间所需的最小基数界。这些失败界只有集合多个，故有一个序数上界。$V[g]$ 中同样有这样的界。两边序数相同。在地面取一列 Woodin 基数，使首项高于两界及偏序大小，再在整列上方取可测基数。由小力迫保持性和定理 T，这一 $\lambda$ 在两边均已给出各自的全局点类。可以先固定足够大的秩界，或对一个给定扩张作上述选择。没有把全局点类的定义假设为泛型绝对。

写 $C_A=L(A,B)$，$\theta_A=\Theta^{C_A}$，$\theta=\sup_{A\in\Gamma}\theta_A$，类似定义 $\theta'$。$B$ 为地面实数，$B_g$ 为扩张实数。以下所说的 bounding 是
$$
 \forall Y\in\Gamma'\ \exists A\in\Gamma\quad Y\le_W A_g .
 \tag{B}
$$
也就是地面解释在新 Wadge 层次中共尾。由于旧集合对补集封闭，且正负比较博弈都决定，(B) 失败恰好表示存在新谓词严格高于所有旧解释。

全局版还可直接从经典的单谓词结果出发，无需先接受[共同壳](LAR_AD_PLUS_UNION.md)的全部新推导。所需的是单谓词 AD、点类对实参数连续原像及可数标记并封闭、在点类中可取真值表，以及 $C_A\to C'_{A_g}$ 有固定旧实数的初等映射。参见 [Goldberg–Hathaway，事实 2.17 和定理 2.18](https://arxiv.org/pdf/2505.01393#page=11)。使用这些输入时，第 2 节关于单个共同类映射的等式可以略去。

## 2. 等价的高度条件

由单谓词模型的严格比较和没有最大项，
$$
 \text{(B)}\quad\Longleftrightarrow\quad
 \sup_{A\in\Gamma}\theta'_{A_g}=\theta'.
 \tag{C}
$$

正向，连续归约给出相对模型包含，故新谓词的 $\Theta$ 均有旧解释的 $\Theta$ 作上界。反向，给定 $Y\in\Gamma'$，因 $\theta'_Y<\theta'$，可取 $A$ 使 $\theta'_Y<\theta'_{A_g}$。于是 $C'_Y\subsetneq C'_{A_g}$。Wadge 比较给出 $Y\le_W A_g$，否则 $A_g\in C'_Y$。事实上这一方向总能找到严格高于 $Y$ 的旧解释。

若再使用[共同映射 (U7)](LAR_AD_PLUS_UNION.md#5-对每一个指定模型同时初等)，则 $J(\theta_A)=\theta'_{A_g}$，故
$$
 \text{(B)}\quad\Longleftrightarrow\quad
 \sup J''\theta=J(\theta).
 \tag{C'}
$$
即问题等价于该映射在这个特定序数处连续。仅有逐模型初等性不能直接推出连续性。虽然 $\theta$ 在每个 $C_A$ 内正则，地面可能有一条短共尾列，但这样的列并不因此属于任何 $C_A$。

**共尾数的变化。** 若 (B) 成立且采用 (U7)，则
$$
            \operatorname{cf}^{V[g]}(\theta')
            =\operatorname{cf}^{V[g]}(\theta).
$$
这是严格递增的共尾映射 $J\upharpoonright\theta$ 的一般性质。一个方向把 $\theta$ 的共尾列取像。另一个方向对 $\theta'$ 的共尾列每项取其上方最小的原像指标。这两个共尾数都在**扩张**中计算。若地面共尾数是 $\omega_1$ 且力迫保持 $\omega_1$，则旧共尾列仍给出同一共尾数。反之，若在扩张中 $\operatorname{cf}(\theta)=\omega$，(B) 必失败，因为新点类对可数标记并封闭且没有最大单谓词模型。

一个检验例是用大小 $<\lambda$ 的坍缩使所有旧 $\Gamma$ 的成员变成一个可数族。确实 $|\Gamma|\le 2^{2^{\aleph_0}}<\lambda$。在扩张中将全部旧解释作可数标记并，再取其真值表，就得到严格高于全部旧解释的新集合。这个例子不保持 $\omega_1$，因此不回答原问题。

## 3. 一个只需单谓词映射的充分条件

固定一个地面实参数 $x$，定义
$$
 O_A(x)=B\cap\mathrm{OD}^{C_A}(x),\qquad
 O(x)=\bigcup_{A\in\Gamma}O_A(x).
$$
$\mathrm{OD}(x)$ 允许实参数 $x$ 和有限多个序数参数，**不**把 $A$ 额外列作定义常数。$O(x)$ 是在 $V$ 内形成的集合，并未预设 $O(x)\in\Gamma$。

### 3.1 三条事实

**每个 $O_A(x)$ 可数。** 在 $C_A$ 中，按最小的秩层、公式号及序数参数码给 $\mathrm{OD}(x)$ 中的实数良序。AD 下每个可良序实数集都可数。可直接用完美集博弈验证。第一方每轮给出当前串的两个不相容的严格延长，第二方选一个，第一方以极限落入目标集为胜。第一方胜策给出从 $2^\omega$ 到目标集的连续单射，这与目标可良序而全体实数不可良序矛盾。

故第二方有胜策。每个目标实数 $y$ 都有一个按该策略进行的有限位置，使当前串仍为 $y$ 的前缀，但不论给哪对延长，策略选中的那条都不再是 $y$ 的前缀。否则逐步取自然数码最小的合格延长对会得到一次违反胜策的完整对局。同一位置最多挡住一个这样的 $y$，因为两个不同实数可以用彼此不相容的延长同时送到第二方跟前。有限位置可数，故目标集可数。

**这些集合随模型包含而递增。** 假设 $C_A\subseteq C_F$。在 $C_F$ 内，对每个 $Y\subseteq B$ 都能形成 $L(Y,B)$，它与外部同一相对模型逐层一致。所有这样的子模型有相同实数，均满足 AD。由[引理 U1 的比较论证](LAR_AD_PLUS_UNION.md#1-单谓词模型排成一条链)，在 $C_F$ 内所有满足 $\Theta^{L(Y,B)}=\theta_A$ 的 $Y$ 给出同一个相对模型 $C_A$。至少存在一个，因为 $A$ 本身合格。故 $C_A$ 作为类在 $C_F$ 内可由序数 $\theta_A$ 指定。将给定定义相对化到这一类，得到 $O_A(x)\subseteq O_F(x)$。若用集合层上的唯一满足关系作 OD 定义，上述过程也可直接在这些集合层上进行。

**旧实数的定义性保持。** 对给定 $A$，初等映射 $C_A\to C'_{A_g}$ 固定 $x$ 和每个旧实数 $y$，故
$$
 y\in O_A(x)\quad\longleftrightarrow\quad y\in O'_{A_g}(x).
$$
实际上 $O_A(x)$ 在 $C_A$ 内有一个实数编码的可数枚举。嵌入固定这个枚举码，故 $O'_{A_g}(x)=O_A(x)$，不会在这个指定模型的 OD 实数中多出新实数。

### 3.2 条件定理

**定理 Q。** 如果有一个旧实数 $x$ 使 $O(x)$ 在地面不可数，那么地面 $\operatorname{cf}(\theta)=\omega_1$，且在第 1 节相应大小范围内，每个保持 $\omega_1$ 的力迫都满足 (B)。特别地，满足此前提时所有 SSP 力迫都满足相应的 bounding。

**证明。** 先看共尾性。$\Gamma$ 对可数标记并封闭且没有最大模型，故 $\operatorname{cf}(\theta)>\omega$。若 $\operatorname{cf}(\theta)>\omega_1$，从 $O(x)$ 中取 $\omega_1$ 个不同实数，并给每个取一个定义它的见证模型。其 $\Theta$ 有共同的严格上界 $\theta_F<\theta$。于是 $O_F(x)$ 包含这 $\omega_1$ 个实数，违背可数性。因此 $\operatorname{cf}(\theta)=\omega_1$。

再设力迫保持 $\omega_1$，但 (B) 失败。由 (C)，可在扩张中取单个 $Y\in\Gamma'$，使对所有旧 $A$ 都有 $C'_{A_g}\subsetneq C'_Y$。于是
$$
 O(x)=\bigcup_{A\in\Gamma}O'_{A_g}(x)\ \subseteq\ O'_Y(x).
$$
右侧在扩张中仍是可数集，左侧含有一条旧的 $\omega_1$ 长单射的值域。这与保持 $\omega_1$ 矛盾。$\square$

**更弱的障碍。** 如有保持 $\omega_1$ 的反例，则对每个地面实参数 $x$，$O(x)$ 在地面可数，且存在某个 $A_x\in\Gamma$ 使得
$$
 O(x)=O_{A_x}(x).
$$
第二步只需在地面把可数个见证的标记并作为共同参数。因而反例必须对每个实参数同时越过这种逐点稳定化。没有从这里得到一个对所有 $x$ 都合适的共同 $A_x$。

### 3.3 与原问题的距离

在有真类多个 Woodin 时，若每个实数都在某个 $C_A$ 中为 OD，则 $O(\varnothing)$ 包含全部实数，这里以空参数表示不带实参数的版本。定理 Q 适用，且可数集合沿 $\omega_1$ 长共尾列取并，得到 CH。关于这个覆盖前提与 Ultimate-$L$ 公理的关系，见 [Goldberg–Hathaway，引理 9.4](https://arxiv.org/pdf/2505.01393#page=33)。本论证本身不需要采用该公理。

但若 $L(\Gamma,B)$ 与背景有相同实数，满足 AD，且其全部实数集就是 $\Gamma$，则对每个 $x$，所有 $O_A(x)$ 都包含在 $L(\Gamma,B)$ 的 $\mathrm{OD}(x)$ 实数中。理由仍是该包络内部可使用 $\theta_A$ 唯一指定 $C_A$。从而 $O(x)$ 可数。**定理 Q 的条件在这种情形下恰好失效。** 因此不能以它替代单纯的共尾性假设，也不能据此宣布所有 SSP 都是 uB-bounding。

## 4. 其余两类判据

* [可数覆盖与测度塔](LAR_AD_PLUS_COVER.md)给出一个不使用 $O(x)$ 的充分条件。如果所有新的可数序数集都有旧的可数覆盖，则每个新谓词都可非扩张地归约到某个旧解释。特别地，proper 力迫满足该结论，不需把 $\operatorname{cf}(\theta)$ 预先定为 $\omega_1$。
* [同实数包络](LAR_AD_PLUS_ENVELOPE.md)处理不增加实数的情形。此时 (B) 等价于 $\Gamma'=\Gamma$。若它失败，则地面已满足 $L(\Gamma,B)\models\mathrm{AD}^++\mathrm{DC}$，且每个新的 $\theta_Y$ 都严格超过 $\theta$，还受到[旧序数函数的不动点限制](LAR_AD_PLUS_FIXED.md)。仅仅不增加实数不能保证所有拓扑测试的第一纲见证都可下传。

此外，[较大字母表上的判据 P2](LAR_AD_PLUS_COVER.md#7-用较大字母表限制可能的反例)表明，若 $\omega_1$ 保持且偏序大小至多为 $\aleph_2$，则任何反例都要求在 $\omega_1^\omega$ 上相应点类的地面 Wadge 共尾数恰为 $\aleph_2$。它没有从实数点类的共尾数推断出这个条件成立或失败。[同文第 8 节](LAR_AD_PLUS_COVER.md#8-判定某种大小的力迫能否破坏共尾性)另外计算了允许任意集合力迫时的最小反例大小限制。

可数覆盖与不增加实数这两种假设应分别检验。可数覆盖允许新增实数，而不增加实数的力迫可能改变某些较大序数的共尾性。

在相反的一端，若力迫把地面 $\Gamma$ 的某个 Wadge 共尾族变成可数族，则 (B) 失败。取其解释的可数标记并，再取真值表，得到严格在全部旧解释以上的实数集。这里旧的连续归约在扩张中保持，见[小力迫比较稿第 4.3 节](LAR_AD_PLUS_GENERIC.md#43-并映射及其实数集作用)。
