# 在一个地模型内模型中同时保留可数多个低处 Woodin 基数

设 $\delta$ 在 $V$ 可拓，$D=D^*_\delta$ 为完整派生模型，$K=\mathrm{HOD}^D=L[Z]$，$\lambda=(\omega_2)^D$。以下把两个此前分开取得的条件放在同一模型里：在 $\delta$ 以下确实加入 Woodin 基数，并在 $\delta$ 以上提供一条指定的双射。所有最终参数均在原 $V$ 中取得。

**定理。** 给定 $\xi,\eta<\delta$ 及 $\delta\le\rho<\lambda$，存在 $\beta<\delta$ 和 $X\in V$、$X\subseteq\beta$，使得

1. $K[X]$ 与 $K$ 有相同的 $\mathcal P(\xi)$，也有相同的实数。
2. $K[X]$ 内存在一条严格递增的 $\omega$-序列，其每一项都在 $(\eta,\delta)$ 内且都是该模型的 Woodin 基数。
3. $L[X]$ 内已经有 $\delta\leftrightarrow\rho$ 的双射。

可预先提高 $\xi$ 到至少 $\omega$，从而第一项包含实数断言。尤其能够确实坍塌 $(\delta^+)^K$，同时使新内模型具有原 $K$ 在 $\delta$ 以下所缺的无穷多个 Woodin 基数。定理的输出随 $\xi,\eta,\rho$ 而变。它的 Woodin 序列在原宇宙中有界于 $\delta$。

## 从一个已提供双射的有界参数开始

地模型的参数压缩定理给 $B\subseteq\gamma<\delta$，使 $L[B]$ 有所需双射，且 $K[B]$ 保 $\mathcal P^K(\xi)$。在 $D$ 中把 $Z,B$ 合为一个序数集参数 $S$。由带参数的 HOD 定理，$\mathrm{HOD}^D_S=K[B]=L[S]$，且对每个实数 $y$，$\mathrm{HOD}^D_{S,y}=L[S,y]$。此处 $B$ 在 $\delta$ 以下，$Z$ 可以无界于 $\Theta^D$。[地面双射与有界参数压缩](ULTIMATE_L_ROWS.md) · [Chan–Jackson–Trang，推论 1.4、1.6](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=3)

在 $D$ 记 $d(y)=\{z:L[S,z]=L[S,y]\}$，称为 $y$ 的 $S$-度。$d(y)$ 是可数实数集：它包含于 $L[S,y]$ 的全体实数，后者可在 $D$ 良序，由 AD 在 $D$ 可数。写 $d(y)\ge_S c$ 表示 $c\in L[S,y]$，其中 $c$ 是实数。任意可数多个实数有共同上界，可将一份枚举联结成一个实数。

给有限的这些度所成的参数 $p$，Koellner–Woodin 定理 5.43 给一整个 $S$-锥的 $y$，在

$$
       H(p,d(y))=\mathrm{HOD}^{D}_{S,p,d(y)}
$$

中，$\zeta=(\omega_2)^{\mathrm{HOD}^{D}_{S,p,y}}$ 是 Woodin 基数。度的定义不随有限历史 $p$ 改变。定理在其书第 6 节正按这种形式逐次使用。该 $\zeta<\omega_1^D=\delta$：在 AD 背景中每个 ZFC 内模型都以 $\omega_1^D$ 为强不可达基数，原文亦给出此论证。要求 $y$ 高到能读出先前任意指定的小于 $\delta$ 的序数的可数良序码（可编进一个锥基），就使 $\zeta$ 超过它。这一步产生的是真正的秩局部 Woodin 性。[Koellner–Woodin，定理 5.43、引理 6.16 及其后有限次构造](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=171)

## 可数多个度在极限处保留什么

在 $D$ 中考虑有限 $S$-度列组成的树。一棵从空根开始的树满足如下条件：对每个树中节点 $p$，其直接后继度的集合含有一个 $S$-锥。称一个无限度列集为大，若它包含这样一棵树的所有无限分支。以 $S$ 为参数，这是一个可定义的可数完备超滤。

**证明。** 两棵或可数多棵树相交仍有相同的后继性质：在每个共同节点把可数多个锥基用一份实数编码。树总有无限分支，使用 $D$ 的 DC 即可。对任意无限度列集 $A$，双方玩长度 $\omega^2$ 的自然数游戏。第 $n$ 个 $\omega$ 块把双方轮流下的数交错编码为 $r_n$，按 $\langle d(r_n):n<\omega\rangle\in A$ 判胜。$D\models\mathrm{AD}_{\mathbb R}$，Blass 定理给这个长游戏的获胜策略。[Blass，《Equivalence of two strong forms of determinacy》](https://doi.org/10.1090/S0002-9939-1975-0373903-X)

固定获胜策略 $\sigma$ 与一个有限度前缀。其可能的完整实数历史只有可数多个；策略在任一这样的历史之后、仅用于下一个 $\omega$ 块的截面，都可编码成一个实数。允许的后继定义为所有其 $L[S,y]$ 包含这些截面码的度。它们含一个锥，此定义同时适用于全部节点。若一条分支依此取后继，为每一块取所指定度的代表实数 $y$，让另一方用自己的轮次抄写 $y$，获胜方按截面策略使用其轮次。该块总实码在 $L[S,y]$ 内，且能还原 $y$，因而它的度正是指定的度。按 DC 逐块完成，就把该分支实现为遵守 $\sigma$ 的一盘棋。所有这些分支的颜色相同，遂得超滤性。证明只需要各节点含有一个锥。∎

**保护给定的幂集。** 给一个有限前缀 $p$ 和 $\nu<\delta$。对于一条尾列 $v$，在所有由 $S,p,v$ 和序数定义而不属于 $H(p)=\mathrm{HOD}^D_{S,p}$ 的 $\nu$-子集中，取定义码最小者；没有就取空集。用上述超滤逐个决定各成员位，所得多数值由 $S,p$ 和序数定义，故属于 $H(p)$。$\nu$ 在 $D$ 中可数，可数完备性使全部位同时成立。由选择第一个新子集的规则，便有一棵从此前缀开始的树，使其每条无限尾列 $v$ 都满足

$$
    \mathcal P(\nu)\cap\mathrm{HOD}^D_{S,p,v}
                     =\mathcal P(\nu)\cap H(p).
    \tag{1}
$$

例如在空前缀取 $\nu=\xi$ 保护初始的幂集，在第 $n$ 个 Woodin 出现时取 $\nu=\zeta_n$ 保护它的见证与测试。旧模型和新模型若有相同的 $\mathcal P(\zeta_n)$，则对旧模型的这一个不可达基数，它们有同一 $V_{\zeta_n}$ 及其幂集。可用旧模型长 $\zeta_n$ 的秩段枚举和绝对序数配对编码。旧扩张子及新模型可能提出的函数测试于是均能回到旧秩段，Woodin 性继续成立。[Koellner–Woodin，第 6 节的幂集保护论证](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=172)

## 保证整列的序数资料已经在地面

任意选取各步的见证会在极限产生额外实数。以下在原 $V$ 对 $\mathbb P=\mathrm{Coll}(\omega,{<}\delta)$ 的**名字**作 $\omega$ 步递归。固定标准有限部分函数表示。它的各因子允许对自然数输入作同一个有限置换；这些置换都在 $L$ 中，保持每个初段和每个指定因子，并形成弱齐作用。给两个有限条件，总能把第一个的自然数坐标移离第二个。

用顶条件强迫成立的名字先选空前缀处保护 $\xi$ 的树。到了第 $n$ 步，前缀已有名字，已经承担的保护树只有有限多棵。取它们当前后继的交，再要求下一度满足定理 5.43，并使下一 $\zeta_n$ 严格高于 $\eta$ 和先前的 $\zeta_i$。该交含一个锥。由强迫最大原理选此步锥基的一个实名 $\dot c_n$。取好名字后它的支撑有界于 $\alpha_n<\delta$。这些选取可以在地面包含相关名字的同一个充分高集合秩段中完成；高秩的树名字只供递归使用。

用地面有界序数集 $A_n$ 编码这个实名、初段偏序与名字求值所需的指定元素。初段泛型 $g_n=G\restriction\alpha_n$ 是该偏序的子集。再取更大但小于 $\delta$ 的独立坍塌因子 $f_n$，把偏序及 $A_n$ 的载体坍为可数。在 $L[S,A_n][g_n,f_n]$ 中，$A_n,g_n,f_n$ 的实际值由此可用同一个实数编码。把解出的 $c_n$ 与该实码联结，取得 $y_n$ 使

$$
             L[S,y_n]=L[S,A_n][g_n,f_n],\qquad c_n\le_T y_n .
             \tag{2}
$$

右边包含选用的实码，反过来该码会解出 $A_n,g_n,f_n$，故等式两向都成立。实数 $y_n$ 在有界坍塌扩张中，因而也在 $D$。用 $d_n=d(y_n)$ 延伸分支，并选此时保护 $\mathcal P(\zeta_n)$ 的下一棵尾树的名字。这样既留在先前全部保护树上，又产生一个新的 Woodin。

式 (2) 使 $d_n$ 的名字在上述同一群作用下按强迫等值保持。事实上右侧的地面参数固定，置换属于 $L[S,A_n]$，故置换后的两个泛型产生完全相同的扩张。$d_n$ 可直接由右侧模型按“生成此模型的所有实数”定义。这个结论对所有 $n$ 同时成立，因为 $A_n$、初段和因子都是在 $V$ 的名字递归中事先选定的。于是整条度列 $\vec d$ 的名字也不变，即使其中用于选锥的树未必不变。

令 $H=\mathrm{HOD}^{D}_{S,\vec d}$。这里整条度列只用作**一个定义参数**，各度内的代表实数没有逐个作为参数加入。对 $H$ 中任一序数集，其定义只需 $D,S,\vec d$ 与序数。这些资料在该弱齐群下不变，故该序数集的每一位都由顶条件决定，在 $V$ 中已能收集它。给任意 $H$-集合用 $H$ 中的序数关系码再作坍塌，可得 $H\subseteq V$，且从上述地面名字可定义此类。它是 ZFC 内模型，含 $L[S]$。由 (1)，它保 $\mathcal P^{L[S]}(\xi)=\mathcal P^K(\xi)$，每个 $\zeta_n$ 都在 $H$ 中为 Woodin 基数。序列 $\langle\zeta_n:n<\omega\rangle$ 由 $S,\vec d$ 及度定义中的内部第二不可数基数统一读出，其成员为序数，故整列属于 $H$。

最后，$\delta$ 在 $V$ 强不可达，上述可数个序数在 $V$ 中有共同界小于 $\delta$。在 $H$ 中取一个低于 $\delta$ 的完整秩段，容纳 $B$、整列及所有 $V_{\zeta_n+\omega}^H$。它在 $H$ 中可以良序，在原 $V$ 的势小于 $\delta$，所以可在 $H$ 用承载于某个 $\beta<\delta$ 的带根关系 $X$ 编码，并在码中标记 $B$ 和该列。于是 $K[X]\subseteq H$ 且还原全部相关秩段与序列，故仍保留每个 Woodin。$L[X]$ 含 $B$，也含原先 $L[B]$ 的双射。这证明了三项同时成立。∎

原文第 6 节用度的 Prikry 强迫处理仅假设 AD 时的可数叠加。这里已有完整派生模型的 $\mathrm{AD}_{\mathbb R}$，因此采用 $\omega^2$ 块游戏取得整条尾列的保护，并按式 (2) 降回给定的地面。要达到 10.5 仍需要在 $\delta$ 下无界的 Woodin 基数、整个端点的枚举及各高度的逼近覆盖。可数叠加没有提供这些结论。[原文的无限叠加与泛型保护引理 6.19](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=175) · [全高见证的单高度判据](ULTIMATE_L_LOCAL.md)

## 预定长度、支撑大小和两份输出能否合并

上述 $\omega$ 可以换成原宇宙中预先给出的任意 $\alpha<\delta$。$\alpha$ 在派生模型中可数，Martin–Woodin 的固定可数长度定理使 $\omega\cdot\alpha$ 的整数游戏确定。同步实现多份策略时，每份策略只保留其实际下出的那条历史；即使历史长度为无限序数，用到的下一块策略截面仍可由一个实数同时编码。由此每个旧 Woodin 都得到持续到整段 $\alpha$ 终点的保护策略。地面名字的总支撑仍有界于正则的 $\delta$。[任意指定长度的完整证明，比较记录第 10 节](ULTIMATE_L_COMPARISON.md) · [Neeman 述固定可数长度决定性](https://www.math.ucla.edu/~ineeman/int.pdf#page=1)

有界于 $\delta$ 的参数在此还有一个上限。若 $X\subseteq\beta<\delta$ 是地面序数集，且 $K[X]$ 认为 $\mu<\delta$ 可测，则 $|\beta|^{K[X]}\ge\mu$。否则在 $D$ 中取 $K[X]$ 上的 $\mathrm{Coll}(\omega,\beta)$ 泛型：$\beta$ 在 $D$ 可数，把偏序用实数枚举后，地模型的稠密子集族是 $D$ 内一个可良序的实数集，亦可数，故能逐个遇到。扩张可表为 $K[y]$，其中单个实数 $y$ 编码 $\beta,X$ 及泛型枚举。由小强迫，$\mu$ 在此处仍可测。然而 $K[y]=\mathrm{HOD}^D_y$，它的内在可数完备测度在 $D$ 有可数完备真滤子延拓；$\mu$ 在 $D$ 可数，枚举所有单点的补集就得矛盾。因此每个固定有界参数所能实现的低处可测基数都在 $\delta$ 以下有界，Woodin 基数亦然。[Goldberg–Sargsyan，定理 2.9](https://arxiv.org/html/2610.19088v1#S2) · [Chan–Jackson–Trang，推论 1.4](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=2)

甚至为同一组输入 $(\xi,\eta,\rho,\alpha)$ 得到的输出也不必两两相容。设 $r\in\mathbb R^V\setminus Q$。用共尾列的交错编码取两个有界地面参数 $B_0,B_1$，使它们分别保持指定的 $\mathcal P^K(\max(\xi,\omega))$，而 $r\in L[B_0,B_1]$。分别以 $B_i$ 为保护参数运行端点以下的双射构造，把 $B_i$ 和相应双射的次序码一起压成新的有界参数，再分别运行本节的 Woodin 序列构造。最终 $X_i$ 各自满足三项要求，且 $B_i\in L[X_i]$。任何同时包含 $K[X_0]$ 和 $K[X_1]$ 的传递 ZFC 模型都可读回指定的 $r$。这给出了把所有局部好解直接汇总时的具体失败见证。[双参数交错编码与相对压缩](ULTIMATE_L_ROWS.md)

## 地面闭无界集上的首个可测基数

**定理。** 设 $V$ 有超紧基数 $\delta$ 及真类多个 Woodin 基数，令 $D=D^*_\delta$、$K=\mathrm{HOD}^D=L[Z]$。在 $V$ 中有一个 $\delta$ 上的闭无界集，使其中每个 $\gamma$ 都对应一个含整个 $K$ 的地面传递 ZFC 内模型 $P_\gamma$，满足

$$
       V_\gamma^{P_\gamma}=V_\gamma^K,\qquad
       P_\gamma\models\text{“}\gamma\text{ 是首个可测基数”}.
$$

特别地，$\mathbb R^{P_\gamma}=\mathbb R^K$。$K$ 的首个可测基数是 $\delta$，所以每个 $P_\gamma$ 都严格扩张 $K$。可取 $\mathop{\mathrm{cf}}\nolimits^V(\gamma)=\omega$，也可取在 $V$ 可测的 $\gamma$。各模型取决于所指定的 $\gamma$。[派生 HOD 的首个可测基数](ULTIMATE_L_SEALING.md#两个能排除该类作为终极模型的检验) · [Woodin，定理 6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4)

**一条有地面序数读数的度链。** 本节在式 (1) 中取 $S=Z$、空前缀。令 $W=V[G]$，其中 $G\subseteq\mathrm{Coll}(\omega,{<}\delta)$。在 $V$ 对 $\xi<\delta$ 递归选有界于 $\delta$ 的序数集 $A_\xi$，用带标记的良基关系编码 $V_{\xi+\omega}^V$ 及此前的 $\langle A_\zeta,\eta_\zeta:\zeta<\xi\rangle$。再取无穷地面基数 $\eta_\xi<\delta$，严格超过该码的载体、$\xi$ 及此前的 $\eta_\zeta,f(\zeta)$，置

$$
                 f(\xi)=(\eta_\xi^+)^{K[A_\xi]}.
$$

这些选择均可在 $\delta$ 以下作出，因为 $\delta$ 在 $V$ 强不可达，且 $f(\xi)\le(\eta_\xi^+)^V<\delta$。$f\in V$ 严格递增且共尾于 $\delta$。在 $W$ 令 $g_\xi=G\restriction(\eta_\xi+1)$ 并考虑 $K[A_\xi][g_\xi]$。标准坍塌的有限条件在 $K[A_\xi]$ 与 $V$ 一致。这个初段含把 $\eta_\xi$ 坍为可数的因子，在 $K[A_\xi]$ 大小为 $\eta_\xi$，故

$$
        K[A_\xi][g_\xi]=L[Z,y_\xi],\qquad
        \omega_1^{L[Z,y_\xi]}=f(\xi).
$$

第一式中 $y_\xi$ 可取为实码。用泛型给出的 $\omega$ 到 $\eta_\xi$ 的满射，把载体上的良序、$A_\xi$ 和初段滤子一同拉回到自然数，反向由良基坍塌恢复全部资料。写 $d_\xi=d(y_\xi)$。上述模型按包含递增。每个 $W$-实数都有一个有界初段上的 nice 名字，名字属于某个 $V_\beta^V$、$\beta<\delta$。因而所有充分晚的 $L[Z,y_\xi]$ 都含该实数。度链遂最终进入每一个 $Z$-锥。

**同时控制每条尾列。** 在 $W$ 对每个 $\nu<\delta$ 选择 $D$ 中见证式 (1) 的锥树 $T_\nu$。给定 $\nu$ 和有限指标列，若对应度前缀是树中节点，所有充分晚的 $d_\xi$ 都是允许后继。在 $W$ 对这个最小后继阈值函数取闭包点，得到 $\delta=\omega_1^W$ 上的 club $C_\nu$。同时使其中各点都超过根的阈值。于是 $C_\nu$ 中任一严格递增的 $\omega$-列给出 $T_\nu$ 的分支。分支也在 $D$ 中，因为实数代表的可数列可合为一个实数，而 $D$ 有 $W$ 的全部实数。

对角交 $\{\alpha<\delta:\forall\nu<\alpha\ (\alpha\in C_\nu)\}$ 在 $W$ 含一个 club。还可要求 club 上每个点在 $K$ 强不可达。为此在 $D$ 用 $\delta=\omega_1^D$ 的正规 club 测度。其在 $K$ 上的迹属于 $K$ 且在其中是正规测度，所以集中于 $K$-强不可达基数。按原测度的定义，这些基数的集合含有 $D$ 的一个 club，在 $W$ 中仍闭且无界。将两 club 及 $f$ 的闭包点集相交，由坍塌的 $\delta$-链条件取其地面子 club $E$。此后 $\gamma\in\lim(E)$ 在 $K$ 强不可达，且 $f[\gamma]\subseteq\gamma$ 并在其中共尾。[Koellner–Woodin，定理 2.13、推论 2.14](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=28) · [地面子 club 的证明](ULTIMATE_L_ROWS.md#把选择带回地模型)

固定 $\gamma\in\lim(E)$，令 $I=f[E\cap\gamma]\in V$。在 $W$ 中 $\gamma<\omega_1^W$ 可数。给 $I$ 中任一严格递增且共尾于 $\gamma$ 的 $\omega$-列 $u$，唯一写作 $u(n)=f(\xi_n)$。因 $f$ 递增且将 $\gamma$ 映入自身，$\xi_n$ 也共尾于 $\gamma$。给 $\nu<\gamma$，取 $n$ 使 $\nu<\xi_n$。对 $k\ge n$，对角交给 $\xi_k\in C_\nu$，相应尾度列属于 $[T_\nu]$。从每个度以 $\omega_1^{L[Z,y]}$ 读出 $u(k)$。前面只有有限个序数，均可作为序数参数。于是 $K[u]$ 内的每个 $\nu$-子集在 $D$ 中均可从这条尾度列和序数定义。式 (1) 给

$$
        \mathcal P^{K[u]}(\nu)=\mathcal P^K(\nu)
              \quad(\nu<\gamma),\qquad V_\gamma^{K[u]}=V_\gamma^K .
$$

最后的秩等式按秩归纳。$\gamma$ 在 $K$ 强不可达，故每个 $V_\beta^K$、$\beta<\gamma$，都能在 $K$ 以某个 $\nu<\gamma$ 枚举，其子集可用刚已固定的幂集编码。

**尾滤子如何测量所得内模型的全部子集。** 在原 $V$ 定义

$$
       F_I=\{a\in\mathcal P^V(\gamma): I\setminus a
                          \text{ 在 }\gamma\text{ 中有界}\},\qquad
       P_\gamma=L[Z,F_I] .
$$

这里 $F_I$ 用作相对构造的谓词。以下同时证明每一构造层属于每个 $K[u]$，并且该层每个 $\gamma$ 的子集 $b$ 在 $I$ 的某条尾部上保持常值，即 $I\setminus b$ 或 $I\cap b$ 有界。对每个 $u$，在 $K[u]$ 从头递归构造同一层级，用可定义的判定

$$
                 a\subseteq\gamma\ \land\ \exists m<\omega\
                         \forall n\ge m\ (u(n)\in a)
$$

替代谓词 $F_I$。若前一层的子集全已在 $I$ 上最终常值，每个共尾 $u$ 的这项判定都与 $F_I$ 一致，下一层的定义子集便完全相同。在极限阶段，各个 $K[u]$ 都按这同一条尾判定在内部递归重算此前的整段，再取并。因此极限层本身也属于 $K[u]$。

只需证明新层的最终常值性。若某个 $b$ 把 $I$ 分为两个共尾部分，在 $W$ 取 $r\in 2^\omega\setminus K$，此实数存在，因为 $D$ 中可良序的 $K$-实数集可数。在两部分中交替按 $r$ 的位选点，同时越过预设的 $\gamma$ 的可数共尾列，取得严格递增共尾的 $u$ 使 $u(n)\in b\iff n\in r$。该层已经由每个 $K[u]$ 正确重算，故 $b\in K[u]$，从 $b,u$ 读回 $r$ 与秩等式矛盾。归纳完成。于是

$$
         K\subseteq P_\gamma\subseteq\bigcap_u K[u],\qquad
         V_\gamma^{P_\gamma}=V_\gamma^K .
$$

在足够高的相对构造层对 $\mathcal P^{P_\gamma}(\gamma)$ 用 $F_I$ 作分离，得到内部集合 $U_I=F_I\cap\mathcal P^{P_\gamma}(\gamma)$。刚证的最终常值性使 $U_I$ 判定每个内部子集，故它是包含所有尾部的非主超滤。[Martin，相对构造与测度谓词，引理 3.5.1](https://www.math.ucla.edu/~dam/220c.1.15s/thebook.pdf#page=178)

给 $P_\gamma$ 内任一 $h:\gamma\to\tau$，其中 $0<\tau<\gamma$。若 $h$ 在 $I$ 上不最终常值，在 $W$ 构造一棵二分树。对每个已选的有限递增点列，越过其末点及一条固定共尾列的下一项，再选两个 $I$ 点，使 $h$ 在这两点的值不同。沿每个二进制实数读出一条共尾列 $u$。相应的 $\langle h(u(n)):n<\omega\rangle$ 在 $K[u]$ 中属于 $V_\gamma^{K[u]}=V_\gamma^K$，而不同分支给出不同序列。这会把 $W$ 的全部二进制实数注入 $({}^\omega\tau)^K$。因 $\delta$ 在 $K$ 强不可达，该集合在 $K$ 的势小于 $\delta$，在 $W$ 至多可数，矛盾。

因此每个上述内部分划都有一块属于 $U_I$，即 $U_I$ 在 $P_\gamma$ 中 $\gamma$-完备。所有有界集均为零集，故 $\gamma$ 在其中是正则不可数基数，并由 $U_I$ 见证可测。对 $\alpha<\gamma$，可测性的见证及其测试全在共同的 $V_\gamma$ 中，所以 $\gamma$ 是 $P_\gamma$ 的首个可测基数。整个主构造在地面形成，$\gamma$ 在地面可数共尾时同样成立。∎

**在地面可测点的两种表示。** 若 $\gamma\in\lim(E)$ 还在 $V$ 可测，取 $\gamma$ 上任一地面正规测度 $U$，令 $F=f_*U$，即 $a\in F\iff\{\xi<\gamma:f(\xi)\in a\}\in U$。由于 $E\cap\gamma$ 是地面 club，任何在 $I$ 上最终常值的子集，均由 $F$ 与 $F_I$ 作相同判断。上面的逐层归纳于是给出 $L[Z,F]=P_\gamma$，与 $U$ 的选择无关。也可在 $W$ 中从限定 $E\cap\gamma$ 的条件出发，取真正 $V$-Prikry 泛型的 $\langle\xi_n:n<\omega\rangle$，地面稠密集族大小至多 $2^{2^\gamma}<\delta$，在 $W$ 已可数。对于 $u(n)=f(\xi_n)$，每个地面 $a\subseteq\gamma$ 都满足 $a\in F\iff u$ 最终落在 $a$ 中。这条辅助泛型仅用来读出原已在 $V$ 的谓词。

这些地面可测点对 $\delta$ 的一只地面正规测度成测度一。取 $\delta$ 的超紧嵌入 $j:V\to M$，使 $M^{2^\delta}\subseteq M$。$M$ 含 $\delta$ 上的一只地面正规测度，故 $M$ 认为 $\delta$ 可测。种子 $\delta$ 导出的地面正规测度因此同时包含 $\lim(E)$ 和 $V$-可测基数的集合。

**模型与内部测度的选择独立性。** 若 $J\subseteq I$ 是地面共尾子集，$P_\gamma$ 中每个 $\gamma$-子集在 $I$ 和 $J$ 上有相同的最终值。按构造层归纳即得 $L[Z,F_J]=L[Z,F_I]$，两者内部的测度也相等。固定 $I$ 后，若 $K=L[Z_0]=L[Z_1]$，令 $P_i=L[Z_i,F_I]$。在 $P_0$ 中已有 $Z_1$ 和内部测度 $F_I\cap P_0$，用二者重算相对构造，每层的谓词查询均与 $F_I$ 一致，给出 $P_1\subseteq P_0$。交换下标即得等号及相同的测度。

给两套地面链 $f_0,f_1$，对每棵 $T_\nu$ 及每个带 $0,1$ 标记的有限指标历史，同时取两条链进入允许后继的阈值。按上文对角交与 $\delta$-链条件，取得共同的地面 club $E$，再与原两 club 及两函数的闭包点相交。固定 $\gamma\in\lim(E)$，令 $I=f_0[E\cap\gamma]\cup f_1[E\cap\gamma]$。每次从严格更大的指标 $\xi_n$ 任取 $f_{i_n}(\xi_n)$，两链阈值仍给同一条尾列保护。若二色在 $I$ 的每条尾部均出现，前述编码及二分树的每次选点都能使用严格更大的指标，因为各自有界的指标只给出有界的值。于是混合 $I$ 的尾滤子在相对构造中同样测量全部子集。分别薄化到两侧可知，两套选择给出的 $(P_\gamma,U_I)$ 在该地面 club 的所有极限点逐点相等。
