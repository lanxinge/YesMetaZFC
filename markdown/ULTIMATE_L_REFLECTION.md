# Ultimate \(L\) 的反射模型能拼出什么

**纸面结论。** 在有真类 Woodin 基数的 ZFC 宇宙内，把所有普遍 Baire 实集 \(A\) 对应的 \(\mathrm{HOD}^{L(A,\mathbb R)}\) 按包含取并，会在一个明确的序数上失去幂集。在满足 \(V=\mathrm{Ultimate}\text{-}L\) 的宇宙内部，第一次失效恰在 \(\omega\)。同一并集却逐个包含所有遗传可数对象。下面给出幂集何时存在的充要条件，并计算局部模型能容纳的实数个数。

## 研究对象及原文

固定背景 \(V\models\mathrm{ZFC}\)。令 \(\mathbb R=\omega^\omega\)，用固定的有效编码辨认有限积、\(\omega\times\mathbb R\) 和实数。记 \(\Gamma^\infty\) 为 \(V\) 的所有普遍 Baire 实集。对 \(A\in\Gamma^\infty\) 写

\[
D_A=L(A,\mathbb R),\qquad H_A=\mathrm{HOD}^{D_A},\qquad
\Gamma_A=\mathcal P(\mathbb R)^{D_A},\qquad \theta_A=\Theta^{D_A}.
\]

\(\Theta\) 是所有可由实数满射到达的序数的上确界。\(A\) 是 \(D_A\) 的一个元素。计算 \(H_A\) 时使用纯成员语言。

Woodin 2017 年的定义 7.14 要求有真类 Woodin 基数，并要求每个真 \(\Sigma_2\) 无参数句子在某个 \(H_A\) 成立。引理 7.15 允许在**整个反射条件**中改用 \(H_A\cap V_{\theta_A}\)。2026 年定义 9.1 写成秩段见证的形式。对任意句子 \(\varphi\)，如有 \(\eta\) 使 \(V_\eta\models\varphi\)，则某个 \(H_A\) 内部也有这种秩段，见证序数可随模型改变。2026 年猜想 10.5 还要求从可延展基数 \(\delta\) 构造满足该公理的 ZFC 内模型，且对背景宇宙满足 \(\delta\)-逼近、覆盖和泛性。下面研究这些局部见证的拼接。[Woodin 2017，§7](https://doi.org/10.1017/bsl.2016.34) · [Woodin 2026，定义 9.1](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=79) · [猜想 10.5](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=85)

## 各级的次序与严格增长

以下假设 \(V\) 有真类 Woodin 基数。此时 \(D_A\models\mathrm{AD}^+\)，\(\Gamma_A\subseteq\Gamma^\infty\)。每个普遍 Baire 实集都有一个尺度，其各范数的比较关系也是普遍 Baire 实集。[Woodin 2026，定理 6.15](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=27)

**层次比较。** Woodin 给出了 \(D_A\subseteq D_B\iff\theta_A\le\theta_B\) 及 \(H_A\subseteq\mathrm{HOD}^V\)。这里也需要比较不同级的 \(H_A\)，并追踪新出现的集合。[Woodin 2018，IMS 讲义幻灯第 19 页](https://imsarchives.nus.edu.sg/oldwww2/events/2018/logicss/files/friday-slides-woodin.pdf#page=19)

给定 \(A,B\)，用奇偶或首位标记形成普遍 Baire 实集 \(C=A\oplus B\)。\(D_C\) 含 \(A,B\) 与全体实数。Wadge 引理在 \(D_C\) 给出 \(A\) 到 \(B\) 的连续归约，或 \(\mathbb R\setminus B\) 到 \(A\) 的连续归约。连续函数由一个实数编码，所以两种情形分别给出 \(D_A\subseteq D_B\) 和 \(D_B\subseteq D_A\)。较大的一方包含 \(C\)，故恰好等于 \(D_C\)。任意可数列的首位标记和同样是普遍 Baire 的，因为此点类对连续原像和可数并封闭。由这个标记和可同时恢复所有分量。[Woodin 2026，引理 3.9、定理 3.10](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=11)

以下直接说明严格包含如何压出更高的 \(\Theta\)。若 \(D_A\subsetneq D_B\)，则 \(B\notin D_A\)。对每个 \(Y\in\Gamma_A\)，在 \(D_B\) 应用 Wadge 引理。若 \(\mathbb R\setminus B\) 连续归约到 \(Y\)，则用同一个归约实码在 \(D_A\) 中取原像、取补，得到 \(B\in D_A\)。故每个 \(Y\in\Gamma_A\) 均连续归约到 \(B\)。
对 \(0<\alpha<\theta_A\)，\(D_A\) 中有 \(\mathbb R\) 上长为 \(\alpha\) 的预良序，其关系图可编码为 \(\Gamma_A\) 的元素。在 \(D_B\) 中遍历所有连续函数实码，把 \(B\) 的拉回解释为二元关系。若它是长度小于 \(\theta_A\) 的预良序，输出商良序的长度，其余输出 \(0\)。上述每个 \(\alpha\) 都是输出值，而为 \(0\) 另外预留一个标记即可。这样 \(D_B\) 中有满射 \(\mathbb R\twoheadrightarrow\theta_A\)，再添一个标记即可满射到 \(\theta_A+1\)，从而 \(\theta_A<\theta_B\)。

**HOD 的单调性。** 设 \(D_A\subseteq D_B\)。在 \(D_B\) 内，\(D_A\) 可从序数 \(\theta_A\) 定义。给定 \(x\)，检查是否存在实集 \(Z\) 满足 \(\Theta^{L(Z,\mathbb R)}=\theta_A\) 且 \(x\in L(Z,\mathbb R)\)。所有被检查的 \(Z\) 都属于 \(\Gamma_B\)，故都在背景中普遍 Baire。各模型有同样的序数、实数和参数 \(Z\)，按构造层递归即知 \(L(Z,\mathbb R)\) 的计算一致。层次比较于是表明该条件恰好定义 \(D_A\)。把 \(D_A\) 中的序数定义相对化到这个类，只新增序数参数 \(\theta_A\)，并对传递闭包的每个元素应用，得到 \(H_A\subseteq H_B\)。

**每级都有严格更高的级。** 证明分三步。

1. \(\Gamma_A\) 是 \(D_A\) 中的集合，含 \(A\)，故 \(L(\Gamma_A,\mathbb R)=D_A\)。Woodin 的定理 7.7 给出 \(\theta_A\) 在 \(H_A\) 中是 Woodin 基数。将定理 7.12 和定义 7.10 用于 \(\Gamma_A\)，得到 \(D_A\models\neg\mathrm{AD}_{\mathbb R}\)。据 Martin 的尺度定理，\(D_A\) 中有实集 \(Y\) 在其中没有尺度。[Woodin 2017，定理 7.7、7.12](https://doi.org/10.1017/bsl.2016.34) · [Woodin 2026，定理 3.54](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=20)
2. \(Y\) 在 \(V\) 中普遍 Baire。将其一个外部普遍 Baire 尺度的比较关系用自然数标记合成单个普遍 Baire 实集 \(B\)。若 \(B\in D_A\)，则 \(D_A\) 可解码出整列关系。良基性向下保持，所需的实数收敛列在两个宇宙中一致，预良序和尺度极限条件在 \(D_A\) 内仍成立。从而 \(D_A\) 中有 \(Y\) 的尺度，矛盾。取 \(C=A\oplus B\)，就有 \(D_A\subsetneq D_C\) 且 \(\theta_A<\theta_C\)。
3. 依 Woodin 引理 7.15 的证明，有 \(X_A\subseteq\theta_A\) 使 \(H_A=L[X_A]\)。在 \(L[X_A]\) 内，\(\theta_A\) 以上没有可测基数。否则取第一个这样的 \(\kappa\)，在这个模型中以其正规测度作超幂 \(j\)。因 \(\mathrm{crit}(j)=\kappa>\theta_A\)，故 \(j(\theta_A)=\theta_A\)、\(j(X_A)=X_A\)。传递超幂模型含所有序数，内部满足 \(V=L[j(X_A)]\)，逐层绝对性使它等于 \(L[X_A]\)。第一个 \(\theta_A\) 以上可测基数由固定参数 \(\theta_A\) 唯一确定，于是 \(j(\kappa)=\kappa\)，矛盾。另一方面 \(\theta_C\) 在 \(H_C\) 中是 Woodin，因而是可测基数的极限。由 \(\theta_A<\theta_C\) 得 \(H_A\subsetneq H_C\)。这个 Scott 论证还表明，任意 \(D_A\subsetneq D_B\) 都给出 \(H_A\subsetneq H_B\)。[Woodin 2017，引理 7.15 证明，第 98 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBD4F26AC73B54AA7CD76CD5808B957/S1079898616000342a.pdf/in_search_of_ultimatel_the_19th_midrasha_mathematicae_lectures.pdf#page=98)

## 首次出现的高度与幂集

定义可定义类 \(U\)、序数集 \(S\) 及其上确界 \(\lambda\) 如下。

\[
U=\bigcup_{A\in\Gamma^\infty}H_A,\qquad
S=\{\theta_A:A\in\Gamma^\infty\},\qquad
\lambda=\sup S.
\]

在以下计算中，\(\alpha\in S\) 时 \(H_\alpha\) 表示由这个高度唯一确定的 \(H_A\)。此下标仅在本节后文使用。\(U\) 传递，含所有序数。\(S\) 没有最大元，且

\[
\omega<\operatorname{cf}^V(\lambda),\qquad \lambda\le(2^{\aleph_0})^+ .
\]

第一式来自可数个参数的共同上界。第二式来自每个 \(\theta_A\) 的定义，其中出现的每个满射也是 \(V\) 的满射。对 \(x\in U\) 定义

\[
h(x)=\min\{\alpha\in S:x\in H_\alpha\},\qquad
P_U(\beta)=\{x\subseteq\beta:x\in U\}.
\]

\(P_U(\beta)\) 总是在背景中存在。对每个序数 \(\beta\)，有精确的判据

\[
P_U(\beta)\in U
\quad\Longleftrightarrow\quad
\sup\{h(x): x\in P_U(\beta)\}<\lambda .
\tag{1}
\]

若 \(P_U(\beta)\in H_\alpha\)，传递性把所有成员放进同一级。反向若右侧有界，取高于此界的一级，\(\beta\) 在其中，该级计算的 \(\mathcal P(\beta)\) 就是 \(P_U(\beta)\)。这个证明同样适用于任意 \(z\in U\) 的全部 \(U\)-子集，只需把 \(h(z)\) 也纳入界内。

**在 \(\lambda\) 处的失效。** 对每个 \(A\) 单独取一个第 3 步给出的生成集 \(X_A\subseteq\theta_A\)。它本身属于 \(L[X_A]=H_A\)，且 \(h(X_A)=\theta_A\)。若它更早属于 \(H_\alpha\)，则 \(L[X_A]\subseteq H_\alpha\)，与严格增长矛盾。因此 \(P_U(\lambda)\) 的成员的出现高度共尾于 \(\lambda\)，由 (1) 得

\[
\{X\in U:X\subseteq\lambda\}\notin U .
\tag{2}
\]

这也可以直接检查。假使这个幂集属于 \(H_B\)，其传递性使全部 \(X_A\) 都属于 \(H_B\)，因而全部 \(H_A=L[X_A]\) 都包含于 \(H_B\)，与第 3 步矛盾。

令 \(\nu\) 为使 \(P_U(\nu)\notin U\) 的最小序数。有限序数在每级都有完整幂集，故 \(\omega\le\nu\le\lambda\)。失败恰出现于 \(\beta\ge\nu\)，因为在 \(\beta\) 处幂集被一级收齐时，\(\nu\le\beta\) 的所有子集亦被收齐。\(U\) 中还没有从任一 \(\beta<\nu\) 到 \(\nu\) 的双射。若有这样的双射，取同时含该双射和 \(P_U(\beta)\) 的一级，沿双射搬运便可收齐 \(P_U(\nu)\)。换言之，第一次失效的序数在这个传递类内是初始序数。

## 一个局部秩段可以保存的见证表

仍只用真类 Woodin 基数。在 \(\xi=\theta_A\in S\) 处记 \(M_\xi=V_\xi^{H_A}=V_\xi\cap H_A\)。给无参数一阶句子作固定的自然数编码 \(e\mapsto\varphi_e\)。对每个实际被某级实现的句子，取最早见证

\[
s(e)=\min\{\xi\in S: M_\xi\models\varphi_e\}.
\]

**存在一个 \(\eta\in S\)，使 \(M_\eta\) 包含集合**

\[
G=\bigl\{\langle e,s(e),M_{s(e)}\rangle: s(e)\text{ 有定义}\bigr\}.
\tag{3}
\]

证明。\(s(e)\) 的值只有可数多个，且 \(\operatorname{cf}^V(\lambda)>\omega\)。取 \(\eta=\theta_B\) 严格大于所有这些值的上确界。在 \(D_B\) 中遍历其全部实集 \(Z\)，保留 \(\xi=\Theta^{L(Z,\mathbb R)}<\eta\) 的级，并计算 \(V_\xi^{\mathrm{HOD}^{L(Z,\mathbb R)}}\)。每个被遍历的实集在 \(V\) 中普遍 Baire。反向，对原有的任一 \(\xi<\eta\)，其参数属于 \(D_B\)，因为 \(D_A\subseteq D_B\)。所以遍历所得的集合恰是实际的 \(M_\xi\)，各自的计算在两个宇宙中一致。集合结构的一阶满足关系绝对。据此在 \(D_B\) 内取最早的 \(\xi\)，所得图就是 \(G\)。

这张图在 \(D_B\) 中由 \(\eta\) 和固定的语法编码定义。每个 \(M_\xi\) 在 \(D_B\) 中由 \(\xi\) 定义，其成员均属于 \(H_\xi\subseteq H_\eta\)，故 \(M_\xi\in H_\eta\)。于是整张图也遗传序数可定义，\(G\in H_\eta\)。其成员的秩由 \(\sup_e s(e)\) 加有限常数所界，严格小于在 \(H_\eta\) 内强不可达的 \(\eta\)。所以 \(G\in M_\eta\)。在 \(M_\eta\) 内按表取出一个指定的传递见证，可以在那里重新核算它满足哪个句子。

2017 年引理 7.15 因而给出一个基数假设之外的精确检查。在固定背景内，取该表的自然数域，再限制到 \(\Sigma_2\) 句码。反射成立当且仅当背景中为真的全部无参数 \(\Sigma_2\) 句码均落在此域。表中最早模型随句子变化。保存这张表已由上述证明保证，证明域覆盖背景真句仍是额外的数学内容。[Woodin 2017，引理 7.15](https://doi.org/10.1017/bsl.2016.34)

2026 年定义 9.1 也有直接版本。令 \(s^*(e)\) 为使某个 \(V_\gamma^{H_\xi}\models\varphi_e\) 的最早 \(\xi\)，再令 \(\gamma_e\) 为该级最小的见证秩。这次在 \(D_B\) 内用同样的遍历，并对每个指定的 \(H_\xi\) 遍历序数 \(\gamma\)。断言“给定集合结构满足给定句码”仍以集合满足关系表达。取 \(\eta\in S\) 高于所有 \(s^*(e)\) 的上确界，所得
\(\{\langle e,s^*(e),\gamma_e,V_{\gamma_e}^{H_{s^*(e)}}\rangle:e\in\mathrm{dom}(s^*)\}\)
属于 \(H_\eta\)。只读前两栏的表属于 \(M_\eta\)。这里的秩界只约束 \(s^*(e)\)，\(\gamma_e\) 另行记录。定义 9.1 精确要求每个在背景某一秩段成立的句码都属于 \(\mathrm{dom}(s^*)\)。[Woodin 2026，定义 9.1](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=79)

## 实数上能观测到的两种情形

记 \(T=\mathbb R\cap U\)。每个 \(\mathbb R\cap H_A\) 在 \(D_A\) 中有良序。由 AD 的完美集性质，\(D_A\) 中可良序的实数集至多可数，所以该迹在 \(V\) 中同样至多可数。把 \(\mathcal P(\omega)\) 与二进制特征函数作规范编码后，以下实数计算也适用于 \(\mathcal P(\omega)\)。[Woodin 2026，定理 3.6 及其推论](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=10)

若 \(T\) 可数，所有 \(r\in T\) 共处一级。由 (1)，\(P_U(\omega)\in U\)。若 \(T\) 不可数，在背景 ZFC 中从 \(T\) 取 \(\omega_1\) 个不同的实数。它们的首次出现高度必共尾于 \(\lambda\)，因为任一级中的实数只有可数多个。于是 \(\operatorname{cf}^V(\lambda)=\omega_1\)，且 \(T\) 是 \(\omega_1\) 个可数迹之并。因此 \(|T|^V=\aleph_1\)，\(P_U(\omega)\notin U\)，\(\nu=\omega\)。

**若所有实数都逐个出现。** 仅用 \(T=\mathbb R\) 即可推出

\[
2^{\aleph_0}=\aleph_1,\qquad
\operatorname{cf}(\lambda)=\omega_1,\qquad
\lambda<\omega_2,\qquad
|\Gamma^\infty|=\aleph_1 .
\tag{4}
\]

前三式由上段及 \(\omega_2\) 的正则性得出。第四式用到每个 \(\Gamma_A\) 在 \(V\) 中恰有 \(2^{\aleph_0}\) 个元素。下界由全体单点集给出。上界由一个真包含 \(D_A\) 的 \(D_B\) 给出，前面已证明每个 \(Y\in\Gamma_A\) 都是 \(B\) 对某个实码连续函数的原像。全体 \(\Gamma_A\) 沿一个长为 \(\omega_1\) 的共尾子链的并恰为 \(\Gamma^\infty\)，得第四式。更一般地，在仅有真类 Woodin 基数时，同样的证明给出 \(|\Gamma^\infty|=\max(2^{\aleph_0},\operatorname{cf}(\lambda))\)。下界中的共尾数来自满射 \(A\mapsto\theta_A\) 到 \(S\)。

Woodin 的实数捕获定理从 \(V=\mathrm{Ultimate}\text{-}L\) 推出 \(T=\mathbb R\)。因此 (4) 及 \(\nu=\omega\) 都可在一个满足此公理的候选 \(N\) 内部应用。每个 \(a\in H_{\omega_1}^N\) 有标记根的实数码，表示其传递闭包上的良基外延关系。捕获该实数的 \(H_A\) 可按 Mostowski 坍缩解码同一个 \(a\)。于是整个 \(H_{\omega_1}^N\) 被逐个捕获，其全体实数的集合却不属于并集。若把 (3) 的句子扩充成带附名实数的查询，并要求每个参数由某个同表内的真实模型持有，那么一张属于某级的表至多服务可数多个互异实数，因为该级实迹可数。[Woodin 2019，IMS 讲义定理 2.7(1)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)

## 封闭后的强迫扩张给出可数支

令 \(D=L(\Gamma^\infty,\mathbb R)\)，暂加等式 \(\mathcal P(\mathbb R)^D=\Gamma^\infty\)。每个 \(D\) 中的收益集在 \(V\) 中都是普遍 Baire 集，在 \(V\) 中有实数编码的获胜策略。\(D\) 有同样的实数，所以 \(D\models\mathrm{AD}\)。在 \(D\) 中遍历实集，和在 \(V\) 中遍历 \(\Gamma^\infty\) 现在等价，所有 \(D_A\) 仍可由 \(\theta_A\) 在 \(D\) 内定义。故

\[
U\subseteq\mathrm{HOD}^D,\qquad |T|^V=\aleph_0,\qquad \lambda=\Theta^D.
\]

第二式因为 \(\mathbb R\cap\mathrm{HOD}^D\) 在 \(D\) 内可良序，故在 \(D\) 内可数。第三式的下界由 \(D_A\subseteq D\) 给予 \(\Theta^D\ge\lambda\)。对于 \(0<\alpha<\Theta^D\)，从 \(D\) 中一个到 \(\alpha\) 的实数满射取出其预良序图 \(Y\)。它是 \(D\) 中的实集，故为普遍 Baire 实集。\(D_Y\) 由同一个图算出商良序及其长度，自己就有到 \(\alpha\) 的满射，得 \(\alpha<\theta_Y\)。

用共处一级的性质取 \(B\) 满足 \(\mathbb R\cap H_B=T\)。此后每级都和 \(H_B\) 具有相同的 \(\omega_1\) 及遗传可数对象，因为两级能够解码相同的实数良基码。对 \(\beta<\omega_1^{H_B}\)，\(H_B\) 中有给 \(\beta\) 编号的实数，沿编号把 \(\beta\) 的每个 \(U\)-子集译成 \(T\) 中的实数，故 \(P_U(\beta)=\mathcal P(\beta)^{H_B}\in H_B\)。在这个情形，首次失败位置 \(\nu\ge\omega_1^{H_B}\)。上述闭包等式排除了逐个捕获全体实数的情形。这也给出 Woodin 2018 年幻灯第 19 页最后一个推论的证明。[Woodin 2018，IMS 第 19 页](https://imsarchives.nus.edu.sg/oldwww2/events/2018/logicss/files/friday-slides-woodin.pdf#page=19)

Woodin 的 Sealing 定理给出上述等式的实例。设地模型有超紧基数 \(\delta\) 及真类 Woodin 基数，在集合泛型扩张 \(V[g]\) 中 \(V_{\delta+1}^V\) 已可数。对进一步的集合泛型扩张 \(V[g]\subseteq V[h]\)，两个背景中的 \(D^g,D^h\) 均具有该闭包等式，且有初等嵌入 \(j:D^g\to D^h\)。两个 \(D\) 内对 (3) 和 2026 年秩段表的定义，都与各自的外部定义一致。这些表由固定的自然数语法逐项定义，于是 \(j(s^g(e))=s^h(e)\)，并且 \(j(M_{s^g(e)})=M_{s^h(e)}\)。两表的定义域是实数，因而被 \(j\) 逐点固定。对 \(s^*\)、\(\gamma_e\) 也有对应的逐项等式。各嵌入在这些指定对象上的值都由目标中的最早见证性唯一确定。[Woodin 2026，定理 6.18、6.19](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=28)

## 可以用一个集合保留的资料

假设逐实数捕获成立。由 (4)，在 \(V\) 中可取一个 \(E\subseteq\omega_1\)，编码一个长为 \(\omega_1\) 的实数枚举、一个长为 \(\omega_1\) 的 \(\Gamma^\infty\) 枚举与二者的成员关系。具体可把实数的各自然数位以及二维成员表经 \(L\) 中的规范序数配对记入不同标记列，在 \(\omega_1\) 内完成编码。选择哪组枚举不影响下述恢复结论。

\(L[E]\) 含 \(V\) 的全体实数及标记表中的每个 \(A\)。对指定的 \(A\)，从相同起点按序数递归构造 \(L(A,\mathbb R)\)，得到同一个 \(D_A\)，从而也得到同一个 \(H_A\) 以及其中每个秩段的完整一阶真值。全部 \(M_\xi\) 组成的集合本身也属于 \(H_{\omega_2}^V\)。这是因为 \(\xi\) 在 \(H_\xi\) 中强不可达，\(M_\xi\) 在其中的大小为 \(\xi\)，在 \(V\) 中至多为 \(\aleph_1\)，此时至多有 \(\aleph_1\) 个这样的传递集合。这个结论的输入带有原 \(\Gamma^\infty\) 的标记，\(L[E]\) 自己计算普遍 Baire 性是另一个问题。由于 \(E\) 有界，相对 Scott 论证给出 \(L[E]\) 在 \(\omega_1^V\) 以上无可测基数。故精确恢复所有已标记的局部模型及其真值，仍不足以产生目标的真类 Woodin 基数。

在构造方向上，(1) 提供逐集合的要求。若要把这些局部资料放入一个满足幂集的全序数内模型，至少要在出现高度共尾时处理整个 \(P_U(\beta)\)。把它们编码为一个有界序数谓词会碰到上面的 Scott 界。现有推导尚缺一个可在任意高序数继续产生大基数结构、同时验证候选内部反射的构造。

## 派生 HOD 的实数恰好是背景可捕获的实数

**命题。** 设 \(\delta\) 超紧，背景有真类 Woodin 基数。令 \(D^*\) 是在 \(\delta\) 对称坍塌所得的派生模型，\(Q_\delta=\mathbb R\cap\mathrm{HOD}^{D^*}\)。则 \(Q_\delta=T^V\)，且对 \(V\) 的每个集合泛型扩张 \(V[g]\)，都有 \(T^{V[g]}=T^V\)。等式在取得猜想 10.5 的见证之前成立。[派生模型与候选之间的包含关系](ULTIMATE_L_REALS.md)

**证明。** 取含上述对称坍塌的进一步集合泛型扩张 \(W\)，使 \(V_{\delta+1}^V\) 在其中可数。在 \(W\) 令 \(D=L(\Gamma^\infty_W,\mathbb R^W)\)。封闭定理给 \(\mathcal P(\mathbb R)^D=\Gamma^\infty_W\) 且 \(D\models\mathrm{AD}_{\mathbb R}+\mathrm{DC}+V=L(\mathcal P(\mathbb R))\)。弱封闭定理给初等嵌入 \(j:D^*\longrightarrow D\)。\(D^*\) 中可良序的实数集 \(Q_\delta\) 可数，所以源内有实数编码的枚举。\(j\) 固定这一枚举，且“实数中的 HOD”有统一定义，故 \(Q_\delta=j(Q_\delta)=\mathbb R\cap\mathrm{HOD}^D\)。开始时可将两次坍塌取成以序数为参数的弱齐性乘积，第二个因子把地面 \(V_{\delta+1}^V\) 的基数坍成可数。\(D\) 可在 \(W\) 中无参数定义，所以 \(\mathbb R\cap\mathrm{HOD}^D\subseteq\mathrm{HOD}^W\subseteq V\)。这给出下段所需的地面实数参数。[Woodin 2026，定理 6.18–6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4)

Woodin 关于 OD 实数的定理给出一个无参数 \(\Sigma^2_1\) 定义，在 \(D\) 中令 \(r\in Q_\delta\) 当且仅当 \(\exists Y\subseteq\mathbb R\,\psi(Y,r)\)。这里 \(\psi\) 是在 \(H(\omega_1)\) 上带谓词 \(Y\) 的一阶条件，遗传可数结构可以用实数编码。固定 \(x\in Q_\delta\subseteq\mathbb R^V\)。\(D\) 与 \(W\) 有同一 \(H(\omega_1)\)，且 \(D\) 的每个实集在 \(W\) 中均普遍 Baire。因此 \(W\) 满足 \(\exists Y\in\Gamma^\infty\,\psi(Y,x)\)。对旧实数参数 \(x\) 的 \((\Sigma^2_1)^{\mathrm{uB}}\) 泛型绝对性，在 \(V\) 给出见证 \(B\in\Gamma^\infty_V\)。[Sargsyan 述 Woodin 定理 3.6](https://arxiv.org/pdf/1206.2712#page=37) · [Goldberg–Hathaway v3，第 1 节关于实数参数的泛型绝对性](https://arxiv.org/html/2505.01393v3#S1)

令 \(D_B=L(B,\mathbb R^V)\)。在 \(D_B\) 用同一个公式定义 \(C=\{r:\exists Z\subseteq\mathbb R\,\psi(Z,r)\}\)。因 \(B\in D_B\) 且 \(D_B\) 和 \(V\) 有相同的遗传可数对象，\(x\in C\)。取单个普遍 Baire 参数的泛型初等嵌入 \(i:D_B\to D'=L(B^W,\mathbb R^W)\)，其中 \(B^W\) 为规范重解释。\(D'\subseteq D\) 且两者实数相同，故 \(i(C)\subseteq Q_\delta\)。一个枚举 \(Q_\delta\) 的实数码在 \(D'\) 中也存在，因而 \(D'\) 认为 \(i(C)\) 可数，由初等性 \(D_B\) 认为 \(C\) 可数。这里只使用 \(\psi\) 在 \(D\) 中定义 \(Q_\delta\) 的性质。[Goldberg–Hathaway，定理 2.18](https://arxiv.org/html/2505.01393v3#S2)

在 \(D_B\) 中，\(C\) 是无参数 \(\Sigma^2_1\) 集，满足 \(\Sigma_1(\mathbb R)\) 的尺度定理，故有序数可定义的尺度树 \(P\) 使 \(p[P]=C\)。为说明为何 \(x\in\mathrm{HOD}^{D_B}\)，对 \(P\) 反复删去没有两个实坐标不相容延拓的节点，极限取交。若最终固定点非空，按节点的序数码选最小的一对延拓即可沿 \(2^{<\omega}\) 构造分枝，给 \(C\) 一份完美子集，与可数性矛盾。故每个节点都有首次剥离阶段。沿任一分支，节点的剥离阶段递减并终恒；从一个稳定节点起，该阶段删除前的所有延拓的实前缀彼此相容。分支的实数投影遂由该节点、阶段序数和 \(P\) 唯一确定。节点由有限个序数编码，而 \(P\) 为 OD，于是 \(x\) 在 \(D_B\) 中为 OD。这证明 \(Q_\delta\subseteq T^V\)。反向将任一 \(T^V\) 的见证 \(A\) 和其序数定义送入 \(L(A^W,\mathbb R^W)\)，再以 Wadge 秩在 \(D\) 中定义该相对构造类，即得 \(T^V\subseteq Q_\delta\)。同一个可数集和尺度树论证直接在封闭扩张 \(W\) 中应用，也给 \(T^W=\mathbb R\cap\mathrm{HOD}^D\)。[Woodin 2026，定理 3.49、6.15](https://doi.org/10.1007/s11537-026-2541-4)

上述尺度树只需轻体 \(\Sigma^2_1\) 的结论。Woodin 在 2017 年定理 7.32 的证明中明确给出，在 \(L(B,\mathbb R)\) 内，由这种定义得到的实集是其 HOD 中一棵树的投影。此处对任意 \(r\) 定义 \(C\) 的公式没有实数参数，旧实数 \(x\) 只在选择见证 \(B\) 时使用。[Woodin 2017，第 105 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBD4F26AC73B54AA7CD76CD5808B957/S1079898616000342a.pdf/in_search_of_ultimatel_the_19th_midrasha_mathematicae_lectures.pdf#page=105)

最后给任意 \(V[g]\) 选一个共同进一步扩张 \(W\)。具体可在 \(V[g]\) 上再加地面两次坍塌乘积的泛型，乘积的第一投影给出一个地面的 \(\delta\) 对称坍塌，第二投影将 \(V_{\delta+1}^V\) 坍成可数。对每个原实数，单参数泛型初等嵌入保存捕获，故 \(T^V\subseteq T^{V[g]}\subseteq T^W\)。弱封闭及上段在 \(W\) 内的等式给 \(T^W=Q_\delta=T^V\)。这也说明只要背景中有一个这样的超紧基数，各不同超紧基数的 \(Q_\delta\) 都相同。∎

**\(\Omega\) 实数的逆包含。** 依 Goldberg–Hathaway 定义 9.1，令 \(O\) 为满足 \(\mathrm{ZFC}+\)“有一个 Woodin 基数”\(\vdash_\Omega x\in\mathrm{HOD}\) 的实数。这是统一的轻体 \((\Sigma^2_1)^{\mathrm{uB}}\) 条件，其自由变量为 \(x\)。引理 9.9 给出 \(T^V\subseteq O^V\)。在上述齐性封闭扩张 \(W\) 中，\(\Omega\) 逻辑可靠性给 \(O^W\subseteq\mathbb R\cap\mathrm{HOD}^W\subseteq\mathbb R^V\)，而 \(W\) 已将地面的实数集坍为可数。由于 \(D\) 有同一 \(H(\omega_1)\) 且内部实集恰是 \(W\) 的 UB 实集，\(O^W\) 在 \(D\) 中是可数轻体 \(\Sigma^2_1\) 集。尺度树与剥离论证使 \(O^W\subseteq Q_\delta\)。由带旧实参的泛型绝对性，\(O^V\subseteq O^W\)，遂得 \(O^V=T^V=Q_\delta\)。对任一中间 \(V[g]\)，把其上的齐性坍塌取得足够大，使 \(\mathbb R^{V[g]}\) 也变可数，同一论证给 \(O^{V[g]}=T^V\)。这里只使用 \(\Omega\) 逻辑的可靠性。[Goldberg–Hathaway v3，第 1 节、定义 9.1、引理 9.9、命题 9.12](https://arxiv.org/html/2505.01393v3#S9)

**最大性。** 对每个轻体 \((\Sigma^2_1)^{\mathrm{uB}}\) 公式 \(\Phi(x)\equiv\exists Y\in\Gamma^\infty\,\psi(Y,x)\)，让 \(C_\Phi^P\) 表示在宇宙 \(P\) 中重新解释公式所得的实集。若有集合泛型扩张 \(V[g]\) 在其中 \(C_\Phi^{V[g]}\) 可数，则 \(C_\Phi^V\subseteq T^V\)。为证，选含 \(V[g]\) 的共同封闭扩张 \(W\)。若 \(C_\Phi^W\) 在 \(D\) 中不可数，完美集性质在其中给出完美树 \(p\)，使 \([p]\subseteq C_\Phi^W\)。定理 6.19(3) 在 \(D\) 内允许为每一分支 \(a\) 选取一个实集见证 \(Y_a\)。由各截面 \(Y_a\) 组成的二元成员关系 \(E\) 属于 \(D\)，在 \(W\) 中为 UB。因此“存在 UB 的 \(E\) 和实码完美树 \(p\)，对每个分支 \(a\) 有 \(\psi(E_a,a)\)”本身是 \((\Sigma^2_1)^{\mathrm{uB}}\) 句子，因而回到 \(V[g]\)。每个 \(E_a\) 都是 \(E\) 的连续截面，所得完美子集与可数性矛盾。故 \(C_\Phi^W\) 在 \(D\) 可数，由薄投影知它包含于 \(Q_\delta\)，再用泛型绝对性即得结论。反过来，\(\Omega\) 实数的公式在齐性封闭扩张中满足该可数性，且其地面解释恰是 \(T^V\)。这表明 \(T^V\) 在这些公式的地面解释中按包含最大。可数性针对公式在扩张中的解释。[Woodin 2026，定理 6.19(3)](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=28)

## 一个参数同时恢复封闭模型的 HOD 到 \(\omega_1\)

在上述封闭扩张 \(W\) 中记 \(D=L(\Gamma^\infty_W,\mathbb R)\)、\(H=\mathrm{HOD}^D\)、\(\kappa=\omega_1^D=\omega_1^W\)。**存在一个 \(B\in\Gamma^\infty_W\) 使**

\[
 V_\kappa^{H_B}=V_\kappa^H,\qquad
 \mathbb R^{H_B[y]}=\mathbb R^{H[y]}\quad (y\in\mathbb R^W).
\tag{5}
\]

工作于 \(D\)。把 Woodin 定理 3.6 的二元轻体关系写成 \(z\in\mathrm{OD}_y\iff\exists Y\subseteq\mathbb R\,\psi(Y,y,z)\)。对每个满足条件的 \((y,z)\)，用定理 6.19(3) 选一个见证 \(Y_{y,z}\)，把各截面的成员关系编码为单个实集 \(B\)。这样 \(B\) 在 \(W\) 中普遍 Baire。在 \(D_B=L(B,\mathbb R)\) 中，用同一公式 \(\exists Y\,\psi(Y,y,z)\) 定义关系 \(C\)。由 \(B\) 取得每个正例的见证，由共同的 \(H(\omega_1)\) 保持 \(\psi\) 的真值，所以 \(C\) 原样恢复上述二元关系。各截面 \(C_y\) 在 \(D\) 中可良序，又都是实集，故可数；每份枚举的实码也在 \(D_B\) 中。取 \(D_B\) 中表示轻体 \(C\) 的 OD 尺度树，固定实数 \(y\) 后使用前节的树剥离证明，得到 \(C_y\subseteq\mathrm{OD}_y^{D_B}\)。反向包含来自 \(D_B\) 在 \(D\) 中可由 Wadge 秩定义。Woodin 的实数参数定理在 \(D,D_B\) 中均给出 \(\mathrm{HOD}_y=\mathrm{HOD}[y]\)，故 (5) 的实数等式同时对全部 \(y\) 成立。[Sargsyan，定理 3.6](https://arxiv.org/pdf/1206.2712#page=37) · [Woodin 2026，定理 6.19](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=28) · [Chan–Jackson–Trang，推论 1.4(1)](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=2)

固定 \(0<\beta<\kappa\) 和 \(a\in H\cap\mathcal P(\beta)\)。在 \(D\) 令 \(P=\operatorname{Col}(\omega,\beta)\)，取有限偏函数表示。\(P\times P\) 在 \(D\) 可数。它的全部 \(H_B\)-稠密子集构成一族，族上的一个良序属于 \(H_B\)。固定 \(D\) 中 \(P\times P\) 的枚举，可将此族注入 \(\mathbb R\)，故由 AD 它在 \(D\) 可数。在 \(D\) 枚举这族稠密集并逐个满足，取得在 \(H_B\) 上相互泛型的两条满射 \(f_i:\omega\to\beta\)。令实数 \(y_i\) 编码 \(m\preceq_i n\iff f_i(m)\le f_i(n)\)，在 \(L[y_i]\) 内取商序型即可恢复 \(f_i\)。于是 \(z_i=f_i^{-1}[a]\in\mathrm{OD}_{y_i}^D\)，由 (5) 已证的实数等式，\(z_i\in H_B[y_i]\subseteq H_B[f_i]\)，从而 \(a=f_i[z_i]\in H_B[f_i]\) 对两个 \(i\) 都成立。乘积泛型扩张对序数集的交恰为地模型。具体地，若两个坐标名字同值，取迫使二者相等的乘积条件；任一坐标若仍能对某一位作相反决定，在另一坐标决定同一位即产生矛盾。因此有 \(a\in H_B\)。反向由 \(H_B\subseteq H\)。最后，\(\kappa\) 在 \(H\) 内可测，因而 \(H\) 中秩低于 \(\kappa\) 的集合，其带根的传递闭包关系可编码为某个 \(\beta<\kappa\) 的子集。用上述等式转移编码并坍缩即得 (5) 的秩段等式。[Solovay 定理，Sargsyan 定理 3.1(2)](https://arxiv.org/pdf/1206.2712#page=36)

**原背景的边界。** 在 \(V\) 对 \(y\in\mathbb R^V\) 记 \(T^V(y)=\bigcup_A(\mathbb R\cap\mathrm{OD}^{D_A}_y)\)。前节关于 \(Q_\delta\) 的证明适用于固定旧实数 \(y\)，采用二元轻体尺度树并在最后固定 \(y\)，齐性证明也可带这个地面实数。于是 \(T^V(y)=\mathbb R^{K_\delta[y]}\)，其中 \(K_\delta=\mathrm{HOD}^{D^*}\)。对 \(z\in T^V(y)\) 令 \(h(y,z)\) 为使 \(z\in\mathrm{OD}^{D_A}_y\) 的最小 \(\theta_A\)。同级相等与带 \(y\) 的单调性表明，在 \(V\) 存在一个 \(B\) 对所有 \(y\) 实现 \(T^V(y)\)，当且仅当全部 \(h(y,z)\) 在 \(\lambda=\sup_A\theta_A\) 中有界。若 \(\operatorname{cf}(\lambda)>2^{\aleph_0}\)，则地面参数对的数目已给出所需界。若某个 \(T^V(y)\) 在地面不可数，则任何 \(B\) 都失败，因为单个 \(D_B\) 的 \(\mathrm{OD}_y\) 实数只有可数多个。特别地，\(V=\mathrm{Ultimate}\text{-}L\) 给出这一失败的条件情形。无参数或实参数 \((\Sigma^2_1)^{\mathrm{uB}}\) 绝对性只转移给定参数对的见证；检验统一 \(B\) 覆盖整个 \(T^V(y)\) 还须和每个 UB 参数 \(A\) 比较。

若地面高度有界，所得 \(H_B\) 与 \(K_\delta\) 同样在 \(V_{\omega_1^V}\) 上相同。对于可数的 \(\beta>0\)，在 \(H_B\) 一侧可直接于 \(D_B\) 枚举全部稠密子集。在 \(K_\delta\) 一侧用一个地面实数 \(y\) 编码 \(\beta\) 及 \(P\times P\) 的枚举，这些稠密子集在枚举下的实码均属于 \(K_\delta[y]\)，而其全部实数已在 \(V\) 中可数。由实参数等式，任一模型中 \(a\subseteq\beta\) 的拉回可以在另一模型的两次泛型扩张中恢复；取交就得到全部有界序数子集相等。\(K_\delta\) 中每个 \(\alpha<\omega_1^V\) 的全部子集也可这样编入某个 \(K_\delta[y]\) 的实数，故其内部幂集基数小于 \(\omega_1^V\)。这个序数又在 \(V\) 正则，因而在 \(K_\delta\) 内强不可达，可同样用传递闭包编码完成秩段比较。地面等式不能推广到 \(V_{\omega_1^V+2}\)。\(H_B\) 的首个可测基数是 \(\omega_1^V\)，\(K_\delta\) 的首个可测基数是 \(\delta>\omega_1^V\)。令 \(\kappa=\omega_1^V\)，若两边相同至 \(V_{\kappa+2}\)，则 \(H_B\) 的 \(\kappa\) 上的测度和全部 \(\kappa\) 的子集在两边相同。用 \(\kappa\) 的子集编码长度小于 \(\kappa\) 的子集列，测度的完备性也会传到 \(K_\delta\)，矛盾。[Woodin 2017，定理 7.20](https://doi.org/10.1017/bsl.2016.34) · [Becker 定理，Sargsyan 定理 3.1(3)](https://arxiv.org/pdf/1206.2712#page=36)

**回到 \(\delta\) 的派生模型。** (5) 连同“对每个实数 \(y\)”的等式是 \(D\) 内的一阶断言。相对 HOD 和相对构造类均由公式给出，秩段是集合。弱封闭嵌入 \(D^*\to D\) 将这条存在断言反射回 \(D^*\)。由于 \(\omega_1^{D^*}=\delta\)，得到单一 \(B^*\in\mathcal P(r^*)^{D^*}\)，使
\[
 V_\delta^{K_\delta}=V_\delta^{\mathrm{HOD}^{L(B^*,r^*)}}.
\]
这里 \(r^*\) 是对称坍塌的实数，\(B^*\) 是该派生模型内部的实集。[Woodin 2026，定理 10.8](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=86)

**一个地面小名字读出所有有界秩段。** 若 \(\delta\) 可拓，取超紧 \(\rho<\delta\)，在地面使用 \(P=\operatorname{Col}(\omega,|V_{\rho+1}|)\)。因为 \(\delta\) 强不可达，\(P\) 及全部 nice 实数名字的集合大小都小于 \(\delta\)。由强迫最大值原理，可以在 \(V_\delta\) 中取一个 \(P\)-名字 \(\dot B\)，迫使其值是封闭模型中满足 (5) 的一个参数。给定 \(P\)-泛型 \(h\) 及 \(\alpha<\delta\)，在 \(V[h]\) 上再将 \(\alpha\) 坍成可数，记所得扩张为 \(W_\alpha\)。定理 6.18 的初等嵌入把 \(B_h\) 送到它作为 UB 集的规范重解释 \(B_\alpha\)，故它在 \(W_\alpha\) 的封闭模型中仍满足 (5)。该地面名字的每个这样的解释都给出
\[
 V_\alpha^{\mathrm{HOD}^{L(B_\alpha,\mathbb R^{W_\alpha})}}=V_\alpha^{K_\delta^V}.
\]

所用的不变性是 \(K_\delta^{V[q]}=K_\delta^V\)，其中 \(q\) 由大小小于 \(\delta\) 的地面偏序添加。具体地，把偏序重编码到一个序数 \(\mu<\delta\)。先作这次小强迫，再作 \(\operatorname{Col}(\omega,{<}\delta)\)，等价于单作后一个 Lévy 坍塌，因为它吸收所有大小小于 \(\delta\) 的集合强迫。令 \(r^*\) 为共同外层中的全体实数，因 \(\delta\) 正则，它恰是两种表示中的对称实数集。此时 \(\mu\) 可数，\(q\subseteq\mu\) 可由一个实数编码的带序结构解出，所以 \(q\in V(r^*)\)。故 \(V(r^*)=V[q](r^*)\)。对同一对称模型计算派生点类、派生模型及其 HOD 就给出整个 \(K_\delta\) 的相等。在 \(W_\alpha\) 中，小强迫还保留 \(\delta\) 的超紧性，故可用上段对统一参数的地面比较，以 \(\alpha<\omega_1^{W_\alpha}\) 得目标秩段。这个办法在地面指定一个名字，其各有界读取发生在小泛型扩张内。[Woodin 2026，引理 7.13、定理 5.8、6.18](https://doi.org/10.1007/s11537-026-2541-4)

**强迫大小的严格边界。** 对每个大小小于 \(\delta\) 的强迫，刚证的 \(K_\delta\) 不变性给出
\[
 T^{V[q]}(y)=\mathbb R^{K_\delta^V[y]}\qquad(y\in\mathbb R^{V[q]}).
\]
等式包括扩张新添的实参数。在 \(W=V[g]\)、\(g\subseteq\operatorname{Col}(\omega,\delta)\) 时，已经存在一个新实数 \(y\) 使这个等式失败。此强迫在 \(V\) 的大小恰为 \(\delta\)，且较小超紧 \(\rho\) 的 \(V_{\rho+1}^V\) 已可数，所以 \(W\) 已封闭。记 \(H=\mathrm{HOD}^{D^W}\)、\(\kappa=\omega_1^W\)。封闭模型中同时处理全部 \(y\) 的证明给 \(T^W(y)=\mathbb R^{H[y]}\)，各自都在 \(W\) 可数。假如对所有 \(y\) 它们也都等于 \(\mathbb R^{K_\delta^V[y]}\)，就可逐个对 \(\beta<\kappa\) 应用上述两次相互泛型的求交论证。在旧 \(K_\delta^V\) 一侧，其稠密子集族可用枚举 \(\beta\) 的实数 \(y\) 编入 \(\mathbb R^{K_\delta^V[y]}\)，所以在 \(W\) 可数。同一计数使 \(\kappa\) 在旧 \(K_\delta^V\) 内强不可达，因而推出 \(V_\kappa^{K_\delta^V}=V_\kappa^H\)。可是 \(\delta<\kappa\) 在 \(K_\delta^V\) 可测，而 \(H\) 的首个可测基数是 \(\kappa\)。这个分歧及其测度均在该秩段可检验，矛盾。旧实数参数的相对实数集在强迫下保持，所以反例参数必是新增实数。[Woodin，定理 6.18–6.19](https://doi.org/10.1007/s11537-026-2541-4) · [Becker 定理，Sargsyan 定理 3.1(3)](https://arxiv.org/pdf/1206.2712#page=36)
