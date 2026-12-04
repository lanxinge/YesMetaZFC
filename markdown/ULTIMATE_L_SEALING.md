# 封闭扩张的 HOD 能稳定到哪一层

设 \(V\models\mathrm{ZFC}\)，有一个超紧基数 \(\kappa\) 和真类多个 Woodin 基数。以下构造不使用 Ultimate \(L\) 见证。对任意足够大的无限基数 \(\theta\ge |V_{\kappa+1}|\)，用 \(\operatorname{Coll}(\omega,\theta)\) 把 \(\theta\) 坍为可数。在所得扩张 \(W\) 中置

\[
D_W=L(\Gamma^\infty_W,\mathbb R^W),\qquad
H_W=\mathrm{HOD}^{D_W},\qquad
\rho_W=\omega_1^W,\qquad A_W=V_{\rho_W}^{H_W}.
\]

Woodin 的封闭定理给出 \(D_W\models\mathrm{AD}_{\mathbb R}+\mathrm{DC}\)，其全部实集就是 \(W\) 的普遍 Baire 实集。\(D_W\) 有 \(W\) 的全体实数，故 \(\omega_1^{D_W}=\rho_W=(\theta^+)^V\)。本文稳定的是 \(H_W\) 的这个指定秩段。[Woodin 2026，定理 6.18–6.19](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=28)

## 按包含初等的秩段

**定理 1。** 每个 \(A_W\) 都是 \(V\) 中由 \(\theta\) 确定的集合，以下写 \(A_\theta\)。它们拼成一个含全部序数的 ZFC 内模型 \(J\)。每个 \(A_\theta\) 都满足

\[
 A_\theta=V_{(\theta^+)^V}^{J}\ \prec\ J .
 \tag{1}
\]

**证明。** AD 给出 \(\rho_W\) 上的可数共尾闭无界正规测度。把它限制到 \(H_W\) 的子集，所得测度及其所有成员在 \(D_W\) 中遗传序数可定义，故 \(\rho_W\) 在 \(H_W\) 中可测。因此对每个 \(\beta<\rho_W\)，集合 \(V_\beta^{H_W}\) 在 \(H_W\) 有一个长度小于 \(\rho_W\) 的枚举。它及其成员在 \(D_W\) 均遗传可数，能用实数编码。[Woodin 2017，定理 7.20](https://doi.org/10.1017/bsl.2016.34)

在 \(W\) 中 \(A_W\) 是 HOD 的一个秩段，在 \(D_W\) 遗传序数可定义。\(D_W\) 在 \(W\) 可定义，所以 \(A_W\in\mathrm{HOD}^W\)。坍塌以序数为参数可定义且弱齐，给出 \(\mathrm{HOD}^W\subseteq\mathrm{HOD}^V\)。对 \(x\in V\)，“\(\check x\) 属于该秩段”由顶条件决定，所以秩段作为地模型集合与泛型的选取无关。

若 \(W'\) 是 \(W\) 的进一步集合泛型扩张，封闭定理给初等嵌入 \(\pi:D_W\to D_{W'}\)。它把 \(\rho_W,A_W\) 送到 \(\rho_{W'},A_{W'}\)，且固定每个旧实数和它编码的遗传可数集合。于是 \(\pi\restriction A_W\) 就是包含映射，给出 \(A_W\prec A_{W'}\)。对每个 \(\beta<\rho_W\)，它还固定 \(V_\beta^{H_W}\) 这个集合本身。秩段运算可定义，故 \(V_\beta^{H_W}=V_\beta^{H_{W'}}\)。

为比较 \(\theta\le\theta'\) 的两个地面集合，取两种坍塌的乘积扩张。其 \(\omega_1\) 等于 \((\theta'^+)^V\)，因为乘积的大小为 \(\theta'\)，且已将 \(\theta'\) 坍为可数。从两个投影应用上段，较高投影的秩段和乘积的秩段逐层相同。故 \(A_\theta\prec A_{\theta'}\)，且前者是后者的完整秩初段。取这些集合的可定义类并 \(J\)，由初等链定理得 (1)。各段内的 \(\rho_W\) 在 \(H_W\) 强不可达，所以每一段都满足 ZFC；整体逐公理满足 ZFC。其高度无界，故含全部序数。∎

同一构造在任意集合泛型扩张仍给出同一 \(J\)。严谨地，可在任一这样的背景中按“对所有足够大的齐性坍塌，\(x\in A_W\)”给出统一公式。将地面的 \(V_{\kappa+1}\) 再坍为可数便已满足封闭性，即使原超紧基数在中间扩张中失去超紧性也可比较。在共同进一步扩张中，凡 \(\beta\) 已可数，各投影的 \(V_\beta^{H_W}\) 均为同一集合。对每个 \(\beta\) 取这样的坍塌即得等式。也可先在中间扩张上对任一地面坍塌取乘积泛型，再用两投影逐秩比较。由于在中间扩张再作齐性坍塌会给出其自身 HOD 中的每个稳定秩段，\(J\subseteq\mathrm{gHOD}^V\)。这里 \(\mathrm{gHOD}\) 指所有集合泛型扩张中 HOD 的交。[Fuchs–Hamkins–Reitz，generic HOD](https://doi.org/10.1016/j.apal.2014.11.004)

## 与固定超紧基数的派生 HOD 相接

对 \(V\) 中任一超紧 \(\delta\)，令 \(D^*_\delta\) 为 \(\delta\) 的完整派生模型，\(K_\delta=\mathrm{HOD}^{D^*_\delta}\)。取先含该对称坍塌、又把 \(V_{\delta+1}^V\) 坍为可数的乘积扩张 \(W\)。弱封闭给出 \(D^*_\delta\to D_W\) 的初等嵌入。源的 \(\omega_1\) 为 \(\delta\)，源的 HOD 同样把它看作可测。因此 \(V_\beta^{K_\delta}\) 在源中遗传可数，对每个 \(\beta<\delta\) 都被固定。再次将映射限制到以 \(\omega_1\) 为界的秩段，得

\[
             V_\delta^{K_\delta}=V_\delta^J\ \prec J .
 \tag{2}
\]

这也解释了不同超紧基数给出的信息如何相容。若 \(\delta_0<\delta_1\) 都超紧，二者的低段按包含初等，\(K_{\delta_0}\) 与 \(K_{\delta_1}\) 在 \(\delta_0\) 以下逐秩相同。它们的全高比较另需论证。[Woodin 2026，定理 10.8](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=86)

在端点还有一个方向。若 \(a\subseteq\delta\) 属于 \(K_\delta\)，用使 \(\rho_W>\delta\) 的同一嵌入 \(\pi\)。由于 \(\pi\) 固定 \(\delta\) 以下的每个序数，\(a=\pi(a)\cap\delta\)。右端属于 \(H_W\)，秩小于 \(\rho_W\)，故
\[
                 \mathcal P^{K_\delta}(\delta)\subseteq
                 \mathcal P^J(\delta).
\]
尚无反向包含。另有一个能在原宇宙中实现的低处对照。如果 \(\delta\) 可拓，则它以下有无界多个超紧 \(\kappa\)。对每一个这样的 \(\kappa\)，实际的 \(K_\kappa\) 与 \(K_\delta\) 在 \(V_\kappa\) 相同，有相同的全部实数，而 \(K_\kappa\) 的首个可测基数是 \(\kappa\)，\(K_\delta\) 的首个可测基数是 \(\delta\)。二者至迟在 \(V_{\kappa+2}\) 就会分歧：若直到此处都相等，\(\kappa\) 的幂集、测度及正规性与完备性测试也相等。于是低于 \(\delta\) 的可测性可以逐个在保实数的相邻模型中实现；把这样一只测度放进含有**整个** \(K_\delta\) 的模型，仍需处理新增子集与超滤之间的相容性。[Woodin 2026，引理 7.13](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=36)

## 两个能排除该类作为终极模型的检验

**内部可测基数。** 任取上述 \(D_W\) 或 \(D^*_\delta\)，记为 \(D\)。在 \(H=\mathrm{HOD}^{D}\) 中，\(\omega_1^D\) 是第一个可测基数。上面给出了其可测性。若 \(\alpha<\omega_1^D\) 在 \(H\) 有非主可数完备超滤 \(U\) 于 \(\alpha\)，HOD 超滤定理使它在 \(D\) 中可延拓为可数完备真滤子。在 \(D\) 中枚举 \(\alpha\)，所有单点的补集都在 \(U\)，但沿此枚举交为空，矛盾。因一个低于 \(\omega_1^D\) 的可测性见证及其完备性测试全落在该秩段，\(A_\theta\) 内无可测基数。由 (1)，\(J\) 也无可测基数，因而无 Woodin 基数。另一方面 \(J\) 内满足 CH，由 \(H_W\) 中的 CH 及其秩局部性可知。[Woodin 2026，定理 9.18 及第 32 页的 CH 结论](https://doi.org/10.1007/s11537-026-2541-4) · [Goldberg–Sargsyan，定理 2.9](https://arxiv.org/html/2610.19088v1#S2)

**外部后继基数。** 对每个足够大的 \(V\)-基数 \(\theta\)，\(\rho=(\theta^+)^V\) 在 \(J\) 中强不可达。其正规性由 \(V\) 的正规性传下。对 \(\xi<\rho\)，完整秩段 \(A_\theta\) 含有 \(\mathcal P^J(\xi)\)；它满足 ZFC，在内部给该幂集选出某个大小小于 \(\rho\) 的良序，故 \(\rho\) 在 \(J\) 是强极限。特别对每个足够大的 \(V\)-奇异基数 \(\gamma\)，都有 \((\gamma^+)^J<(\gamma^+)^V\)。Woodin 的定理 8.10 要求任何有固定 \(\delta\)-逼近及覆盖的内模型在 \(\delta\) 以上计算正确的奇异基数后继。因此整个 \(J\) 在任何阈值都不能同时具有这两项性质。[Woodin 2026，定理 8.10](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=44)

<a id="low-measure-gap"></a>

## 真正的见证必须在 \(\delta\) 以下增添什么

现在假设 \(\delta\) 可拓，且实际存在 10.5 的见证 \(N\)。共同派生模型给 \(K_\delta\subseteq N\) 和 \(\mathbb R^{K_\delta}=\mathbb R^N\)。另一方面 \(\delta\) 在 \(N\) 中为 Woodin 基数之极限。令 \(\mu\) 为 \(N\) 的第一个可测基数，故 \(\omega_1^N<\mu<\delta\)。在 \(N\) 中任取 \(\mu\) 上的正规测度 \(U\)。则

\[
                 U\in V_\delta^N\setminus V_\delta^{K_\delta}.
 \tag{3}
\]

否则 \(K_\delta\) 在 \(\mu\) 上也有这只非主可数完备超滤。确实，对 \(K_\delta\) 内任一子集或任一可数测试序列，其在 \(N\) 内的测试成立，交与补集运算绝对。这与 \(K_\delta\) 的第一可测基数是 \(\delta\) 冲突。相同论证适用于 \(N\) 中 \(\delta\) 以下的每个可测基数。由 \(\delta\) 在 \(N\) 中的不可达性，编码 (3) 只需一个有界于 \(\delta\) 的序数集。[候选包含关系与实部](ULTIMATE_L_REALS.md) · [Woodin 2026，定理 8.48 及定理 10.10 证明的末段](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=87)

令 \(\eta_N\) 是使 \(\mathcal P^{K_\delta}(\eta)\ne\mathcal P^N(\eta)\) 的最小序数。它是两边共同的基数，且

\[
       \omega_1^{K_\delta}=\omega_1^N
              \ \le\ \eta_N\ \le\ (2^\mu)^N\ <\delta .
 \tag{4}
\]

最左界来自实数相同及可数良序的编码。对右界，在 \(N\) 中将 \(U\) 的传递闭包编码为 \((2^\mu)^N\) 上的带根良基外延关系，再以绝对的序数配对编码为子集。若该码属于 \(K_\delta\)，相同的 Mostowski 坍塌会把 \(U\) 送回 \(K_\delta\)。最后，若 \(\eta_N\) 在 \(K_\delta\) 可与较小序数等势，可由该双射把差异拉回。若仅在 \(N\) 被较小的无穷序数枚举，该枚举在较小序数上给出序型为 \(\eta_N\) 的良序。其关系码按最小性已在 \(K_\delta\)，仍会使 \(\eta_N\) 在 \(K_\delta\) 失去基数性。故两边均认它为基数。

式 (3) 与 \((\delta,\omega_2^{D^*_\delta})\) 内的外部共尾列对应两个构造要求。前一个来自 \(N\) 内部的大基数，后一个来自其相对 \(V\) 的覆盖。一个扩张若保留 \(K_\delta\) 的整个 \(\mathcal P(\delta)\)，就会保留其整个 \(V_\delta\)：\(\delta\) 同样强不可达，所有这段内的集合均由 \(\delta\) 以下的序数关系编码。这样的扩张能实现若干高处共尾列，却不能提供 (3)。要取得完整种子，必须允许在 (4) 的区间中加入确实新的子集，同时保住已经确定的实数。[原宇宙中的保幂集共尾列](ULTIMATE_L_ROWS.md)

## 稳定秩段有多少进入实际见证

对普通 10.5 见证，由 (2) 已有 \(V_\delta^J\subseteq N\)。Neon 指出的端点论证还能给出
\[
       V_{\delta+1}^J\subseteq N,\qquad
       H^J((\delta^+)^J)\subseteq N .
       \tag{5}
\]
给 \(a\in V_{\delta+1}^J\)，有 \(a\subseteq V_\delta^J\subseteq N\)。对 \(N\) 中任一在 \(V\) 大小小于 \(\delta\) 的测试集 \(b\)，其落在 \(V_\delta\) 中的元素有共同秩界 \(\beta<\delta\)。\(a\cap V_\beta^J\in V_\delta^J\subseteq N\)，与 \(b\) 相交即得 \(a\cap b\in N\)。由 \(\delta\)-逼近得 \(a\in N\)。特别 \(\mathcal P^J(\delta)\subseteq N\)，故每个在 \(J\) 内遗传大小至多 \(\delta\) 的集合，均可由已在 \(N\) 的序数关系码恢复。

在一个有文献来源的更强假设下，包含能达到全部高度。若此 \(N\) 也为 \(\delta\) 超紧的**弱扩张子模型**，则
\[
                            J\subseteq N .                         \tag{6}
\]
这里需要每个长度都有一个集中在 \(N\) 的正规细超紧测度，其迹属于 \(N\)。Woodin 2026 注 8.52 讨论了从逼近、覆盖与泛型性推出这一额外条件的困难。[Woodin 2026，定义 8.27、注 8.44、8.52](https://doi.org/10.1007/s11537-026-2541-4)

给定任意所需高度 \(\alpha\)，固定一个小于 \(\delta\) 的超紧基数 \(\kappa\)，取 \(\theta\) 高于 \(\alpha,|V_{\kappa+1}|\)。再取高于该坍塌的 Woodin 基数的极限 \(\gamma\)，以及大于 \(|V_{\gamma+\omega}|\) 的基数 \(\zeta\)。用弱扩张子性质在 \(\zeta\) 取测度，记嵌入为 \(j:V\to M\)。则 \(M^\zeta\subset M\)，故两个宇宙在 \(V_{\gamma+\omega}\) 一致；\(M\) 也认为 \(\kappa\) 超紧、有真类 Woodin 基数且 \(\gamma\) 是它们的极限。作同一次 \(\mathrm{Coll}(\omega,\theta)\) 坍塌。两边的 \(V_\gamma[G]\) 与实数相同，由封闭定理 6.18(2)，两边的全体普遍 Baire 实集也相同。由这些相同的集合及全部序数形成的相对 \(L\) 逐层绝对。因此 \(M\) 算出的 \(J\) 与原 \(J\) 在 \(V_\alpha\) 上一致。由 (2) 的包含经 \(j\) 传递，以及 \(j(\delta)>\zeta\)，得到 \(J\cap V_\alpha\subseteq j(N)\)。[Woodin 2026，定理 6.18(2)](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=28)

最后把 \(j(N)\) 的这份资料拉回 \(N\)。种子 \(j[\zeta]\in j(N)\)，这是正规性和集中性。给 \(a\in N\cap\mathcal P(\zeta)\)，在 \(j(N)\) 取 \(j(a)\cap j[\zeta]\)，按种子的递增枚举拉回就得到 \(a\)；同样的编码给 \(H^N((\zeta^+)^N)\subseteq j(N)\)。反过来对 \(a\in j(N)\cap\mathcal P(\zeta)\)，每个小测试 \(b\in N\) 可先截到 \(\zeta\)。它及其递增枚举均在 \(j(N)\)，其中枚举的定义域小于 \(\delta\)。把 \(a\cap b\) 拉回，得到的有界于 \(\delta\) 的子集落在 \(j(N)\cap V_\delta=N\cap V_\delta\)。用原枚举送回并作 \(\delta\)-逼近，得 \(a\in N\)。以上两向是 Neon 给出的种子计算。对 \(J\cap V_\alpha\) 中的元素，在 \(j(N)\) 中取其传递闭包的良序关系码。其序型小于 \(\zeta\)，因为该闭包的实际势至多 \(|V_\alpha|<\zeta\)。已经证明的幂集包含将此码送回 \(N\)，结论 (6) 即得。

## 给派生 HOD 添加任意一个序数集以后的全高障碍

**定理 2。** 设背景 \(V\) 中有真类多个可测基数。给 \(V\) 的任一个集合泛型扩张 \(W\) 及 \(X\in W\) 的任一个序数集。若 \(N\subseteq V\) 有某个固定正规不可数阈值的逼近和覆盖，则 \(N\nsubseteq L[X]^W\)。更具体地说，对所有充分大的 \(V\)-奇异基数 \(\gamma\)，在 \(N\) 中存在双射
\[
                  \gamma\ \longleftrightarrow\
                          (\gamma^+)^{L[X]^W}
                  \qquad\text{且每条这样的双射都在 }L[X]^W\text{ 之外。}
\]

**证明。** 在 \(W\) 取可测基数 \(\mu>\operatorname{rank}(X)\)，可取高于原强迫的大小，因为小强迫保持更高的可测基数。在 \(W\) 中沿其一个正规测度迭代，记良基迭代体为 \(M_i\)，临界序列为 \(\mu_i\)。每个 \(W\)-基数 \(\nu>2^\mu\) 都满足 \(\mu_\nu=\nu\)。为见此，\(\mu_i\) 以下每个序数由有限个 \(i\) 以下的临界点及一个 \(W\) 中的函数 \(\mu^n\to\mu\) 表示。这个表示在后继步把新超幂坐标附到原来的有限支撑，在极限步取某个先前的代表；当值小于 \(\mu_i\) 时由 Łoś 定理把代表的取值截入 \(\mu\)。因此对每个 \(i<\nu\)，\(|\mu_i|^W\le\max(2^\mu,|i|^W)<\nu\)。在极限 \(\nu\) 取严格递增临界序列的上确界即得等式。[Kunen，正规测度迭代与有限支撑表示](https://doi.org/10.1016/0003-4843(70)90013-6)

在 \(M_\nu\) 中 \(\nu\) 可测，且 \(X\) 被原嵌入固定，故 \(L[X]^W\subseteq M_\nu\)。因而 \(\nu\) 在 \(L[X]^W\) 中强不可达。对充分大的 \(V\)-奇异基数 \(\gamma\)，\(W\) 保持其后继且 \((\gamma^+)^V>2^\mu\)。取 \(\nu=(\gamma^+)^V\)，可知 \(\gamma<(\gamma^+)^{L[X]^W}<\nu\)。而 \(N\) 有 \((\gamma^+)^N=\nu\)，所以在 \(N\) 中可以选择所述双射。在 \(L[X]^W\) 中它会坍塌后继基数。∎ [Woodin 2026，定理 8.10](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=44)

应用到本题，Woodin 证明在 \(\mathrm{AD}^++V=L(\mathcal P(\mathbb R))\) 下，HOD 等于某个 \(L[Z]\)，其中 \(Z\subseteq\Theta\)。因此对任何序数集 \(b\)，完整的 \(K_\delta[b]\) 等于 \(L[Z,b]\)。即使 \(b\) 实现了保实数的整条双射，定理 2 仍为其给出任意高处的大基数后继误算。也可把任意集合多个共同实现的派生基和额外序数参数用一个选择公理下的良基关系编码成 \(X\)，对其相对可构造闭包作同一检验。这里限制的是从既定集合参数出发的可构造运算。由种子 \(s\) 在整个背景 \(V\) 中定义见证时，公式还可读取各个更高的 \(V_\theta\)；单高度定理正是这样使用 \(s\)。[Ikegami–Trang 述 Woodin 定理 2.1](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=4) · [种子如何在更高背景秩段中延拓](ULTIMATE_L_LOCAL.md)
