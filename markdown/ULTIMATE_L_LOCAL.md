# Ultimate L 的有界反射与局部延拓

工作背景为 ZFC。固定背景宇宙 \(V\) 的一个可拓基数 \(\delta\)。要构造的 \(N\) 是含全部序数的传递 ZFC 内模型。Woodin 2026 猜想 10.5 要求 \(N\) 相对于 \(V\) 具备 \(\delta\)-逼近、覆盖和泛型性，并在 \(N\) 内满足定义 9.1。下面的归约针对这一版本。可拓性给出 \(\delta\) 超紧以及真类多个 Woodin 基数。所用的两种反射分别发生在背景宇宙与候选内模型中。[Woodin，定义 8.2、8.50、9.1，猜想 10.5，引理 7.13–7.14](https://doi.org/10.1007/s11537-026-2541-4)

## 一　固定实数资料时，HOD 的反射可以在一个集合里计算

给定 \(r,A\in V_\delta\)，其中 \(r\) 为一族实数，\(A\subseteq r\)。用 \(D=L(A,r)\) 表示从这两个集合及其传递闭包生成的相对可构造宇宙。写 \(D_\delta=L_\delta(A,r)\)。HOD 总按纯成员语言在相应结构内部计算。

**引理 1**　在背景的 \(\delta\) 超紧时，

\[
D_\delta=D\cap V_\delta\prec D,\qquad
\operatorname{HOD}^{D_\delta}
 =\operatorname{HOD}^{D}\cap V_\delta
 \prec\operatorname{HOD}^{D}.
\]

**证明**　给定任意高度 \(\xi\)，超紧性给出良基超幂 \(j:V\to Q\)，临界点为 \(\delta\) 且 \(j(\delta)>\xi\)。\(Q\) 传递、含全部序数，\(j\) 固定 \(A,r\)。相对构造层的递归和集合结构的满足关系绝对，所以对每个序数 \(\alpha\)，\(L_\alpha(A,r)^Q=L_\alpha(A,r)^V\)。逐公式相对化说明 \(j\) 在 \(D\) 上给出从 \(D\) 到 \(D\) 的初等嵌入。

若 \(x\in D\cap V_\delta\)，令 \(\gamma\) 为 \(x\) 首次出现的构造层号。上述绝对性和 \(j(x)=x\) 给出 \(j(\gamma)=\gamma\)。选 \(j(\delta)>\gamma\) 即得 \(\gamma<\delta\)。反向包含由基的秩和 \(\delta\) 的不可达性得出。再固定 \(D\cap V_\delta\) 中的有限参数。若一个存在式在 \(D\) 成立，满足它的见证有最小秩 \(\rho\)。\(\rho\) 在 \(D\) 内由这些参数定义，也被每个上述嵌入固定，故 \(\rho<\delta\)。Tarski–Vaught 判据给出第一个初等关系。纯语言里的 HOD 有统一的一阶定义，对定义及任意相对化公式应用初等性便得第二个。这里实际只用了临界点相同、临界像无界，且目标对所用相对构造层正确的一族嵌入。∎

对传递 ZFC 结构 \(K\)，记

\[
 S(K)=\{n\in\omega:\exists\eta\in\mathrm{Ord}^K\
                       (V_\eta^K,\in)\models\varphi_n\}.
\]

其中 \(\varphi_n\) 遍历纯集合论句子。定义用集合结构的满足关系，同时处理全部句子，无需真类真值谓词。对参数 \(A,r\) 定义实数

\[
 W_\delta(A,r)=S\bigl(\operatorname{HOD}^{\,L_\delta(A,r)}\bigr).
\]

引理 1 给出 \(W_\delta(A,r)=S(\operatorname{HOD}^{L(A,r)})\)。若 \(r=\mathbb R^N\)、\(A\in N\)，则 \(L(A,r)^N=L(A,r)^V\)。此等式容许 \(r\) 严格小于 \(\mathbb R^V\)。决定 \(A\) 是否 universally Baire 的宇宙仍是 \(N\)。

## 二　一个高度上可以检查什么

取 \(V\) 中强不可达的 \(\theta>\delta\)。局部输入为集合 \(M\subseteq V_\theta\)，要求 \(M\) 传递、满足 ZFC，且 \(\mathrm{Ord}\cap M=\theta\)。以下都是关于集合的条件。

1. 在 \(M\subseteq V_\theta\) 上检查 \(\delta\)-覆盖和逼近。覆盖把每个 \(V_\theta\) 中大小小于 \(\delta\) 的 \(u\subseteq M\) 装入同样小的 \(v\in M\)。逼近要求每个 \(X\in V_\theta\)、\(X\subseteq M\)，若对所有小 \(v\in M\) 都有 \(X\cap v\in M\)，便有 \(X\in M\)。大小取背景基数。
2. 对每个 \(\beta<\delta\) 和 \(\sigma\subseteq\beta\)，检查存在 \(\mu<\delta\)、\(M\) 中以 \(\mu\) 为底集的偏序 \(P\)、\(V\) 中的滤子 \(g\subseteq P\)，以及 \(a\in M\)、\(a\subseteq\beta\times\mu\)。要求 \(g\) 遇到 \(M\) 中 \(P\) 的每个稠密子集，且 \(\sigma=\{\alpha<\beta:\exists p\in g\ ((\alpha,p)\in a)\}\)。
3. 令 \(r=\mathbb R^M\)，\(\Gamma_M=\{A\in M:M\models A\subseteq\mathbb R\text{ 且 }A\text{ universally Baire}\}\)。检查

\[
                S(M)\ \subseteq\ \bigcup_{A\in\Gamma_M}W_\delta(A,r).
                \tag{1}
\]

第 2 项就是 \(\delta\)-泛型性的有界写法。每个大小小于 \(\delta\) 的内部偏序在 \(M\) 中同构于某个序数 \(\mu\) 上的偏序。此 \(\mu\) 的外部基数小于 \(\delta\)，故 \(\mu<\delta\)。对 \(\sigma\subseteq\beta\) 的任一名字，取强迫每个 \(\check\alpha\) 属于该名字的条件，得到上述 \(a\)。反向用 \(a\) 组成名字即可。所有相关名字编码、稠密子集和滤子的秩都小于 \(\delta\)。\(\delta\) 正则保证定义 8.50 中的小子集有界。因此同一 \(M\cap V_\delta\) 的不同延拓共享此项的真值。

第 3 项在截短时有确定的方向。设 \(M'=V_\gamma^M=M\cap V_\gamma\)，\(\delta<\gamma<\theta\) 在 \(V\) 中强不可达。则 \(S(M')\subseteq S(M)\)，且 \(\Gamma_M\subseteq\Gamma_{M'}\)。后一个包含可用 universally Baire 的拓扑定义检查。对 \(M'\) 中的空间及连续函数，判别连续性、紧 Hausdorff 性和逆像是否具有 Baire 性，只涉及这些底集的子集、开集和可数列。两结构在这些集合上有相同的幂集与可数列。因此一项具体拓扑反例一旦出现，就在更高的完整秩段内继续成立。两边的 \(r\) 和 \(W_\delta(A,r)\) 相同。(1) 遂随截短保存。

## 三　不预选相容族的拼合

**局部唯一性**　同一不可达高度 \(\theta>\delta\) 上，满足第 1 项的两个结构 \(M_0,M_1\)，若有相同的

\[
                         s=M_i\cap H^V(\delta^+),
                         \tag{2}
\]

则 \(M_0=M_1\)。这使用 Hamkins 的逼近覆盖唯一性思想，以下给出集合高度上的证明。[Woodin，定理 8.15、8.19](https://doi.org/10.1007/s11537-026-2541-4)

固定 \(\alpha<\theta\) 和小集 \(b\subseteq\alpha\)。交替在两边取覆盖，建长 \(\delta\) 的递增链，使两边选的项都共尾。每一步覆盖此前所有项与 \(b\) 的并，再与 \(\alpha\) 相交。每步大小小于 \(\delta\)。总并 \(c\) 大小至多 \(\delta\)，且 \(c\in M_0\cap M_1\)。事实上对 \(u\in M_i\) 小，\(u\cap c\) 都在链的某一步已经收齐，故等于 \(u\) 与某个此后来自 \(M_i\) 的项之交，适用逼近。所有对象都留在 \(V_\theta\)。

令 \(X\in M_0\) 为 \(\alpha\) 的子集。对每个小 \(b\in M_1\) 可先截到 \(\alpha\)，再取上述 \(c\)。其递增枚举在两边相同。\(X\cap c\) 在此枚举下的原像是某个 \(\xi<\delta^+\) 的子集，属于 (2)，故 \(X\cap c\in M_1\)。这给出 \(X\cap b\in M_1\)，由逼近得 \(X\in M_1\)。对称性给出两边有相同的序数子集。每个集合的传递闭包可在各自模型内编码成序数上的带根良基外延关系。使用绝对的序数配对和 Mostowski 坍塌，恢复原集合，得两结构相同。∎

**截短**　强不可达 \(\gamma\in(\delta,\theta)\) 在 \(M\) 内仍强不可达，且 \(V_\gamma^M=M\cap V_\gamma\) 满足 ZFC。第 1 项传到这个秩段。给小 \(u\) 取高处覆盖，再与 \(V_\gamma^M\) 相交，正则性使截后的覆盖有界于 \(\gamma\)。对低处待逼近的 \(X\)，每个高处的小测试集也可作同样的截短。种子 (2) 随截短保持。

**定理 2**　下列两件事等价。

- 在 \(V\) 有猜想 10.5 所要求的见证 \(N\)（此处指固定背景中的存在断言）。
- 对每个序数 \(b\)，有不可达 \(\theta>b,\delta\) 和一个通过第 1–3 项的 \(M\subseteq V_\theta\)，其中有 \(M\) 的 Woodin 基数 \(\kappa>b\)。

正向取 \(N\cap V_\theta\)，令 \(\theta\) 超过选定的一个 \(N\)-Woodin 基数及 \(b\)。基础条件随截短保存，(1) 由引理 1 和全局反射给出。Woodin 性可局部检查，例如对每个 \(A\subseteq V_\kappa\) 用 \(V_\kappa\) 内的短扩张子检验小于 \(\kappa\) 的强度。两个含 \(V_{\kappa+\omega}^N\) 的完整秩段作相同判断。

反向，所有可能的 \(s\) 属于同一个集合 \(\mathcal P(H^V(\delta^+))\)。若每个种子可达的 \(b\) 有界，由替代公理取这些界的上确界便与前提矛盾。固定一个使 \(b\) 无界的 \(s\)。对每个不可达 \(\gamma>\delta\)，从任意更高的该种子见证切下 \(M_\gamma\)。截短与局部唯一性保证所有切法一致。类 \(N=\bigcup_\gamma M_\gamma\) 从 \(s,\delta\) 一阶可定义，且 \(N\cap V_\gamma=M_\gamma\)。

详查 ZFC 时，任给 \(\beta\)，\(N\cap V_\beta\) 是某个更高 \(M_\gamma\) 内的集合 \(V_\beta^{M_\gamma}\)，故属于 \(N\)。对分离或替代的一个公式，将量词相对化到可定义的 \(N\)，用 \(V\) 中的反射定理取包含输入的正确高度 \(\beta\)。替代时先用 \(V\) 的替代界定值域。在更高的 \(M_\gamma\) 里对集合结构 \(N\cap V_\beta\) 计算满足关系，就得到所需集合。其余闭包与选择由完整秩段直接给出。覆盖和逼近也逐集传回 \(N\)。对逼近，先取高度容纳待测 \(X\)，所有该高度内小测试集的交若在 \(N\)，便已在同一秩段。第 2 项从共同底段传回。见证中的 \(\kappa>b\) 因秩局部性仍是 \(N\) 的 Woodin 基数，故它们无界。

最后，\(\Gamma_{M_\gamma}\) 沿不可达高度递减，交集恰为 \(\Gamma_N\)。一个 \(N\) 内的拓扑反例有秩，包含它的任意充分高秩段都能看见它。同一 \(r\) 的全部候选 \(A\) 构成集合，对每个最终被排除的 \(A\) 取首次排除的高度，再取上确界，故 \(\Gamma_{M_\gamma}\) **最终恒等于** \(\Gamma_N\)。给 \(n\in S(N)\)，取超过这一界和首个秩见证的高度。由 (1) 得 \(A\in\Gamma_N\) 且 \(n\in W_\delta(A,r)\)。引理 1 将其送到定义 9.1 所需的 HOD。这个步骤说明随高度变化的 \(A\) 怎样处理。∎

定理给出由统一的集合谓词重建见证的公式。若能在 ZFC 加“\(\delta\) 可拓”中证明第二项，便得到猜想要求的可证性。当前缺口是怎样实际产生无界多个通过检验的 \(M\)。逼近、覆盖的唯一性只在已经取得的同一种子切片之间起作用。

## 四　可拓嵌入把一个高度的结构延拓到全高

**定理 3**　设 \(\omega<\mu<\delta\)，\(\mu\) 在 \(V\) 中正则。以下两项等价。

1. 有 10.5 的见证 \(N\)，且它在 \(\mu\) 处也有逼近和覆盖。
2. 有传递 ZFC 集合 \(M\subseteq V_\delta\)，高度恰为 \(\delta\)。在 \(M\subseteq V_\delta\) 上有 \(\mu\)-逼近和覆盖，\(M\) 通过第二节第 2 项关于 \(\delta\) 的偏序检验，且 \(M\models V=\mathrm{Ultimate}\text{-}L\)。

这个等价式把一个带较小逼近阈值的构造问题下放到了 \(\mathcal P(V_\delta)\)。右端的反射可直接按 \(S(M)\)、\(\Gamma_M\)、\(W_\delta\) 检查，内部 Woodin 基数还须在 \(\delta\) 下无界。

**证明**　先只给出 \(M\) 与 \(\mu\)-逼近、覆盖。\(s=M\cap H^V(\mu^+)\) 本身属于 \(V_\delta\)。给定任意界 \(b\)，选 \(\zeta>b,\delta+\omega\)，取一个可拓嵌入

\[
 j:V_{\zeta+1}\longrightarrow V_{j(\zeta)+1},\qquad
 \mathrm{crit}(j)=\delta,\qquad j(\delta)>\zeta .
\]

\(M,V_\delta\) 均属于定义域，且 \(j(\delta)\) 在背景中强不可达。关于 \((V_\delta,M)\) 的上述两个集合条件传给 \((V_{j(\delta)},j(M))\)。目标中出现的是实际的背景秩段，其子集量词在更高的 \(V_{j(\zeta)+1}\) 中完整。又 \(j(\mu)=\mu,\ j(s)=s\)。集合满足关系给出按包含的 \(M\prec j(M)\)，因为 \(j\) 逐点固定 \(M\) 的元素。按第三节的唯一性以 \(\mu,s\) 拼合所有这些延拓，得到可定义的 ZFC 内模型 \(N\)，\(N\cap V_\delta=M\)，\(V_{j(\delta)}^N=j(M)\)。若一开始已有满足第 1 项的全局模型，从它取 \(M=V_\delta^N\) 再作此构造，唯一性同样给回原模型。

这座延拓有下列三个可直接验证的性质。

- \(S(N)=S(M)\)。一个在 \(N\) 中存在的秩见证落入某个充分高的 \(j(M)\)，在该模型中仍见证同一句。由 \(M\prec j(M)\) 回到 \(M\)。逆向沿完整秩段的包含成立。这一论证也允许原句带 \(M\) 中的固定参数。
- \(\Gamma_N=\Gamma_M\)。所有实集已落入 \(M\)。若某个 \(A\) 在 \(N\) 中有违反 universally Baire 的具体空间与函数，则一个足够高的 \(j(M)\) 看见这项违反，由初等性回到 \(M\)。反方向用第二节的截短。对 \(A\in\Gamma_M\) 的目标见证在 \(M\) 内由 \(L_\delta(A,\mathbb R^M)\) 计算，引理 1 已将它与 \(N\) 的目标逐句对齐。
- “有真类多个 Woodin 基数”在 \(M,N\) 中等价。若 \(M\) 满足此句，每个 \(j(M)\) 也满足，在无界高度给出任意高的 Woodin 基数，其性质对完整秩段绝对。反过来，给 \(\alpha<\delta\)，取 \(N\) 中高于 \(\alpha\) 的 Woodin 基数，放入一个够高的 \(j(M)\)，再将“存在高于 \(\alpha\) 的 Woodin 基数”传回 \(M\)。

因此定义 9.1 在 \(M,N\) 中等价。以上论证只逐项传输本题用到的真值。把所有 \(j(M)\) 看作相互初等的链会需要额外论证。全局 \(N\) 的 \(\mu\)-逼近和覆盖由拼合给出，Hamkins–Reitz 的上推引理给出所需的 \(\delta\)-逼近和覆盖。第二节的小偏序判据在同一底段 \(M\) 上决定 \(\delta\)-泛型性。两方向俱得。∎ [Woodin，引理 8.9](https://doi.org/10.1007/s11537-026-2541-4)

**边界与实例**　取全宇宙的底段 \(V_\delta\)，延拓给回 \(V\)。更有区分力的实例是小强迫地模型。设 \(V=P[c]\)，\(c\) 是在 ZFC 地模型 \(P\) 上加入的一个 Cohen 实，\(\delta\) 在扩张中可拓。取 \(\mu=\omega_1^V\)，小强迫给出 \(\mu\)-逼近、覆盖。输入 \(P\cap V_\delta\) 经上述唯一延拓给回真子类 \(P\)。任意有界 \(\sigma\subseteq\delta\) 已由同一 Cohen 强迫捕获。若 \(P\models\neg\mathrm{CH}\)，则 \(P\) 通不过 Ultimate L 反射，这给出了能延拓、能捕获泛型、却过不了内部公理的实际情形。可在有可拓基数的地模型中先用大小小于 \(\delta\) 的强迫使 CH 失败，再取上述一步。小强迫保持可拓性可由提升秩间可拓嵌入和强迫名字直接得到。[Hamkins，小强迫与逼近覆盖](https://arxiv.org/abs/math/0307229) · [Woodin，定理 9.3](https://doi.org/10.1007/s11537-026-2541-4)

若只能取得阈值 \(\mu=\delta\)，嵌入把阈值送到 \(j(\delta)\)，且种子 \(M\cap H^V(\delta^+)\) 不再由临界点逐点固定。定理 2 处理这个边界。能否仅由 \(\delta\) 可拓生产定理 2 所需切片，或在定理 3 的较强范围中生产一个通过内部公理的底段，均尚待解决。

## 五　原阈值也只须构造一个指定高度

记 \(C^{(2)}=\{\eta:V_\eta\prec_{\Sigma_2}V\}\)。可取 \(\eta\) 为其中严格大于 \(\delta^+\) 的第一个序数，再令 \(\tau\) 为严格大于 \(\eta\) 的第一个强不可达基数。Lévy 反射保证这样的 \(\eta\) 存在，背景的真类多个 Woodin 基数保证 \(\tau\) 存在。这两个高度的定义都独立于候选模型。

**定理 4**　对固定的可拓基数 \(\delta\)，限制 \(N\mapsto N\cap V_\tau\) 在下列两族之间给出一一对应。

- 满足 Woodin 2026 猜想 10.5 结论的全高见证。
- 高度 \(\tau\) 上通过第二节第 1、2、3 项的传递 ZFC 集合模型。

多个见证的可能性体现在不同的 \(s\)。描述每个见证的参数只需 \(s\in\mathcal P(H^V(\delta^+))\) 和 \(\delta\)。高度 \(\tau\) 的候选只检查 (1)，它的内部 Woodin 基数是否在 \(\tau\) 下无界可以留给延拓处理。

**证明**　固定 \(s\)，令 \(F(\delta,s)\) 表示在某个不可达高度 \(\gamma>\delta\) 上，无一个种子为 \(s\) 的模型通过三项检验。\(F\) 是背景中的 \(\Sigma_2(\delta,s)\) 性质。具体地，先存在量化 \(\gamma\) 以及构造到 \(\gamma+\omega\) 的完整累积层级。检查后继阶段确已包括所有子集只需一块无界全称量词。随后在这个秩段内检验 \(\gamma\) 的不可达性、遍历 \(V_\gamma\) 的全部子集，并执行三个集合检验。模型的 ZFC 句码、集合满足关系、偏序及稠密集、\(L_\delta(A,r)\) 与它的内部 HOD 都可在这一秩段内处理。特别地，没有把一个全局 HOD 真值谓词放入复杂度计算。

若 \(M\) 在 \(\tau\) 通过，取其种子 \(s\)。有 \(s\in V_\eta\)，因为 \(H^V(\delta^+)\subseteq V_{\delta^+}\)。若 \(F(\delta,s)\) 为真，\(\Sigma_2\) 正确性会在 \(V_\eta\) 中给出一个失败高度 \(\gamma<\eta\)。相应累积层级、不可达性和所有局部模型子集都按真实的集合计算。然而 \(M\cap V_\gamma\) 正是一个通过模型，矛盾。因此同一个 \(s\) 在每个不可达高度都有通过模型。

按第三节唯一拼合，得到 \(N\)，其中已有 \(\delta\)-逼近、覆盖、泛型性及定义 9.1 的反射条款。可拓性在 \(V\) 中给出真类多个 Woodin 基数；Hamkins 的下传定理保证每个高于 \(\delta\) 的背景 Woodin 基数在 \(N\) 中仍是 Woodin。此处 Hamkins 定义中对 \(a\in N\) 的“小于 \(\delta\)”与第二节一致，因为 \(N\) 有选择且 \(\delta\) 是背景基数，\(N\) 内的良序可检查这个大小。反方向由定理 2 的截短证明。局部唯一性说明限制与延拓互逆。∎ [Hamkins，推论 25](https://arxiv.org/pdf/math/0307229#page=18) · [Woodin，引理 7.14](https://doi.org/10.1007/s11537-026-2541-4)

**从一份切片能读回的资料**　若 \(M\) 在 \(\tau\) 通过且 \(N\) 为其延拓，则 \(\Gamma_M=\Gamma_N\) 且 \(S(M)=S(N)\)。例如若 \(A\in M\) 在 \(N\) 中有拓扑反例，则“存在不可达高度和种子为 \(s\) 的通过切片，其中已经出现此反例（对 \(A\) 的某个反例）”也是 \(\Sigma_2(\delta,s,A)\)。\(A\) 的秩小于 \(\delta\)。反射到 \(\eta\) 以下，再利用反例向上保存，便在 \(M\) 中排除了 \(A\)。秩段真句用相同论证反射其出现高度，反向由包含成立。

也可仅在 \(V_\eta\) 内考察所有低种子，保留那些在该结构的每个不可达高度 \(\gamma>\delta\) 都有通过切片的 \(s\)。所保留的恰是全局成功的种子。这里用的 \(\eta\) 是背景宇宙的正确秩段，其取得依赖反射定理。这个归约的剩余命题是证明 \(\mathcal P(V_\tau)\) 中确有通过三项的 \(M\)，或在具体背景中找出阻止每个 \(M\) 通过的原因。

## 六　把具体的生产任务移到临界点以下

定理 4 的 \(\tau\) 一旦确定，令 \(\lambda=\tau+\omega\)。Magidor 对超紧性的刻画给出

\[
 i:V_{\bar\lambda+1}\longrightarrow V_{\lambda+1},\qquad
 \operatorname{crit}(i)=\bar\delta,\quad i(\bar\delta)=\delta,\quad
 \bar\delta<\bar\lambda<\delta .
\]

在 \(V_{\lambda+1}\) 中，\(\tau\) 是 \(\lambda\) 以下最大的不可达基数，\(\lambda\) 是最大的序数。因此在源中有 \(\bar\tau\) 使 \(i(\bar\tau)=\tau\)，且 \(\bar\lambda=\bar\tau+\omega\)。三项局部条件的有界性给出下列等价式。

\[
\begin{split}
&\exists m\subseteq V_{\bar\tau}\quad
       m\text{ 在 }(\bar\delta,\bar\tau)\text{ 通过第二节三项}\\
&\hspace{35mm}\Longleftrightarrow\
 \exists M\subseteq V_\tau\quad
       M\text{ 在 }(\delta,\tau)\text{ 通过同三项}.
\end{split}
\]

每个左侧的 \(m\) 都在 \(i\) 的定义域中，故 \(M=i(m)\) 就是右侧所需的模型。反向由对存在句的初等性给出。源和目标都是完整的背景秩段，实际拥有各自被量化的全部子集。小端的 \(W_{\bar\delta}\) 直接作为集合公式计算，小端是否在整个 \(V\) 超紧无需先判定。这给出生产一个全高见证的具体途径，即先由大基数固定 \(i\)，再在其规定的 \(\bar\tau<\delta\) 寻找 \(m\in V_\delta\)，用 \(i(m)\) 的种子延拓。选出普通可数传递模型不能省去这份秩段与背景的初等对应；在 \(V_{\bar\lambda+1}\) 中看到的小基数性质也只相对于该高度。这里尚无对这些指定 \(\bar\tau\) 生产 \(m\) 的定理。[Woodin 2026，引理 8.28（Magidor）](https://doi.org/10.1007/s11537-026-2541-4)

## 七　可由一条共尾序列发现的局部障碍

设 \(\lambda>\delta^+\) 为极限基数，\(\operatorname{cf}^V(\lambda)<\delta\)，但 \(\lambda\) 在 \(\mathrm{HOD}_{V_\lambda}\) 中正则。取任意不可达 \(\theta>\lambda\)。高度 \(\theta\) 的同高传递 ZFC 模型 \(M\) 无法同时有 \(\delta\)-逼近、覆盖及内部 \(V=\mathrm{HOD}\)。

若有，由第三节的唯一性，\(M\) 从 \(\theta,\delta,s=M\cap H^V(\delta^+)\) 在 \(V\) 中可定义。这里 \(s\in V_\lambda\)。把 \(M\) 中的序数定义相对化到这个集合模型，得到 \(M\subseteq\mathrm{HOD}_{V_\lambda}\)。取 \(V\) 中一条长度小于 \(\delta\) 的 \(\lambda\)-共尾序列。覆盖给 \(b\in M\)，在与 \(\lambda\) 相交后仍共尾，且大小小于 \(\delta\)。其递增序型小于 \(\delta\)，在 \(\mathrm{HOD}_{V_\lambda}\) 仍是同一个序型，违反所给正则性。相同论证也适用于全高见证，因为它从种子可定义且由 Woodin 定理 9.3 在内部满足 \(V=\mathrm{HOD}\)。

若存在高于可拓基数的 exacting 基数 \(\lambda\)，它在 \(V\) 中可数共尾，而在 \(\mathrm{HOD}_{V_\lambda}\) 中正则。因而上述序列直接给出了阻碍。Aguilera、Bagaria、Lücke 的结论 6.8 还明确区分了数学宇宙中的失败与“能从可拓基数证明”的元数学主张。这个大基数组合的相容性是额外前提。定理 4 的普通通过切片没有内部 \(V=\mathrm{HOD}\) 要求，因此本段的局部结论专门针对带这项性质的切片。[Aguilera–Bagaria–Lücke，定理 2.10、结论 6.8](https://arxiv.org/html/2411.11568) · [Woodin 2026，定理 9.3](https://doi.org/10.1007/s11537-026-2541-4)
