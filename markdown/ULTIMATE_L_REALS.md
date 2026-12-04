# 从背景宇宙读出候选内模型的实数

固定 \(V\models\mathrm{ZFC}\) 和可拓基数 \(\delta\)。不用候选内模型作参数，在 \(V\) 中定义

\[
 T^V=\{x\in\mathbb R^V:\exists A\in\Gamma^\infty_V\
                   L(A,\mathbb R^V)\models x\in\mathrm{OD}\}.
\]

这里 \(\Gamma^\infty_V\) 是 \(V\) 中的 universally Baire 实集。对实数而言，OD 等价于 HOD。另一个可以预先指定的实数集用一次 Lévy 坍塌求得。取 \(G\subseteq\operatorname{Col}(\omega,{<}\delta)\) 为 \(V\)-泛型，\(r^*=\mathbb R^{V[G]}\)，令 \(D^*\) 是 \(V(r^*)\) 给出的派生模型，令

\[
                         Q_\delta=\mathbb R^{\,\mathrm{HOD}^{D^*}}.
\]

下文说明 \(Q_\delta\) 是地模型中的集合，且与 \(G\) 的选择无关。即使尚未得到任何候选，也有 \(Q_\delta=T^V\)，并且每个集合泛型扩张 \(V[g]\) 中的 \(T^{V[g]}\) 都是同一个集合。这个方向通过封闭定理和对薄实集的尺度树证明。[无须候选的等式及强迫不变性](ULTIMATE_L_REFLECTION.md#派生-hod-的实数恰好是背景可捕获的实数)

若 \(N\) 是 Woodin 2026 猜想 10.5 在这个背景的见证，还可确定 \(N\) 的实部：

\[
                  \boxed{\ \mathbb R^N=T^V=Q_\delta\ } .               \tag{1}
\]

这些等式确定了所有见证的实部及遗传可数部分。高于这部分的幂集仍需构造。推导把 Woodin 的共同派生模型定理和实数捕获定理，用在同一个 \(\delta\) 上。[Woodin 2026，定理 10.9，猜想 10.5](https://doi.org/10.1007/s11537-026-2541-4) · [Goldberg–Hathaway，引理 9.4、定理 2.18](https://arxiv.org/html/2505.01393v3)

## 内部 UB 见证怎样移到背景

先只设 \(P\subseteq V\) 是有全部序数的传递 ZFC 内模型，具有 \(\delta\)-泛型性。假设 \(P\) 内有真类 Woodin 基数，\(\delta\) 在背景中强不可达且 \(V_\delta\prec_{\Sigma_2}V\)。本节在这组较弱的条件下成立。

**小泛型扩张可同时捕获一整段资料。** 对任意 \(u\in V_\delta\)，用有界于 \(\delta\) 的序数集合编码 \(\mathrm{tc}(\{u\})\) 上带根的成员关系。在 \(V\) 中其大小小于 \(\delta\)。\(\delta\)-泛型性提供 \(P[h]\subseteq V\)，其中有编码，按良基外延关系坍塌就有 \(u\in P[h]\)。可以同时捕获有限批这样的对象，特别可以令 \(\mathbb R^V\in P[h]\)，此时双方有相同的实数。

固定 \(A\in\Gamma^\infty_P\)，在这种具有 \(V\) 的全部实数的扩张中令 \(C=A_h\) 为 \(A\) 的规范重解释。所有这种扩张给出同一 \(C\)。具体地，对两个扩张的强迫大小在 \(P\) 中取共同上界，再在 \(P\) 中选对两种强迫均绝对互补、代表 \(A\) 的一对树。对一个共同实数，它在每个扩张都落在一边。若两边的判断相反，两棵树同步实数投影的乘积树便在外部有分支。然而在 \(P\) 中该树良基，自带一个在 \(V\) 中仍有效的秩函数。因此两扩张逐实数给出相同判断。这里没有要求它们的泛型滤子能相互组合。

**\(C\) 在 \(V\) 中是 UB。** 若失败，取紧 Hausdorff 空间和到实数的连续函数，其逆像没有 Baire 性。存在这样的反例是带参数 \(C\) 的 \(\Sigma_2\) 陈述。可先取含所需对象及其幂集的一段完整累积层级，再作有界检验。空间的开覆盖、有限子覆盖、开集、无处稠密集合及其可数列都在足够高的有限或 \(\omega\) 秩余量内。由 \(V_\delta\prec_{\Sigma_2}V\)，在 \(\delta\) 以下已经有反例。用上一段的捕获法把一整段含该空间、函数及全部判别资料的 \(V_\beta\)，连同 \(\mathbb R^V\)，放进一个 \(P[k]\subseteq V\)，其中 \(\beta<\delta\)。在 \(P[k]\) 内，\(A_k\) 是 UB 原集合在集合强迫下的 UB 重解释，且它等于 \(C\)。其 Baire 性见证也在 \(V\) 中有效，矛盾。这个论证只对失败见证作反射。

由 Woodin 的泛型初等性，在 \(P[h]\) 有从 \(L(A,\mathbb R^P)\) 到 \(L(C,\mathbb R^V)\) 的初等嵌入，送 \(A\) 到 \(C\) 并逐个固定原实数。两个相对构造类的解释在含相应基及全部序数的传递宇宙中一致。于是若 \(x\in\mathbb R^P\) 在前者序数可定义，则在后者也序数可定义。这给出 \(T^P\subseteq T^V\)。Goldberg–Hathaway 在 HOD 及弱地模型中运用了重解释方法，这里以低秩资料的一次捕获处理 \(\delta\)-泛型性的假设。[Goldberg–Hathaway，注 1.8、事实 2.5、2.17、定理 2.18、命题 3.1](https://arxiv.org/html/2505.01393v3)

对 10.5 的见证 \(N\) 应用这一包含。\(N\models V=\mathrm{Ultimate}\text{-}L\) 给出 \(\mathbb R^N=T^N\)，故

\[
                              \mathbb R^N\subseteq T^V .              \tag{2}
\]

## 共同派生模型给出另一方向

以下三个步骤中，\(D^*\) 均为同一个派生模型。

1. **背景捕获的实数进入 \(Q_\delta\)。** 若 \(x\in T^V\)，取见证 \(A\)。Woodin 的泛型嵌入将其序数定义传到 \(L(A_G,r^*)\)，且固定 \(x\)。取 \(V\) 中对这次坍塌绝对互补的树来计算 \(A_G\)。\(V(r^*)\) 含树及全部 \(r^*\)，并满足 DC。对任一实数参数，若其中一棵截面树在此模型中无分支，它就在其中有秩函数，因此在 \(V[G]\) 仍无分支。由此 \(A_G\in V(r^*)\)。\(L(A_G,r^*)\models\mathrm{AD}^+\) 在两处计算相同，故 \(A_G\) 属于定义 \(D^*\) 的派生点类。\(D^*\) 本身满足 \(\mathrm{AD}^+\)。在它内部，同一 Wadge 秩上的实集相互连续等价，或与对方的补连续等价，连续归约均由实数编码。因此同一 Wadge 秩给出同一个 \(L(B,r^*)\)，可用这个序数在 \(D^*\) 中定义 \(L(A_G,r^*)\)。相对化 \(x\) 的定义，得 \(x\in Q_\delta\)。这一步对 \(N\) 的存在没有要求。[Woodin 2026，定理 5.7–5.8、6.15](https://doi.org/10.1007/s11537-026-2541-4) · [Goldberg–Hathaway，定理 2.18 及定理 4.4 的投影论证](https://arxiv.org/html/2505.01393v3)
2. **相同的 \(D^*\) 可从 \(N\) 上的坍塌计算。** 10.5 给 \(N\) 的三项接近性。定理 8.48 给出 \(\delta\) 在 \(N\) 中强紧。定理 9.17 给出 \(N\models\mathrm{UA}\)。由 UA 下强紧基数的分类，\(\delta\) 在 \(N\) 中超紧或是超紧基数的极限，两种情形均保证 \(\delta\) 是 \(N\) 的 Woodin 基数的极限。这也是 Woodin 在定理 10.10 证明末段使用的论证。故定理 10.9 的所有假设满足，\(N(r^*)\) 和 \(V(r^*)\) 在 \(\delta\) 的派生模型相同。使用对称坍塌的实现刻画，可在需要时到共同外层取 \(N\)-泛型 \(h\subseteq\operatorname{Col}(\omega,{<}\delta)^N\)。\(\delta\) 在 \(N\) 内不可达，故 \(\mathbb R^{N[h]}=r^*\)。固定基 \(N,r^*\) 的对称模型及其已算出的派生点类沿外层不变。这里用的是共同派生模型定理给出的相等关系。[Woodin 2026，定理 8.48、9.17、10.9–10.10](https://doi.org/10.1007/s11537-026-2541-4) · [Goldberg–Hathaway，第 4 节的刻画、观察 4.2](https://arxiv.org/html/2505.01393v3)
3. **同质性把 \(Q_\delta\) 中的每个实数送回 \(N\)。** 在 \(N[h]\) 中，\(r^*\) 是全部实数。对称模型 \(N(r^*)\) 和其派生模型从地模型谓词、\(\delta\) 及该实数全集统一定义。例如 \(N(r^*)\) 可按带集合基的相对构造理解，对 \(N\) 中的序数编码取并。地模型谓词在强迫语言中可以使用固定的地模型参数，由地模型定义定理统一恢复。于是 \(x\in Q_\delta\) 的序数定义，在 \(N[h]\) 中只需地模型参数与序数。坍塌弱齐性使这一定义（含唯一性）及所定义实数的每一位都由顶条件决定，在 \(N\) 中按强迫关系分离即得 \(x\in N\)。同一论证用于原地模型 \(V\)，还表明 \(Q_\delta\subseteq\mathbb R^V\)。其成员条件有统一定义，用分离得到整个集合，并由齐性得出它与最初 \(G\) 的选择无关。[Fuchs–Hamkins–Reitz，地模型的统一参数定义，定理 6](https://doi.org/10.1016/j.apal.2014.11.004)

第 1、3 步给 \(T^V\subseteq Q_\delta\subseteq\mathbb R^N\)，与 (2) 合得 (1)。相对化到 \(D^*\) 的论证只用实集及其 Wadge 秩。尚未给出一般高秩 \(x\in N\) 的这种捕获。

## 无须预设见证的 ZFC 内模型

同质性的结论还确定了整个 \(K_\delta=\mathrm{HOD}^{D^*}\)。给定 \(x\in K_\delta\)，在这个 ZFC 模型中把其传递闭包编码成序数上的带根良基外延关系。可选一个属于 \(K_\delta\) 的序数集代码 \(e\)，它在 \(D^*\) 中是 OD。上一步逐位决定实数的论证对任意序数集同样有效，故 \(e\in V\)，坍塌得 \(x\in V\)。对有 10.5 见证的情形，在 \(N[h]\) 中对同一 \(e\) 再作一次同质性论证，得 \(x\in N\)。

这个类可在 \(V\) 中直接定义。给 \(x\in V\)，以坍塌的顶条件是否强迫 \(\check x\) 属于上述派生 HOD 判定其成员资格。强迫语言中对称模型按地模型和全部新实数计算，地模型使用在所有这些泛型中同一的规范地模型参数。弱齐性使每个这样的断言都由顶条件决定。因此所定义的类在每个坍塌扩张中等于相应的派生 HOD，并在 \(V\) 中构成含全部序数的传递 ZFC 内模型。这里 \(K_\delta\) 是已有的派生模型 HOD 构造，本记录用它给出所有见证的公共下界。具体得到

\[
 K_\delta\subseteq N,\qquad H^{K_\delta}_{\omega_1}=H^N_{\omega_1},
 \qquad K_\delta\cap H^V(\delta^+)\subseteq N\cap H^V(\delta^+).
\]

中间的等式按各模型自己的 \(\omega_1\) 读取，由共同实数编解码得到。因此 \(L(T^V)\) 在这些模型中也逐层相同。

## 覆盖在哪些序数上迫使候选超出这个公共内模型

置 \(\lambda=(\omega_2)^{D^*}\)。它是由坍塌定义的一个固定地模型序数，且

\[
 \delta<\lambda<(\delta^+)^V,\qquad
 \sup\{\gamma\in(\delta,\lambda):
       K_\delta\models\text{“}\gamma\text{ 正则”},\
       \operatorname{cf}^V(\gamma)<\delta\}=\lambda .                \tag{3}
\]

**证明。** \(D^*\) 与 \(V[G]\) 有相同实数，所以 \((\omega_1)^{D^*}=\delta\)。在 \(D^*\) 中用实数编码可数良序，得到 \(r^*\) 到 \(\delta\) 的满射。Moschovakis 编码引理再给出到 \(\mathcal P(\delta\times\delta)\) 的满射。取其中带有指定底集的良序之序型，可满射到 \(\lambda\)。于是 \(\lambda<\Theta^{D^*}\)。坍塌在 \(V\) 中大小为 \(\delta\) 且满足 \(\delta\)-链条件， nice 实数名字至多有 \(\delta\) 个，故 \(|r^*|^{V[G]}=\delta\)。\(\delta^+\) 保存，从而 \(\lambda<(\delta^+)^V\)。[Moschovakis 编码引理及幂集推论](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/size-of-pieces-in-decompositions-into-the-first-uncountable-cardinal-many-pieces/55241881F18383BAD1E30856BBE86E71)

仍在 \(D^*\) 中，记 \(K=\mathrm{HOD}^{D^*}\)。在 \(K\) 内取一个双射，从序数 \(\zeta\) 枚举 \(\mathcal P^K(\lambda\times\lambda)\)。对 \(\lambda\) 再次用编码引理，得到从 \(r^*\) 到 \(\mathcal P^{D^*}(\lambda\times\lambda)\) 的满射。把不在子族中的项改为默认值，可见 \(r^*\) 也满射到 \(\zeta\)。将上述枚举的成员表记作序数集 \(Z\in K\)（用序数配对编码），故 \(L[Z]\subseteq K\)，且每个 \(K\) 中的 \(\lambda\times\lambda\) 子集均属于 \(L[Z]\)。

在 \(D^*\) 中选 \(C\subseteq r^*\) 编码这份表和到 \(\lambda,\zeta\) 的满射。可用两个实数预良序编码相应商序数，再按这两个满射拉回成员表，三项用自然数作标记。因此 \(L(C,r^*)\) 能恢复 \(Z\)，还看到 \(\lambda<\Theta^{L(C,r^*)}\)。\(\lambda\) 在该内模型仍是基数，\(\mathrm{AD}^+\) 向含相同实数的这一内模型传递。现在把 Woodin 2017 注 7.23 用于 \(L[Z]\subseteq L(C,r^*)\)。在 \(\lambda\) 以下共尾多个 \(\gamma\) 在 \(L[Z]\) 强不可达，在 \(L(C,r^*)\) 可数共尾。任何 \(K\) 中从更小序数到 \(\gamma\) 的共尾函数或见证其非基数的函数，都可由 \(\lambda\times\lambda\) 的子集编码，故也会落入 \(L[Z]\)。所以这些 \(\gamma\) 在 \(K\) 仍正则。在 \(V[G]\) 中已有可数共尾列。地模型中若共尾性至少是 \(\delta\)，则 \(\delta\)-链条件不可能加入这样的列，故 \(\operatorname{cf}^V(\gamma)<\delta\)。这就证明了 (3)。[Woodin，注 7.23](https://doi.org/10.1017/bsl.2016.34) · [Woodin 的 \(\mathrm{AD}^+\) 向下传递，定理 3.11](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=8)

**给种子的具体要求。** 对 (3) 中的任意 \(\gamma\)，取其在 \(V\) 中一条长度小于 \(\delta\) 的共尾列。\(K_\delta\) 的小集合无法覆盖它，否则将覆盖与 \(\gamma\) 相交，其递增序型小于 \(\delta\)，违反 \(K_\delta\) 的正则性。因此 \(K_\delta\) 本身在 \(\lambda\) 以内已经失去 \(\delta\)-覆盖。任何 10.5 见证 \(N\) 都必须含一个 \(b\subseteq\gamma\)，满足 \(\sup b=\gamma\)、\(\operatorname{otp}(b)<\delta\)。这样的 \(b\) 属于 \(H^V(\delta^+)\cap N\)，且不属于 \(K_\delta\)。于是 \(K_\delta\subsetneq N\)，并且指定高度测试的种子中必须增加的集合已经定位到了 \((\delta,\lambda)\) 内共尾多个序数。取这些集合的任意普通集合强迫扩张作为最后的 \(N\)，还会与 \(N\) 内的地模型公理冲突。[Woodin 2026，定理 9.3](https://doi.org/10.1007/s11537-026-2541-4)

## 首个不能统一选择的高度

设 \(J\) 是 \(\lambda\) 以下满足 \(\operatorname{cf}^V(\gamma)<\delta\) 的非零极限序数。它在 \(D^*\) 内恰为可数共尾的那些序数。一个方向用坍塌的 \(\delta\)-链条件。另一个方向，地模型中长度小于 \(\delta\) 的共尾列在 \(V[G]\) 可数，且 \(V[G]\) 的每条 \(\lambda\) 上的可数列都属于 \(D^*\)。后一事实可固定 \(D^*\) 中一个从 \(r^*\) 到 \(\lambda\) 的满射，在外层为每项选择实数原像，将该可数列编码为一个实数，再在 \(D^*\) 中解码。因此 \(J\in K_\delta\)。

对 \(\delta\le\nu\le\lambda\)，称一张表在 \(\nu\) 处满足要求，若其对每个 \(\gamma\in J\cap\nu\) 给出一条长小于 \(\delta\) 的严格递增共尾序列。整表用序数配对编码。由此得到精确界限

\[
 \forall \nu\in[\delta,\lambda)\ \exists Z_\nu\in D^*\
      (Z_\nu\text{ 在 }\nu\text{ 处满足要求}),\qquad
 \neg\exists Z_\lambda\in D^*\
      (Z_\lambda\text{ 在 }\lambda\text{ 处满足要求}).               \tag{4}
\]

低处，取 \(D^*\) 中的双射 \(e:\delta\to\nu\)。在 \(L[e]\) 中，\(\nu\) 以下每个序数都有大小至多 \(\delta\)，而 \(\delta\) 在 \(D^*\) 中正则。若 \(\gamma\) 在 \(D^*\) 可数共尾，则 \(\operatorname{cf}^{L[e]}(\gamma)\) 不可能等于 \(\delta\)，否则 \(L[e]\) 的递增共尾映射会将 \(D^*\) 的可数共尾列回拉到 \(\delta\)。反向由 \(\delta=\omega_1^{D^*}\) 成立。于是 \(L[e]\) 从 \(\delta,\nu\) 算出 \(J\cap\nu\)，用其选择公理同时选取全部序列。\(e\) 及这些局部表只需属于 \(D^*\)，不同 \(\nu\) 的选择可以不同。

在 \(\lambda\) 假设存在 \(Z_\lambda\in D^*\)。用同样的实数预良序把 \(Z_\lambda\) 及到 \(\lambda\) 的满射编码为某个 \(C\in D^*\) 的实集，故 \(L[Z_\lambda]\subseteq L(C,r^*)\) 且 \(\lambda<\Theta^{L(C,r^*)}\)。由注 7.23 有 \(\gamma\in(\delta,\lambda)\) 在 \(L[Z_\lambda]\) 正则而在 \(L(C,r^*)\) 可数共尾。它属于 \(J\)，可是 \(L[Z_\lambda]\) 能解出它的那一行，矛盾。若 \(N\) 为完整见证，则它自己识别 \(J\) 为内部共尾性小于 \(\delta\) 的极限序数集合，因其 \(\delta\)-覆盖性给出需要的方向。\(N\) 的选择公理遂给出 \(Z_\lambda\in N\setminus D^*\)。表的单独每一行在坍塌后均为 \(\lambda\) 上的可数列，故属于 \(D^*\)。整表作为一个序数代码位于 \(H^V(\delta^+)\)。

**更简单的必要输入。** 用第二节的 \(N[h]\) 计算，上文从 \(r^*\) 到 \(\lambda\) 的满射属于 \(N[h]\)，其中连续统大小为 \(\delta\)。这次坍塌在 \(N\) 内保持 \((\delta^+)^N\)，所以

\[
 (\delta^+)^{K_\delta}\ \le\ \lambda=(\delta^+)^{D^*}\
 <\ (\delta^+)^N\ \le\ (\delta^+)^V .                              \tag{5}
\]

尤其 \(N\) 必含一条双射 \(e:\delta\to\lambda\)。任何这种 \(e\in N\) 都已在 \(D^*\) 之外，并且 \(K_\delta[e]\subseteq N\) 与 \(K_\delta\) 有相同的实数。\(K_\delta[e]\) 表示包含 \(K_\delta\) 和这个序数代码的相对构造内模型，可表为其地模型序数集参数的相对 \(L\) 的并。这样的 \(e\) 已足以在 \(K_\delta[e]\) 中作出 (4) 的整表，用与 \(L[e]\) 相同的共尾性论证，比较的外层换为 \(V\)。

**不能用分配性强迫一步取得。** 任何 \(V\) 中的满射 \(e:\delta\to\lambda\) 都有某个 \(\alpha<\delta\) 使 \(e\upharpoonright\alpha\notin K_\delta\)。否则对 (3) 中的 \(\gamma\) 取小共尾集，在 \(V\) 选它各元素的 \(e\)-原像，正则性给这些原像共同的界 \(\alpha<\delta\)。则 \(e[\alpha]\cap\gamma\in K_\delta\) 是小共尾集，矛盾。故保留全部长度小于 \(\delta\) 的序数列的 \(K_\delta\)-泛型扩张，若包含于 \(V\)，就不能实现 (5) 的满射。

由此抽出比原猜想更小的正向任务。在 \(V\) 中找一条双射 \(e:\delta\to\lambda\)，并证明 \(\mathbb R^{K_\delta[e]}=Q_\delta\)。在 \(V\) 已可构造一条严格递增共尾的 \(c:\delta\to\lambda\)，使每个真初段 \(c\restriction\alpha\) 加入 \(K_\delta\) 后均保持原有实数。部分可数初段在 \(K_\delta\) 的强不可达基数中共尾。整个 \(c\) 超出 \(D^*\)，逐个真初段的结论尚不足以控制 \(K_\delta[c]\)。任意取双射也可能编码多余实数，例如用 \(x\in\mathbb R^V\setminus Q_\delta\) 控制其可数多个指定位置上成对序数的次序，就能从双射读回 \(x\)。即使取得保实数的双射，还须构造更高的覆盖和内部秩句反射。[原宇宙中共尾列的构造](ULTIMATE_L_ROWS.md)

端点以下已有全长结果。对每个固定的 \(\delta\le\rho<\lambda\) 和 \(\xi<\delta\)，能在 \(V\cap D^*\) 构造双射 \(e_\rho:\delta\leftrightarrow\rho\)，保持 \(\mathcal P^{K_\delta}(\xi)\)。在 \(\rho=(\delta^+)^{K_\delta}\) 已确实坍塌一个 \(K_\delta\) 的基数。取遍全区间所需的统一选择有两项限制。若 \(D^*\) 中有一张表，为共尾多个 \(\rho<\lambda\) 同时指定上述任意满射，则把这张表的图编码为 \(\lambda\) 上的序数关系 \(B\)。在 \(D^*\) 中可取实集 \(C\) 编码 \(B\) 及实数到 \(\lambda\) 的满射。在 \(L(C,r^*)\) 应用注 7.23，\(L[B]\) 在 \((\delta,\lambda)\) 中有共尾多个强不可达基数；表给出的满射却使它们全都至多有 \(\delta\) 大小，矛盾。[端点以下双射的构造](ULTIMATE_L_ROWS.md#原宇宙与派生模型共同实现的基数比较) · [Woodin 2017，注 7.23](https://doi.org/10.1017/bsl.2016.34)

再者，任何与 \(D^*\) 有相同实数的传递全序数 \(\mathrm{ZF}+\mathrm{AD}+\mathrm{DC}\) 模型 \(E\)，均计算出 \(\omega_1^E=\delta,\ \omega_2^E=\lambda\)。前者由可数良序的实码确定；后者由 Kunen–Martin 的 \(\boldsymbol\delta^1_2=\omega_2\) 确定，其中射影预良序及其序型只取决于共同实数。\(\omega_2^E\) 在 AD 下正则。所以这样的 \(E\) 不能含有完整双射，甚至不能含有从 \(\delta\) 到 \(\lambda\) 的共尾函数。在 \(V[G]\) 加厚确定性的点类且继续保留同一批实数，无法单靠这一步跨过端点。[Chan–Jackson–Trang，射影序数与分划基数](https://msp.org/pjm/2026/344-1/pjm-v344-n1-p10-s.pdf#page=7)

<a id="full-support"></a>

## 全部生成码的支撑也只有 \(\delta\) 大

令 \(\Theta=\Theta^{D^*}\)。这里必须使用完整派生模型的已知严格界。由弱封闭及封闭模型的理论，\(D^*\models\mathrm{AD}_{\mathbb R}\)。Levinson–Trang 定理 4.12 适用于 Woodin 基数的极限 \(\delta\)，给 \(\Theta<(\delta^+)^V\)。该定理不需要 PFA。他们的定义 2.1(2) 与这里使用的完整派生模型相同；在 \(\mathrm{AD}_{\mathbb R}\) 情形，其所有实集都由某个有界坍塌阶段的互补树产生。若 \(N\) 是 10.5 的见证，在 \(N\) 的坍塌上使用同一定理以及 Woodin 的共同派生模型定理，便有

\[
                 \delta<\lambda<\Theta<(\delta^+)^N\le(\delta^+)^V .
                 \tag{6}
\]

因此 \(N\) 实际必须含一条 \(b:\delta\leftrightarrow\Theta\)。在 \(V\) 取一条普通双射也容易，限制仍在加入它后的实数。[Levinson–Trang，定义 2.1、注 2.2、2.4 及定理 4.12](https://arxiv.org/pdf/2501.05954#page=10) · [Woodin 2026，定理 10.8–10.9](https://doi.org/10.1007/s11537-026-2541-4)

**背景中 \(\operatorname{cf}(\Theta)=\delta\)。** 在 \(V[G]\) 对每个 \(\alpha<\delta\)，取 \(\Gamma_\alpha\) 为 \(V[G\restriction\alpha]\) 中 \(<\delta\) 绝对互补树的实集在 \(r^*\) 上的规范解释。它们随 \(\alpha\) 递增，所有 \(\Gamma_\alpha\) 的并是 \(D^*\) 的全体实集。对给定的 \(\alpha\)，在有界扩张中按其不同实集选取各一对代表树；代表对的数目小于 \(\delta\)，因为该阶段的实数幂集仍有大小小于 \(\delta\)。同一实集的两种树表示在后续小扩张中相同，故一组代表足够。过一个更大的有界坍塌阶段可将这一族枚举成可数序列。用自然数给各对树作不交标记，得到单个 \(<\delta\) 绝对互补的树对，其在 \(D^*\) 中的实集连续地算出 \(\Gamma_\alpha\) 的每个成员。绝对互补性在中间的小强迫后保留，因为两步大小小于 \(\delta\) 的强迫仍可用大小小于 \(\delta\) 的强迫表示。

于是 \(\gamma_\alpha=\sup\{\mathrm w(A)+1:A\in\Gamma_\alpha\}<\Theta\)，其中 \(\mathrm w\) 为 Wadge 秩。此非降序列在 \(\Theta\) 中共尾。它还属于 \(V\)：计算各 \(\gamma_\alpha\) 所需的地模型、初段扩张 \(V[G\restriction\alpha]\)、全部坍塌实数和规范解释，均在保持每个坍塌因子的自同构下不变。这群自同构弱齐，逐个序数值由顶条件决定。在 \(V\) 中，若有长度小于 \(\delta\) 的 \(\Theta\)-共尾序列，则其各项首次被 \(\gamma_\alpha\) 超过的指标会有共同上界，矛盾。由此得所称共尾性。结合 (6)，每条 \(V\) 内长度小于 \(\delta\) 的 \(\Theta\)-值序列均有界于某个 \(\beta<\Theta\)。在 \(V[G]\) 它变为可数，用 \(D^*\) 中实数到 \(\beta\) 的满射即可证明它属于 \(D^*\)。[Levinson–Trang，定义 2.1 与注 2.2–2.4](https://arxiv.org/pdf/2501.05954#page=3)

**一个全长问题可完全改写为真初段检验。** 在 \(V\) 取树 \(T\)，节点为长度 \(\alpha<\delta\)、值域在 \(\Theta\) 的函数 \(t\)，要求 \(\mathbb R^{\mathrm{HOD}^{D^*}_t}=Q_\delta\)。前段已保证每个待测 \(t\) 都在 \(D^*\) 中。因 \(t\) 可编码为某个小于 \(\Theta\) 的序数上的子集，\(\mathrm{HOD}^{D^*}_t=K_\delta[t]\)。故这也是明确的地模型检验。下面两件事等价：

1. \(V\) 中有 \(b:\delta\twoheadrightarrow\Theta\) 满足 \(\mathbb R^{K_\delta[b]}=Q_\delta\)。
2. \(T\) 在 \(V\) 中有一条值域取遍 \(\Theta\) 的长 \(\delta\) 分支。

前向直接。反向取 \(K_\delta=L[Z]\)、\(Z\subseteq\Theta\)，以及背景临界点为 \(\delta\) 的正规测度超幂 \(j:V\to M\)。在 \(M\) 中把全部真初段的条件用于 \(p=j(b)\restriction\delta\)，得到 \(\mathbb R^{L[j(Z),p]}=j(Q_\delta)=Q_\delta\)。这里 \(Q_\delta\) 秩小于 \(\delta\)。\(p\) 的值域恰为 \(j[\Theta]\)，故在 \(L[j(Z),p]\) 有它的递增枚举 \(h\)。由 \(h^{-1}\circ p=b\) 及 \(h^{-1}[j(Z)\cap\operatorname{ran}(h)]=Z\)，该模型含 \(L[Z,b]\)。相对 \(L\) 的计算在超幂和背景完全一致，所需实数包含随之成立。这一步解释了覆盖完整生成码的支撑为什么足以免去单独的极限实数假设。此树可以有很宽的层，现有论证没有构造所需满射分支。[Chan–Jackson–Trang，推论 1.6](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=3) · [超幂回拉的逐步论证](ULTIMATE_L_ROWS.md)

还能改用每层宽度严格小于 \(\delta\) 的树。第 \(\alpha<\delta\) 层只放底集为 \(\alpha\) 的带标记良序 \((\alpha,R,C)\)，其中 \(C\subseteq\alpha\)，要求 \(\mathbb R^{L[R,C]}\subseteq Q_\delta\)。按底集限制取初段；限制所得代码由原代码与序数确定，仍在树上。由 \(\delta\) 强不可达，每层的个数小于 \(\delta\)。上面的全支撑满射存在，当且仅当这棵树有一条分支，其并作为带标记良序恰同构于 \((\Theta,\in,Z)\)。满射在其模型内可改为双射，再把次序和标记拉回即可。反向若得到 \((\delta,R,C)\)，取其唯一序同构 \(b:\delta\to\Theta\)，则 \(Z=b[C]\)，所以 \(L[R,C]=L[Z,b]\)。

最后一步为何只须看局部实数？给 \(x\in L[R,C]\) 的实数，取足够高的 \(L_\chi[R,C]\)，再于 \(V\) 取含 \(x,\delta,R,C\) 的小初等子结构 \(Y\)，使 \(Y\cap\delta=\alpha<\delta\) 为序数。可交替取 Skolem 闭包与加入当前 \(\delta\)-交集以下的全部序数，共作 \(\omega\) 次；\(\delta\) 正则不可数保证大小仍小于 \(\delta\)。坍塌固定 \(x\)，把 \(R,C\) 送到 \(R\cap\alpha^2,C\cap\alpha\)。因构造层递归绝对，坍塌结构中的 \(x\) 已属于 \(L[R\cap\alpha^2,C\cap\alpha]\)。局部检验遂给 \(x\in Q_\delta\)。此处树的难点是规定整个分支的同构类型。原宇宙的树性质能给普通分支，例如恒空标记配以通常序的分支，却不能据此断定出现上述指定类型。

**在 \(\delta\) 以下衡量需要的输入。** 第二个统一不可辨识序数的地面公式给出
\[
 \lambda=\sup\{(\delta^+)^{L[a]}:\exists\alpha<\delta\ (a\subseteq\alpha,\ a\in V)\}.
\]
每个单独项都严格小于 \(\lambda\)。任意 10.5 见证 \(N\) 也有同一上确界。若 \(a\subset\alpha<\delta\) 在 \(V\)，则 \(\delta\)-泛型性给 \(a\in N[h]\)，其中偏序在 \(N\) 中的大小小于 \(\delta\)。把偏序及 \(a\) 的好名字编码到 \(N\) 内一个有界序数集 \(a'\subset\beta<\delta\)。于是 \(L[a]\subseteq L[a'][h]\)，小强迫保持 \(L[a']\) 的 \(\delta\) 后继，给出 \((\delta^+)^{L[a]}\le(\delta^+)^{L[a']}\)。逆向直接。[De Bondt–Veličković，§2.2](https://arxiv.org/pdf/2212.13797#page=4) · [从实码到有界地面参数的计算](ULTIMATE_L_ROWS.md)

无须 \(N\)，只对保持 \(Q_\delta\) 的有界地面参数取上确界，已经精确得到 \(\lambda\)。对每个 \(\rho<\lambda\)，有 \(a\subset\alpha<\delta\) 既满足 \(\mathbb R^{K_\delta[a]}=Q_\delta\) 又有 \(\rho<(\delta^+)^{L[a]}\)。证明把已构造的地面双射之序码，经 Solovay 的实数编码与 Vopěnka 代数压到有界支撑。若只取 \(a\in K_\delta\)，则该上确界严格小于 \((\delta^+)^{K_\delta}\)，而后者又严格小于 \(\lambda\)。这些有界地面参数还可与保留任意预定长度 \(\alpha<\delta\) 的低处 Woodin 序列的构造合并。[有界压缩及严格后继谱，式 (9)–(11)](ULTIMATE_L_ROWS.md#将安全双射压成低于临界点的地面参数) · [与低处 Woodin 基数同步](ULTIMATE_L_COMPARISON.md)

若能在 \(V\) 中构造一个含 \(K_\delta\) 且保实数的 ZFC 内模型 \(M\)，使它的有界参数给出整个 \(\lambda\) 上确界，则 \(M\) 中有保实数的 \(\delta\leftrightarrow\lambda\) 双射。确实，\(\delta\) 在 \(M\) 仍不可达，有界参数在 \(M\) 中至多 \(\delta\) 个；各个后继都不超过 \((\delta^+)^M\) 且严格小于 \(\lambda\)。若 \(\lambda=(\delta^+)^M\)，这一族就违反 \(M\) 内后继的正规性。故 \(\lambda<(\delta^+)^M\)。这里剩下的是在同一个模型中取得足够多参数的相容性。

事实上上述有界参数捕获的论证只要求 \(M\) 有 \(\delta\)-泛型性。因此对任一有此性质的全序数 ZFC 内模型 \(M\)，已经有 \(\lambda<(\delta^+)^M\)。对 \(K_\delta\) 可指出直接的反例：在地面公式中取一个有界 \(a\subseteq\alpha<\delta\)，使 \((\delta^+)^{L[a]}>(\delta^+)^{K_\delta}\)。任何 \(K_\delta\) 中大小小于 \(\delta\) 的强迫都保持其 \(\delta\) 后继，故任何相应的 \(K_\delta[h]\) 都不能含这个 \(a\)。连同共尾列给出的逼近和覆盖反例，三项外部接近性在 \(K_\delta\) 上现各有失效机制。[共尾列怎样同时见证逼近、覆盖的失败](ULTIMATE_L_ROWS.md)

## 在构造前就可施加的限制

完整端点也有一个向临界点以下的双向反射。对正则不可达且为 Woodin 极限的 \(\nu\)，令 \(E(\nu)\) 表示原宇宙有 \(\nu\) 到 \(\Theta^{D^*_\nu}\) 的保派生 HOD 实数满射。存在背景中的一只 \(\delta\) 上正规测度 \(U\)，使
\[
 E(\delta)\ \Longleftrightarrow\
 \{\nu<\delta:\nu\text{ 正则不可达且为 Woodin 极限，并满足 }E(\nu)\}\in U .
\]
同一只测度也适用于把目标换为 \((\omega_2)^{D^*_\nu}\)。

为说明这里何以能比较**原宇宙中的**满射，先在 \(\delta\) 的坍塌扩张中对每个 \(A\in\mathcal P(r^*)\cap V(r^*)\)，取地面序数集参数的最低秩，使 \(A\in L(a,r^*)\) 对某个该秩的 \(a\in V\) 成立。对称模型就是包含地模型和整套坍塌实数的最小 ZF 内模型，亦可由各地面集合秩段与 \(r^*\) 的相对构造类取并。实集只有集合多个，所以这些秩有共同界。由取名字或弱齐性，可在 \(V\) 选定一个序数 \(\gamma\) 使顶条件强迫这项界，并让 \(\gamma\) 高于原 \(\Theta\) 及其有限秩余量。取 \(\delta\)-超紧超幂 \(j:V\to M\)，使 \(M\) 对长度 \(|V_{\gamma+\omega}|\) 的序列封闭。因此 \(M\) 与 \(V\) 具有相同的这个低段、坍塌偏序、实数名字以及到两个端点的全部地面满射。[对称坍塌刻画](https://arxiv.org/html/2505.01393v3#S4)

用同一泛型 \(G\) 比较。\(M(r^*)\subset V(r^*)\)，所选界使后者的每个实集都能用 \(M\) 中也有的地面参数构造，故两者的实集相同。固定 \(A,r^*\) 后整个 \(L(A,r^*)\) 绝对，完整派生模型定义遂给出同一个 \(D^*_\delta\) 和 \(K_\delta\)。于是 \(M\) 对 \(E(\delta)\) 的判断与 \(V\) 一致，\(\delta\) 在 \(M\) 仍是不可达的 Woodin 极限。取 \(U=\{A\subseteq\delta:\delta\in j(A)\}\)，以上等价由初等性即得。这个反射针对**恰等于局部端点**的满射；已有的严格低于端点的双射不能作为它的前提。

- 两个 10.5 见证有相同的实数。每个遗传可数集合可用带根的可数良基外延关系编码，且解码在传递 ZFC 模型间绝对。因此 \(H_{\omega_1}^N\) 和 \(\omega_1^N\) 也已确定。后者是 \(T^V\) 中实数可编码的良序的序型上确界。
- \(Q_\delta=T^V\) 还可由轻体 \((\Sigma^2_1)^{\rm uB}\) 公式刻画，恰为 Goldberg–Hathaway 意义下的 \(\Omega\) 实数。这给出了独立于初始坍塌和见证的实数检验。[两方向的论证](ULTIMATE_L_REFLECTION.md#派生-hod-的实数恰好是背景可捕获的实数) · [Goldberg–Hathaway，第 9 节](https://arxiv.org/html/2505.01393v3#S9)
- 在固定高度测试中，可先要求 \(\mathbb R^M=T^V\)。这能排除所有实部选错的切片。候选的 \(H(\delta^+)\) 迹还含更高的集合，其可延拓性由局部定理 4 检查。[单高度延拓定理](ULTIMATE_L_LOCAL.md) · [实数出现的高度与幂集](ULTIMATE_L_REFLECTION.md)
