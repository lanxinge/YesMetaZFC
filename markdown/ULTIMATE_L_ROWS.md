# 在原宇宙中同时构造保实数的短共尾列

设 \(V\models\mathrm{ZFC}\)，\(\delta\) 为可拓基数。取 \(G\subseteq\mathrm{Col}(\omega,{<}\delta)\) 为 \(V\)-泛型，\(D=D^*\) 为 \(V(\mathbb R^{V[G]})\) 在 \(\delta\) 的派生模型，令

\[
 K=\mathrm{HOD}^{D},\qquad Q=\mathbb R^K,\qquad
 \lambda=(\omega_2)^D .
\]

前文给出 \(K\subseteq V\)、\(\omega_1^D=\omega_1^{V[G]}=\delta\)、\(\mathbb R^D=\mathbb R^{V[G]}\)、\(\delta<\lambda<(\delta^+)^V\) 及 \(D\) 中一个从实数到 \(\lambda\) 的满射。以下只用这些既有事实、\(D\) 中的决定性以及坍塌的 \(\delta\)-链条件。结论不需要预设 Ultimate \(L\) 见证存在。[派生 HOD、实数界与覆盖问题](ULTIMATE_L_REALS.md)

**定理。** 在 \(V\) 中有严格递增共尾的 \(c:\delta\to\lambda\)，使得

\[
 \forall\alpha<\delta\qquad \mathbb R^{K[c\restriction\alpha]}=Q .
 \tag{1}
\]

可使 \(\gamma_\alpha=\sup_{i<\alpha}c(i)\) 在每个充分大的非零极限 \(\alpha<\delta\) 处都是 \(K\) 中的强不可达基数，且 \(\operatorname{cf}^V(\gamma_\alpha)=\operatorname{cf}^V(\alpha)\)。这些 \(\gamma_\alpha\) 形成 \(\lambda\) 中的一个地模型 club。特别在共尾多个 \(K\)-正则且 \(V\)-可数共尾的 \(\gamma\in(\delta,\lambda)\)，可以在 \(V\) 选择 \(\omega\) 长共尾序列 \(b\)，并有 \(\mathbb R^{K[b]}=Q\)。这里 \(K[b]\) 取包含 \(K\) 与序数代码 \(b\) 的相对构造内模型，等价地由 \(K\) 中各序数集参数连同 \(b\) 的相对 \(L\) 取并。

## 一套分划同时控制所有短初段

本节在 \(D\) 内进行。设 \(X=[\lambda]^\delta_*\)，星号表示正确型序列。即 \(u:\delta\to\lambda\) 处处满足 \(\sup_{j<i}u(j)<u(i)\)，并有一个数组给每个 \(u(i)\) 指定严格递增的 \(\omega\) 长共尾列。这里 \(\delta=\omega_1^D<\lambda=\omega_2^D\)。Martin–Paris 的弱分划性质适用于指数 \(\delta\)。其分划测度 \(\nu\) 是 \(X\) 上序数可定义的可数完备超滤子。一个集合入 \(\nu\)，即有一个 \(\omega\)-club \(B\subseteq\lambda\) 使 \([B]^\delta_*\) 包含在该集合中。也可要求普通 club。取 \(B\) 的闭包后，其中每个可数共尾的点仍在 \(B\) 中，因为 \(B\) 无界且对递增 \(\omega\) 列的上确界封闭，正确型序列只取这些点。[Chan–Jackson–Trang，定义 2.1、事实 2.2](https://williamchan-math.github.io/papers/size_class_countable_sequence_ordinals.pdf#page=3) · [同作者，定义 3.13](https://williamchan-math.github.io/papers/more_combinatorics_around_uncountable.pdf#page=10)

对 \(u\in X\)，在所有由 \(u\) 和序数参数可定义的实数中，若有实数不在 \(\mathrm{OD}^{D}\)，令 \(F(u)\) 为其中定义码最小者，否则令 \(F(u)\) 为零实数。这里采用 OD 的标准良序编码，即记录定义所在秩段、公式和有限序数参数，按固定的集合状良序取最小码。此规则在 \(D\) 中统一，因此 \(F\) 自身是 OD 的集合函数。把实数视为 \(\omega\) 的子集，定义

\[
 z=\{n<\omega:\{u\in X:n\in F(u)\}\in\nu\}.
\]

\(z\) 由 \(F,\nu\) 定义，故 \(z\in Q\)。用 \(\nu\) 的可数完备性同时决定所有位，得到 \(\{u:F(u)=z\}\in\nu\)。于是有一个普通 club \(C_0\in D\)，使每个 \(u\in[C_0]^\delta_*\) 都满足 \(F(u)=z\)。按 \(F\) 的选择规则，任何这样的 \(u\) 都有

\[
                  \mathrm{OD}^{D}(u)\cap\mathbb R^D=Q .
 \tag{2}
\]

序数可定义的零实数确保默认值属于 \(Q\)。对于 \(K\) 的元素取序数集编码可见，\(K[u]\) 中的每个实数都能在 \(D\) 中由 \(u\) 和序数参数定义。具体地，构造它所需的 \(K\) 中序数集参数本身就在 \(D\) 中序数可定义，相对 \(L\) 对这些参数有典范良序。

同一个 \(C_0\) 适用于每个 \(\alpha<\delta\)。给 \(b\in[C_0]^\alpha_*\)，在 \(D\) 内把它延长至 \(u\in[C_0]^\delta_*\)。每加一项，取严格高于此前上确界的一串递增 \(C_0\) 点，以其 \(\omega\) 长上确界为新项。按最小可取序数递归，尾部的共尾性数组同时形成。\(\lambda\) 在 \(D\) 中正则且大于 \(\delta\)，故整个构造有界于 \(\lambda\)。由于 \(b=u\restriction\alpha\)，任意由 \(b\) 与序数定义的实数也由 \(u\) 与序数定义。式 (2) 遂给 \(\mathbb R^{K[b]}=Q\)。这一论证只选了一次指数为 \(\delta\) 的分划测度。

**预先固定一个幂集。** 给定任意无穷序数 \(\nu_0<\lambda\)，包括 \(\nu_0=\delta\)，可加强 (1) 为
\[
 \forall\alpha<\delta\qquad
       \mathcal P^{K[c\restriction\alpha]}(\nu_0)=\mathcal P^K(\nu_0).
 \tag{3}
\]
把 \(F(u)\) 换成第一个由 \(u\) 及序数定义、在 \(K\) 之外的 \(\nu_0\) 子集，缺省取空集。定义 3.13 的分划测度实际为 \(\lambda\)-完备。令 \(z\) 为它逐位选出的 \(\nu_0\) 子集，\(z\) 是 OD 的序数集，故属于 \(K\)。将 \(\nu_0<\lambda\) 个测度一条件取交，仍有一个普通 club 令 \(F(u)=z\)。后面提取地模型列的证明逐字适用。club 和 \(c\) 的选择允许依赖 \(\nu_0\)。由同一条短列在 \(V\) 中实现保这个幂集的实际 \(K\)-泛型扩张，详见另页。[分划测度的完备性](https://williamchan-math.github.io/papers/more_combinatorics_around_uncountable.pdf#page=10) · [短共尾列上的 Vopěnka 强迫](ULTIMATE_L_COMPARISON.md)

## 让短列的上确界落在 \(K\) 的不可达基数

在 \(D\) 中取 \(\lambda=\omega_2^D\) 上的 **\(\omega\)-club 正规测度** \(\mu\)。它由包含一个 \(\omega\)-club 的集合组成，集中在可数共尾点。这正是后面 \(\gamma_\alpha\) 在 \(D\) 内的共尾性。对应的 \(\omega_1^D\)-club 测度集中在另一种共尾性。两者的正规性和完备性见原文。[Chan–Jackson–Trang，推论 3.9](https://williamchan-math.github.io/papers/more_combinatorics_around_uncountable.pdf#page=10)

\(\mu\) 在 \(D\) 中为 OD，故
\(U=\mu\cap\mathcal P^K(\lambda)\) 是 \(K\) 的集合。其成员均在 \(K\)，其定义只用序数参数。按 \(K\) 的函数和短列检验，\(U\) 在 \(K\) 内仍为正规、非主且 \(\lambda\)-完备的超滤子。因而

\[
 S=\{\gamma<\lambda:K\models\text{“}\gamma\text{ 强不可达”}\}\in U .
\]

确实，在 \(K\) 内 \(\lambda\) 可测，故强不可达。在 \(K\) 内形成的 \(U\)-超幂也认为 \(\lambda\) 强不可达，因它与 \(K\) 在 \(\lambda\) 以下的秩段相同，且其中不存在使 \(\lambda\) 奇异的短列。正规性给种子 \([\mathrm{id}]_U=\lambda\)，由 Łoś 定理即得所述成员关系。

从 \(S\in\mu\)，取 \(D\) 中的普通 club \(C_1\subseteq\lambda\)，使 \(C_1\) 的每个 \(D\)-可数共尾点都在 \(S\) 中。这可由 \(S\) 包含的一个 \(\omega\)-club 取闭包得到。令 \(C=C_0\cap C_1\)，继续使用同一个 \(C\)。

## 把选择带回地模型

在 \(V[G]\) 中，每个 \(\lambda\) 上的可数序列都在 \(D\) 中。固定 \(D\) 中实数到 \(\lambda\) 的满射，在 \(V[G]\) 给每一项选实数原像，将这列实数编码成一个实数。该实数在 \(D\) 中，解码并施以同一满射即可。对于定义域是任意可数序数的序列，再把定义域的良序码一同编码。一个可数双指标数组也同样处理。

在 \(V[G]\) 中 \(\delta=\omega_1\)，且 \(|\lambda|=\delta\)。若 \(\operatorname{cf}^{V[G]}(\lambda)<\delta\)，上段会把一条可数共尾列放入 \(D\)，与 \(\lambda\) 在 \(D\) 中正则矛盾。于是

\[
                   \operatorname{cf}^{V[G]}(\lambda)
                   =\operatorname{cf}^{V}(\lambda)=\delta .
\]

第二个等号还用到 \(|\lambda|^V=\delta\)，以及地模型的共尾列在扩张中仍共尾。在 \(V\) 中固定严格递增、连续且共尾的 \(t:\delta\to\lambda\)。\(C\) 的序数闭性和无界性在 \(V[G]\) 中仍成立，故 \(t^{-1}[C]\) 是 \(\delta\) 的一个 club。无界性可由在 \(C\) 与 \(t[\delta]\) 间交替上升 \(\omega\) 次并取上确界验证。

**\(\delta\)-链条件给出地模型子 club。** 取名字及 \(p\in G\)，使 \(p\) 强迫该名字为 \(\delta\) 上的 club。对每个 \(\xi<\delta\)，以 \(p\) 以下的一条极大反链决定这个 club 中首个大于 \(\xi\) 的点。反链大小 \(<\delta\)，所以在 \(V\) 中可取 \(h(\xi)<\delta\) 严格高于所有可能值。\(h:\delta\to\delta\) 的非零极限闭包点构成地模型 club \(E\)。对每个这样的 \(\eta\)，\(p\) 强迫该 club 在 \(\eta\) 以下无界，故强迫 \(\eta\) 属于它。应用于上段的名字，得到

\[
                         E\in V,\qquad t[E]\subseteq C .
\]

现在所有选择都在 \(V\) 中完成。沿序数 \(\delta\) 递归，在 \(E\cap\mathrm{cof}^V(\omega)\) 中取严格大于此前所有指标上确界的下一个 \(\xi_i\)，令 \(c(i)=t(\xi_i)\)。指标集在正则不可数 \(\delta\) 中无界，故这条长 \(\delta\) 的列共尾于 \(\lambda\)。每个 \(c(i)\) 在 \(V\) 中可数共尾，取值属于 \(C\)，且严格高于先前全部值的上确界。

对于固定的 \(\alpha<\delta\)，在 \(V\) 为前 \(\alpha\) 项取一份 \(\omega\)-共尾性数组。到 \(V[G]\) 后，\(\alpha\) 可数，故 \(c\restriction\alpha\) 和该数组都按前面的满射论证属于 \(D\)。它在 \(D\) 中属于 \([C]^\alpha_*\)，因此式 (1) 成立。只要 \(b\) 同时在 \(V,D\) 中，使用相同 \(K\) 的序数集参数和 \(b\) 计算的相对构造层在两处一致。

对非零极限 \(\alpha<\delta\)，\(\gamma_\alpha\in C\) 且在 \(D\) 可数共尾，由 \(C_1\) 的选择得 \(\gamma_\alpha\in S\)。在 \(V\) 中由严格递增性有 \(\operatorname{cf}(\gamma_\alpha)=\operatorname{cf}(\alpha)\)。极限指标处的上确界形成闭且无界的序数集，丢去 \(\delta\) 以下的部分便得到定理中的 club。取共尾多个 \(\alpha=\beta+\omega<\delta\)，列 \(b(n)=c(\beta+n)\) 在 \(V\) 中共尾于 \(\gamma_\alpha\)。它从 \(c\restriction\alpha\) 与序数 \(\beta\) 可定义，故同样满足 \(\mathbb R^{K[b]}=Q\)。∎

## 为什么还需要完整双射

每个充分长的适当短段已在 \(K\) 之外。例如对 \(\alpha=\beta+\omega\) 及 \(\gamma_\alpha>\delta\)，上述 \(b\) 使 \(K[b]\) 看见 \(\gamma_\alpha\) 的可数共尾性，同时保持全部实数。整个 \(c\) 共尾于 \(\lambda\)，而 \(D\) 认为 \(\lambda\) 正则且大于 \(\delta\)，故 \(c\notin D\)。式 (2) 的齐次性只对属于 \(D\) 的序列给出保证，把它用于完整 \(c\) 还缺新的论证。具有定义域 \(\delta\) 的共尾函数也只控制 \(\lambda\) 的共尾性。要在同一保实数扩张中取遍 \(\lambda\) 的每个序数，仍需构造[实部记录](ULTIMATE_L_REALS.md)所要求的满射或双射。

在式 (3) 中取 \(\nu_0=\delta\)，同一条新行也见证 **\(K\subseteq V\) 的 \(\delta\)-逼近失败**。将 \(b\) 视为 \(\gamma_\alpha\) 的共尾子集。若 \(a\in K\) 且 \(|a|^V<\delta\)，可在 \(K\) 中用某个 \(\xi<\delta\) 枚举 \(a\)。在 \(K[b]\) 中取 \(b\cap a\) 的枚举原像，它是 \(\delta\) 的子集，故已在 \(K\)。于是每个 \(b\cap a\) 都在 \(K\)，而 \(b\notin K\)。到下一个环境正则基数 \((\delta^+)^V\)，\(a=\gamma_\alpha\) 本身就能检出这个 \(b\)，因为 \(|\gamma_\alpha|^V=\delta\)。另一方面，保 \(\mathcal P^K(\delta)\) 的每个短段也保 \((\delta^+)^K\)，因为 \(\delta\) 上所有良序的关系码和序型都未改变。真正的双射将使这个旧后继的基数降到 \(\delta\)。

## 满射对应的直接极限强迫

在 \(D\) 中，对每个 \(\alpha\leq\delta\) 令
\[
 Y_\alpha=\{s\in{}^\alpha\lambda:
               \mathrm{OD}^D(s)\cap\mathbb R=Q\}.
\]
这里允许任意函数顺序，以便后来指定某个坐标取某个序数。令 \(B_\alpha\in K\) 为 \(Y_\alpha\) 的 OD 子集的布尔代数，元素按最小序数定义码表示。任一 \(K\) 中的条件族，其所编码点集之并仍为 OD，故此代数在 \(K\) 内完备。若 \(\alpha\leq\beta\)，限制 \(Y_\beta\to Y_\alpha\) 是满射，补零即可延长给定函数。沿限制取原像给在 \(K\) 内的完全嵌入。各级代数和嵌入由序数参数统一定义，整列代码属于 \(K\)。

对任意 \(s\in Y_\alpha\)，点滤子 \(g_s\) 与 \(K\) 中的每个极大反链相遇。\(g_s\) 是由 \(s\) 及序数定义的序数集，\(K[g_s]\) 中的实数都在 \(Q\)。每个非零条件都有一个这样的实际点，所以 \(K\) 认为 \(B_\alpha\) 的顶条件强迫 \(\mathbb R=\check Q\)。坐标的非空取值纤维给出极大反链，因而点函数从点滤子可读回。[点滤子的详细证明](ULTIMATE_L_COMPARISON.md)

把 \(\alpha<\delta\) 各级沿完全嵌入取并，得到 \(K\) 中的布尔代数 \(P\)，以其非零元强迫。每个 \(B_\alpha\) 仍完全嵌入 \(\mathrm{RO}^K(P)\)，因为更高一级和 \(B_\alpha\) 的每个极大反链相容。对固定 \(\xi<\lambda\)，要求函数已经在某位置取值 \(\xi\) 的条件稠密。给一个非空点集条件，在更高一级添加坐标值 \(\xi\) 即可，给旧点添一个序数参数保持其属于 \(Y_\beta\)。故 \(P\) 强迫出现一个从 \(\delta\) 到 \(\lambda\) 的满射。

**在 \(V\) 找到一个真泛型已经足够。** 更一般地，若 \(H\) 是 \(P\) 的 \(K\)-泛型且 \(\operatorname{cf}^{K[H]}(\delta)>\omega\)，则 \(\mathbb R^{K[H]}=Q\)。给一个实数的名字 \(\dot x\)，在 \(K[H]\) 为每一位选一个 \(H\) 内决定该位的条件。可数多个条件所在的层数有共同上界 \(\beta<\delta\)。在 \(K[H\cap B_\beta]\) 分离出所有 \(n\)，使得 \(H\cap B_\beta\) 含有一个按 \(P\) 的地模型强迫关系决定 \(n\in\dot x\) 的条件。所得集合恰为 \(\dot x_H\)，而 \(B_\beta\) 保实数。若 \(H\in V\)，则 \(K[H]\subseteq V\)，环境正则性自动给出所需共尾性。此时满射与序数间的平凡单射给 \(K[H]\) 内的双射 \(e:\delta\to\lambda\)，继而 \(\mathbb R^{K[e]}=Q\)。

\(B_\delta\) 收录的每个实际点在 \(D\) 中都只覆盖 \(\lambda\) 的一个有界子集，因为 \(D\) 认为 \(\lambda\) 正则且 \(\delta<\lambda\)。限制这个点的 \(B_\delta\)-泛型到 \(P\) 会遗漏某个指定 \(\xi\) 的稠密要求。这具体显示 \(P\) 到 \(B_\delta\) 的自然映射在极限处丢失正则嵌入性质。

**在 \(V\) 要满足多少个 \(K\)-稠密要求。** 写 \(\Theta=\Theta^D\)。Woodin 的弱封闭定理给出从 \(D\) 到充分坍塌后的封闭模型 \(L(\Gamma^\infty)\) 的初等嵌入。后者满足 \(\mathrm{AD}_{\mathbb R}\) 及实数索引的选择，故 \(D\) 满足同样的句子。以下把 Ikegami–Trang 对固定序数上可数序列代数的大小论证用于整列短函数。[Woodin 2026，定理 6.19、10.8](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=86) · [Ikegami–Trang，定理 2.3、2.5、引理 2.12](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=7)

在 \(D\) 中取 \(X=\bigcup_{\alpha<\delta}{}^\alpha\lambda\)。实数满射到 \(\lambda\)，而每个 \(\alpha<\delta\) 可数，故用可数良序及其坐标的实数原像，可以从实数满射到 \(X\)。该满射可从一个实集参数 \(A\) 定义，取 \(\lambda\) 上满射对应的实数预良序码即可。每个带层号的 OD 条件对应 \(X\) 的 OD 子集，其拉回是从 \(A\) 及序数定义的实集。层号可一道作标记。由 Solovay 在 \(\mathrm{AD}_{\mathbb R}\) 下的定理，取实集 \(B\)，使它不能由 \(A\)、一个实数与序数共同定义。若任一上述拉回或其补集在 Wadge 序上高到使 \(B\) 连续归约于它，归约的实码就会给出这一定义。故所有拉回的 Wadge 复杂度均受 \(B\) 控制，实数可枚举它们（连续函数由实数编码）。于是 \(D\) 中有实数到全部条件代码的满射，在 \(K\) 中条件代码的基数 \(\chi<\Theta\)。再由 Moschovakis 编码引理，\(D\) 中实数满射到 \(\mathcal P^D(\chi)\)，从而 \(\mathcal P^K(P)\) 的 \(K\)-基数也小于 \(\Theta\)。在 \(V[G]\) 中实数只有 \(\delta\) 个，而坍塌保持 \((\delta^+)^V\)，故 \(\Theta\le(\delta^+)^V\)。这样在 \(V\) 中至多需要 \(\delta\) 个位置就可列出全部 \(K\)-稠密集。这给出逐步构造的长度上界，极限阶段选择相容条件仍须论证。

### 相容的每级点泛型也能编码新实数

下例在同一 \(D\) 中构造，因而在 \(V[G]\) 中也可检验。它给出上述同一族 \(B_\alpha\) 的一列相容 \(K\)-泛型，其全列能恢复 \(Q\) 外的实数。此处 \(\delta\) 在两个环境中均正则。

取 \(r\in\mathbb R^D\setminus Q\)，这样的 \(r\) 存在，因为 \(Q\) 在 \(D\) 内可良序而 AD 排除实数全集的良序。序数 \(\epsilon=\delta\cdot\omega<\lambda\)。将式 (2) 的证明用于指数 \(\epsilon\)，得一个普通 club \(C\in D\)，对每个 \(u\in[C]^\epsilon_*\) 有 \(\mathrm{OD}^D(u)\cap\mathbb R=Q\)。在 \(D\) 中取 \(C\) 的连续递增枚举 \(h:\lambda\to C\)。把枚举的开头切成 \(\omega\) 个块，第 \(n\) 块使用 \(\delta\cdot(3n)\) 与 \(\delta\cdot(3n+3)\) 之间的指标，记其上端点为 \(\eta_n=h(\delta\cdot(3n+3))\)。

在每块第一段长度 \(\delta\) 的区间内、最后一段长度 \(\delta\) 的区间内，分别取一条正确型 \(\delta\)-列 \(d_n^0,d_n^1\)，共尾到各自区间的上端点。具体可用 \(h(\rho+\omega\cdot\xi+\omega)\)（\(\xi<\delta\)），其中 \(\rho\) 是对应区间的起始指标。这同时给出所有项的 \(\omega\)-共尾性数组。于是
\[
                  \sup d_n^0<\eta_n,\qquad \sup d_n^1=\eta_n .
\]
令 \(v_n=d_n^{r(n)}\)，将 \(r\) 视为 \(0,1\) 值函数。令 \(f(n)=\eta_n\)（\(n<\omega\)），其余位置用 \(\omega+\omega\cdot\xi+n\) 编码 \(v_n(\xi)\)。从完整 \(f\) 以第 \(n\) 行是否共尾到 \(\eta_n\) 判定 \(r(n)\)，故 \(r\in K[f]\)。

然而对每个 \(\alpha<\delta\)，取 \(\beta=\alpha+1<\delta\)。在每一块前 \(\beta\) 项抄 \(v_n\restriction\beta\)，此后总是取 \(d_n^1\) 在相同位置的值，直到这一块的末端。所有块拼成一条 \(u_\beta\in[C]^{\delta\cdot\omega}_*\)。每块跳过上一步的上确界，且其上确界总为 \(\eta_n\)，不论开头选的是哪一行。利用序数 \(\beta,\alpha\)，从 \(u_\beta\) 可同时读回所有端点和 \(f\restriction\alpha\) 用到的每个位置。因此 \(f\restriction\alpha\in Y_\alpha\)。点滤子 \(g_{f\restriction\alpha}\) 全部是 \(K\)-泛型，且严格按限制相容。其并读回 \(f\) 以及新实数 \(r\)；这个并并非 \(P\) 的真泛型，因为 \(f\) 的值域有界于 \(\lambda\)。反例的构造在 \(D\) 中，原地模型中存在真 \(P\)-泛型仍待证明。

## 用满射的值域拉回参数

Woodin 证明在 \(\mathrm{ZF}+\mathrm{AD}^++V=L(\mathcal P(\mathbb R))\) 下，HOD 可写成 \(L[Z]\)，其中 \(Z\subseteq\Theta\)。在上述派生模型中应用，得 \(Z\in K\) 且 \(K=L[Z]\)。相对构造的绝对性使同一等式也在 \(V\) 中成立。以下结论也可直接用于任何给定的 \(L[Z]\)。[Ikegami–Trang，定理 2.1（Woodin）](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=4)

设 \(b:\delta\to\rho\) 是 \(V\) 中的满射，且对每个 \(\alpha<\delta\)，\(\mathbb R^{K[b\restriction\alpha]}=Q\)。取临界点为 \(\delta\) 的良基超幂 \(j:V\to M\)，令 \(p=j(b)\restriction\delta\)。因 \(j(\delta)>\delta\)，初段条件的初等像给出
\[
               \mathbb R^{L[j(Z),p]}=j(Q)=Q.
\]
最后一步用 \(Q\) 秩低于 \(\delta\)，相对 \(L\) 在 \(M,V\) 中一致。记 \(W=L[j(Z),p]\)。对 \(\xi<\delta\) 有 \(p(\xi)=j(b(\xi))\)。由满射性，\(\mathrm{ran}(p)=j[\rho]\)，且其递增枚举 \(\pi:\rho\to\mathrm{ran}(p)\) 属于 \(W\)。所以 \(b=\pi^{-1}\circ p\in W\)。对每个 \(A\in K\cap\mathcal P(\rho)\)，\(j(A)\in L[j(Z)]\)，于是 \(A=\pi^{-1}[j(A)\cap\mathrm{ran}(p)]\in W\)。综上，
\[
       b:\delta\twoheadrightarrow\rho\quad\Longrightarrow\quad
       \forall A\in K\cap\mathcal P(\rho)\ 
                   \mathbb R^{L[A,b]}\subseteq Q
\]
在上述全体短初段保实数条件下成立。尤其对 \(\rho=\lambda\)，这一包含控制了每一个单独的 \(\lambda\) 上的 \(K\)-参数。对任意 \(K\)-基数不超过 \(|\rho|^K\) 的序数集参数，只要其支撑序数也有该基数界，就可在 \(K\) 中用从 \(\rho\) 出发的满射以同一方法取得相应的 \(j\)-像点集，并拉回该参数。

**链条件可以消去高处参数。** 另设 \(b:\delta\twoheadrightarrow\lambda\) 属于某个 \(K\) 的集合泛型扩张，且其强迫在 \(K\) 内满足 \((\lambda^+)^K\)-链条件。那么 \(\mathbb R^{K[b]}\) 的每个成员都属于某个 \(L[A,b]\)，其中 \(A\in K\cap\mathcal P(\lambda)\)。因此若 \(b\) 的每个真初段保实数，刚证的临界点拉回便给出 \(\mathbb R^{K[b]}=Q\)。强迫和泛型均可随 \(b\) 改变。

在 \(K\) 中取原强迫的完备布尔代数，对 \(b\) 的序数集码的每个成员位取布尔值。这些值生成的完全子代数记 \(C\)。泛型限制到 \(C\) 恰生成 \(K[b]\)：每个生成元的真假由 \(b\) 读取，而任意地面并在泛型上为真，当且仅当其中某一项为真。对后一句，可在该并的下方取细化原族的极大反链。现在 \(C\) 的每个并都能减到至多 \(\lambda\) 项而保持其值，因为从原族开始取极大两两不相交的非零细化，其长至多 \(\lambda\)。因此每个 \(C\) 元素都能写成由上述成员位出发，使用补与至多 \(\lambda\) 项的并所得的良基布尔表达式。这些表达式的值自身形成完全子代数，故恰得全体 \(C\)。每棵语法树由有限路径编码，每处分叉至多 \(\lambda\)，总大小至多 \(\lambda\)。给定 \(K[b]\) 中的一个实数，对其实数名的每个成员位选这样的表达式，并将可数棵树、节点标记及叶子的坐标合编为 \(A\subseteq\lambda\)，全部在 \(K\) 内进行。在 \(L[A,b]\) 中用实际的 \(b\) 评估全部良基树，就得到同一个实数。这个附加条件涉及 \(b\) 所在扩张的链条件。原宇宙中是否有满足它及初段条件的端点满射仍待解决。

若 \(\rho\ge\Theta\)，整个 \(Z\) 也被拉回，遂有 \(K[b]=L[Z,b]\subseteq W\)，从而 \(\mathbb R^{K[b]}=Q\)。Levinson–Trang 定理 4.12 给出 \(\Theta<(\delta^+)^V\)，所以 \(\rho=\Theta\) 在原 \(V\) 确实有势 \(\delta\)。尚需为这个值域取得每个真初段保实数的满射。若只取 \(\rho=\lambda<\Theta\)，仍须说明高于 \(\lambda\) 的生成参数如何参与新实数的产生。[Levinson–Trang，定理 4.12](https://arxiv.org/pdf/2501.05954#page=10) · [较大值域的分支条件与实际候选](ULTIMATE_L_REALS.md)

## Solovay 测度给出覆盖，并指出枚举的障碍

在 \(D\) 中，设 \(X\) 是从序数参数可定义且有实数满射到的非空集合。由 \(\mathrm{AD}_{\mathbb R}\)，\(\mathcal P_{\omega_1}(\mathbb R^*)\) 的 club 滤子是 Solovay 正规细测度。取任一 \(\pi:\mathbb R^*\twoheadrightarrow X\)，沿 \(y\mapsto\pi[y]\) 推前，所得 \(\mu_X\) 是 \(\mathcal P_{\omega_1}(X)\) 上唯一的正规细可数完备测度，故可由 \(X\) 定义。在这里 \(\omega_1=\delta\) 按 \(D\) 计算，\(\mathbb R^*=\mathbb R^{V[G]}\)。[Chan–Trang，§2、事实 2.4 前的 Solovay–Woodin 定理](https://williamchan-math.github.io/papers/infty_borel_codes_natural_models.pdf#page=7) · [Trang，实数集上的 club 与 Solovay 测度](https://www.math.uci.edu/~ntrang/Unique.pdf#page=3)

把首个坏实数选择施于 \(\sigma\in\mathcal P_{\omega_1}(X)\)。\(\mu_X\) 逐位选出的实数为 OD，经可数交可知
\[
 {\cal S}_X=\{\sigma:\mathrm{OD}^D(\sigma)\cap\mathbb R=Q\}\in\mu_X .
 \tag{4}
\]
它在 \(\mathcal P_{\omega_1}(\mathbb R^*)\) 上的原像含一个 club，取 \(D\) 中的一个有限元闭包函数 \(F\) 为见证，即每个闭于 \(F\) 的可数实集均属原像。可数多个函数也可一道使用。

下面将 (4) 变成 **\(V[G]\) 中可用的闭包函数**。仅在含选择公理的 \(V[G]\) 取右逆 \(d:X\to\mathbb R^*\)。对每个有限 \(F\)-项 \(\tau\)，定义 \(f_\tau(\vec x)=\pi(\tau^F(d[\vec x]))\)，其中 \(d[\vec x]\) 表示逐项代入。若非空可数 \(\sigma\subseteq X\) 闭于这可数套 \(f_\tau\)，则 \(d[\sigma]\) 在 \(F\) 下的壳 \(y\) 是可数实集，且 \(\pi[y]=\sigma\)。\(V[G]\) 中的可数实集可由一个实数编码，所以 \(y\in D\)。由 \(F\) 的选择，\(\sigma\in{\cal S}_X\)。整个论证没有在 \(D\) 中选取 \(\pi\) 的右逆。

**对所有小集合的地模型覆盖。** 令 \(X=\zeta<\Theta\) 是非零序数。在 \(V\) 中，对每个有限元组 \(t\) 及每个函数 \(f_\tau\) 的名字，取决定其在 \(t\) 上取值的极大反链。链条件使所有可能值合成 \(<\delta\) 大小的序数集。闭于全部这些多值运算的 \(\delta\)-小集合形成 \(V\) 中 \(\mathcal P_\delta(\zeta)\) 的一个 club。对其中非空的 \(s\)，坍塌后 \(s\) 可数且闭于每个 \(f_\tau\)，所以 \(s\in{\cal S}_\zeta\)。给任意地模型小集 \(a\subseteq\zeta\)，对上述多值运算取 \(\omega\) 步封闭，即得到含 \(a\) 的这样的 \(s\)。尤其可同时有 \(s\in V\) 与 \(\mathbb R^{K[s]}=Q\)。

**在端点缺失哪一种枚举。** 在 \(D\) 内取 \(X=\lambda\)。\(\mu_\lambda\)-几乎处处 \(s\cap\delta\) 是一个序数 \(\eta\)。说明这一步时，可在 \(D\) 给每个 \(\alpha<\delta\) 单独取 \(\omega\) 到 \(\alpha\) 的枚举。精细地说，对固定 \(\alpha\) 与固定的枚举，可数完备和细性使 \(\{s:\alpha\subseteq s\}\) 入测度。现在应用正规性取 \(\alpha\in s\cap\delta\) 的对角交，不需要同时选择这些枚举。

在测度一集合上，\(\mathrm{HOD}_s^D\) 中不存在从 \(\eta\) 到 \(s\) 的满射。若相反，在测度正集上取由 \(s\) 及序数定义的最小码满射 \(u_s\)。对每个 \(\xi<\lambda\)，在含 \(\xi\) 的那些 \(s\) 上，\(\xi\) 的最小 \(u_s\)-原像属于 \(\eta=s\cap\delta\)，由正规性在测度一集合上等于某个 \(i_\xi<\delta\)。不同的 \(\xi\) 须给不同的常值，否则在两测度一集合的交上同一函数同一位置将有两个值。取唯一常值使整个 \(\xi\mapsto i_\xi\) 在 \(D\) 中给出 \(\lambda\to\delta\) 的单射，与 \(\lambda=\omega_2^D\) 矛盾。这里 \(s\) 是序数集，确实属于 \(\mathrm{HOD}_s^D\)。把这一测度一条件与 (4) 取交，再像上段一样下推至原 \(V\) 的 club。固定任一 \(V\) 的双射 \(\delta\leftrightarrow\lambda\)，还可要求 \(s\) 对它及其逆封闭，于是 \(|s|^V=|\eta|^V\)。外部短枚举因而存在，但不能在 \(\mathrm{HOD}_s^D\) 或 \(K[s]\) 内读出。

## 原宇宙与派生模型共同实现的基数比较

**定理。** 给定 \(\delta\le\nu\le\rho<\Theta^D\) 及一个预先固定的 \(\xi<\delta\)，以下两项等价。

1. \(D\models |\nu|=|\rho|\)。
2. 存在同在 \(V,D\) 中的双射 \(e:\nu\leftrightarrow\rho\)，且 \(\mathcal P(\xi)^{K[e]}=\mathcal P(\xi)^K\)。

第二项蕴含第一项，因为 \(D\) 本身含此双射。取 \(\nu=\delta\) 及 \(\xi=\omega\)，得对每个 \(\delta\le\rho<\lambda\)，有 \(e\in V\cap D\) 满足
\[
                  e:\delta\longleftrightarrow\rho,\qquad
                  \mathbb R^{K[e]}=Q .
 \tag{5}
\]
特别可取 \(\rho=(\delta^+)^K\)，因为 \(K\) 认为 \(\lambda\) 强不可达。这时可预先指定任意 \(\xi<\delta\) 并保护 \(\mathcal P^K(\xi)\)。若保护 \(\mathcal P^K(\delta)\)，则连 \(\delta\times\delta\) 上的良序码都未增加，因而 \((\delta^+)^K\) 仍是后继基数，不能有上述双射。定理的选择依赖于 \(\nu,\rho,\xi\)。

**第一步，对完整函数取 Solovay 测度。** 在 \(D\) 内且假设第一项，令
\[
                X=\{h:h:\nu\twoheadrightarrow\rho\}.
\]
\(X\) 非空。图为 \(\nu\times\rho\) 的子集；在 \(L\) 内即可将该乘积与 \(\rho\) 双射。因 \(\rho<\Theta^D\)，Moschovakis 编码引理给出实数到这个幂集的满射，进而给出到 \(X\) 的满射。现在对 \(\sigma\in\mathcal P_{\omega_1}(X)\) 取首个由 \(\sigma\) 及序数定义而不在 \(K\) 的 \(\xi\) 子集，若不存在便取空集。\(X,\mu_X\) 及此选择规则都是 OD，所以逐位的测度多数值在 \(K\)。\(\xi<\omega_1^D\) 在 \(D\) 中可数，故可数完备性同时决定全部成员位；首个坏子集的选择迫使 \(\mu_X\)-几乎处处没有坏子集。上节的 club 与闭包函数证明因而给出 \(V[G]\) 中可数套函数 \(f_n:X^{<\omega}\to X\)，其非空可数闭集 \(\sigma\) 全满足 \(\mathrm{OD}^D(\sigma)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\)。

**第二步，将闭包放在名字上。** 用 \(\mathbb P=\mathrm{Col}(\omega,{<}\delta)\) 的有限部分函数表示，每个坍塌因子都有自然数坐标。用一个固定双射把这些坐标识别为 \(\mathbb Z\)。取可数群 \(\{\tau_k:k\in\mathbb Z\}\)，在每个因子上同时将整数坐标平移 \(k\)，保持因子和赋值不变。对任意条件 \(p\)，
\[
                    \{q:\exists k\in\mathbb Z\ (q\le\tau_k(p))\}
                    \quad\text{稠密。}                              \tag{6}
\]
因为对任给有限条件，可将 \(p\) 的有限整数坐标移至与它错开，然后取两者的并。于是每个实际泛型都包含每个地模型 \(p\) 的某个平移。

在 \(V\) 中使用在所有泛型扩张里计算 \(D,X\) 的统一名字，其定义只有固定地模型参数及序数。任一平移保持 \(\dot X\) 的强迫等值。由最大原理选顶条件强迫属于 \(\dot X\) 的名字 \(t_0\)，并选顶条件强迫满足第一步结论的整列名字 \(\langle\dot f_n:n<\omega\rangle\)。从 \(t_0\) 出发形成一个非空可数地模型名字集 \(S\)，满足两种封闭性。

- \(t\in S\) 时，\(\tau_k(t)\in S\) 对所有 \(k\in\mathbb Z\) 成立。
- 给 \(\vec t\in S^{<\omega}\) 及合适元数的 \(n\)，\(S\) 含一个名字，其值由顶条件强迫等于 \(\dot f_n(\vec t)\)。

只需按 \(\omega\) 步递归，每次取可数个名字。可固定一个包含初始名字和相应名字运算的足够大集合秩段，或用标准名字的函数求值运算逐项取名。每个名字仍由顶条件强迫属于 \(\dot X\)。

在 \(V[G]\) 中令 \(\sigma_G=\{t_G:t\in S\}\)。它非空、可数、闭于每个 \(f_n\)，故 \(\sigma_G\in D\)，而且由 \(\sigma_G\) 和序数定义的每个 \(\xi\) 子集都在 \(K\)。

**第三步，在 \(V\) 读出整张值表。** 对每个 \(i<\nu\) 定义
\[
 a(i)=\{\beta<\rho:\exists t\in S\ \exists p\in\mathbb P\
                           p\Vdash t(\check i)=\check\beta\}.
\]
定义在 \(V\) 使用强迫关系，所以整张 \(a\) 已属于 \(V\)。在 \(V[G]\) 中有逐坐标的精确等式
\[
                        a(i)=\{h(i):h\in\sigma_G\}.                 \tag{7}
\]
右侧的每个值由真值引理进入左侧。反过来，取左侧的 \(t,p,\beta\)。由 (6) 有 \(k\) 使 \(\tau_k(p)\in G\)，它强迫 \(\tau_k(t)(\check i)=\check\beta\)。由名字集的平移封闭性，\((\tau_k(t))_G\in\sigma_G\)，证明 (7)。

右侧在 \(D\) 由 \(\sigma_G\) 及序数确定。每行是可数的序数集，故 \(\operatorname{otp}(a(i))<\delta\)。行的并为整个 \(\rho\)，因为 \(\sigma_G\) 的任一成员本身就是满射。以 \((i,\alpha)\in\nu\times\delta\) 读出 \(a(i)\) 中第 \(\alpha\) 项，越界时取 \(0\)。在 \(L\) 内取典范双射 \(\nu\leftrightarrow\nu\times\delta\)，即可得到 \(\nu\) 到 \(\rho\) 的满射。取首次出现，再与自然包含 \(\nu\hookrightarrow\rho\) 联用 Cantor–Bernstein，规范得到双射 \(e\)。这些运算仅用 \(a,\nu,\delta,\rho\)，因此结果同在 \(V\) 及 \(\mathrm{HOD}_{\sigma_G}^{D}\)。后者含 \(K\) 且保持所指定的 \(\mathcal P^K(\xi)\)，故 \(K[e]\) 亦然。∎

在 \(\nu=\delta,\rho=\lambda\) 时，第一步的 \(X\) 在 \(D\) 中为空。若改用所有有界值域的函数，每个名字的值域上界由大小 \(<\delta\) 的反链决定。因为 \(\operatorname{cf}^{V}(\lambda)=\delta\)，可数个名字的全部可能上界仍有共同的界。式 (7) 在这种替换下只能交出一个有界值表。这是 (5) 到端点尚待跨越的地方。

**可以带上已选的安全参数。** 若序数集 \(p\in V\cap D\) 已满足 \(\mathrm{OD}^D(p)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\)，第一步在 \((p,\sigma)\) 下寻找首个坏子集；测度多数值现在由 \(p\) 及序数定义，仍在 \(K\)。名字群固定 \(\check p\)，余下证明逐项成立，得到同在 \(V,D\) 的双射 \(e\)，且 \(\mathrm{OD}^D(p,e)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\)。特别地，给 \(Y_\alpha\cap V\) 中的一个初段及任意 \(V\) 中大小小于 \(\delta\) 的 \(a\subseteq\lambda\)，由 \(\operatorname{cf}^V(\lambda)=\delta\) 取 \(\delta\le\rho<\lambda\) 包住 \(a\)。以上述初段作 \(p\)、取 \(\xi=\omega\)，以所得 \(\delta\to\rho\) 双射的一个有界初段覆盖 \(a\)，再接至 \(p\) 末尾。所得 \(V\) 中的延长仍属于相应的 \(Y_\beta\)，其中 \(\beta<\delta\)。这给每个小覆盖要求一个实际的延长。

**超紧测度的典型小集合恰好落在其自身的端点。** 在 \(V\) 中令 \(F(\kappa)\) 为 \(\mathrm{Col}(\omega,{<}\kappa)\) 后的粗体第二射影序数 \(\boldsymbol\delta^1_2\)。它是实数上带实参数的 \(\Delta^1_2\) 预良序之长度的上确界；可取坍塌给出的统一强迫定义，齐性决定其唯一值。凡不可达 \(\kappa\) 是 Woodin 基数的极限，其派生模型含坍塌后的所有实数且满足 AD。相同实数给出相同射影预良序及其序型，而 Martin 的定理给 \(\boldsymbol\delta^1_2=\omega_2\)。因而 \(F(\kappa)\) 就是该派生模型的 \(\omega_2\)，特别 \(F(\delta)=\lambda\)。[Chan–Jackson–Trang，射影序数与 \(\omega_2\) 的计算](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/55241881F18383BAD1E30856BBE86E71/S0022481225101515a.pdf#page=4) · [Woodin 2026，派生模型定理 5.7–5.8](https://doi.org/10.1007/s11537-026-2541-4)

在原 \(V\) 中也可直接读出该端点：
\[
 \lambda=\sup_{\alpha<\delta}\ \sup_{A\in\mathcal P(\alpha)^V}
                              (\delta^+)^{L[A]},\qquad
                   (\delta^+)^{L[A]}<\lambda\quad(A\subseteq\alpha<\delta).
 \tag{8}
\]
有实数的锐时，第二射影序数等于第二统一不可辨识元 \(u_2\)，也等于对所有实数 \(x\) 的 \((\omega_1^+)^{L[x]}\) 取上确界。在 \(V[G]\) 中 \(\omega_1=\delta\)；存在足够大的可测基数保证每个实数有锐。任意地面有界 \(A\) 在 \(V[G]\) 有实码 \(x\)，故 \(L[A]\subseteq L[x]\)。反向取任意 \(x\in\mathbb R^{V[G]}\)。它的 nice 名字已有界于坍塌的某个因子段；在 \(V\) 用一个有界 \(A\subset\delta\) 编码这份名字、该小偏序及一个长度小于 \(\delta\) 的枚举。相应泛型 \(g\) 在 \(L[A]\) 上也泛型，\(x\in L[A][g]\)，而该小强迫在 \(L[A]\) 中保持 \(\delta\) 和它的后继。这证明了上确界等式。Friedman 已明确讨论了有界基数参数的第二统一不可辨识元及其低处直极限描述。[De Bondt–Veličković，§2.2](https://arxiv.org/pdf/2212.13797#page=4) · [Friedman，定理 2 后的注](https://www.ams.org/proc/1996-124-07/S0002-9939-96-03297-2/S0002-9939-96-03297-2.pdf#page=3)

为见严格性，在 \(D\) 内有 \(A\) 的实码且有 \(\lambda\) 上的均匀 \(\lambda\)-完备超滤。若 \(L[A]\) 的 \(\delta\) 后继达到 \(\lambda\)，其选择公理使 \(\lambda\) 单射到 \(\mathcal P(\delta)\)；对该单射的函数值逐位取多数，以 \(\lambda\)-完备性取 \(\delta\) 个测度一集合的交，函数却在测度一集上常值。因此对于 \(\delta\le\rho\)，\(\rho<\lambda\) 恰好等价于存在一个有界地面 \(A\)，使 \(L[A]\) 有 \(\delta\) 到 \(\rho\) 的满射。式 (8) 内层上确界作为 \(\alpha\) 的函数给出从 \(\delta\) 到 \(\lambda\) 的规范非降共尾函数；因 \(|\mathcal P(\alpha)|^V<\delta=\operatorname{cf}^V(\lambda)\)，其每个值严格小于 \(\lambda\)。完整函数不在 \(D\)，其中 \(\lambda\) 正则。新添有界参数的小强迫也保持 (8) 的上确界：对每个新有界参数，将名字及大小小于 \(\delta\) 的偏序编码入一个旧的有界参数，重复上述保后继论证，旧参数则继续贡献其原值。这里只对端点取值给出不变性。

给定 \(V\) 中 \(\mathcal P_\delta(\lambda)\) 上任一正规细超紧测度 \(U\)，有
\[
           \operatorname{otp}(s)=F(s\cap\delta)
           \quad\text{对 }U\text{-几乎每个 }s\text{ 成立。}
\]
设 \(j:V\to M=\mathrm{Ult}(V,U)\)。外部 \(\lambda\)-列封闭性确保 \(M\) 和 \(V\) 对 \(\mathrm{Col}(\omega,{<}\delta)\) 使用同一偏序，且每个实数的 nice 名字都在 \(M\)。因此同一个 \(G\) 给出具有完全相同实数的 \(M[G],V[G]\)，有 \(F^M(\delta)=F^V(\delta)=\lambda\)。在超幂中，\([s\mapsto s\cap\delta]_U=\delta\)，而 \([s\mapsto\operatorname{otp}(s)]_U=\operatorname{otp}(j[\lambda])=\lambda\)。Łoś 定理给出等式。又因两边含相同的 \(V_{\delta+1}\)，临界点 \(\delta\) 在 \(M\) 仍不可达且是 Woodin 基数的极限，故 \(U\)-几乎每个 \(s\cap\delta\) 都满足上述派生模型的适用条件。在这些指标上，只知道对每个严格小于局部端点的目标分别有双射，仍未提供对 \(s\) 全部序型的枚举。

## 将安全双射压成低于临界点的地面参数

**定理。** 令 \(A\in V\cap D\) 是 \(\delta\) 的子集，固定 \(\xi<\delta\)。则存在 \(V\) 中一个有界于 \(\delta\) 的序数集 \(B\)，满足
\[
 A\in L[B],\qquad
 \mathrm{OD}^{D}(B)\cap\mathcal P(\xi)
      =\mathrm{OD}^{D}(A)\cap\mathcal P(\xi).                    \tag{9}
\]
有界地面序数集在坍塌后有实码，因而 \(B\) 本身也属于 \(D\)。特别地，在式 (8) 中可只对满足 \(\mathrm{OD}^D(B)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\) 的有界 \(B\) 取上确界，所得仍为 \(\lambda\)。为此给任意 \(\delta\le\rho<\lambda\) 使用 (5) 证明中的双射 \(e:\delta\leftrightarrow\rho\)，令 \(A\) 编码 \(i\mathrel{<_{e}} j\iff e(i)<e(j)\)。这条序数关系与 \(e\) 可以相互定义；二者都保持指定的 \(\xi\) 子集。由 (9)，\(L[B]\) 通过良序坍塌恢复 \(e\)，故 \(\rho<(\delta^+)^{L[B]}\)。

**取同样给出 \(A\) 的实数。** Solovay 的定理说，AD 下每个 \(\omega_1\) 子集都属于某个 \(L[x]\)，其中 \(x\) 是实数，且可用同一个公式从 \(x\) 与序数识别其成员。在 \(D\) 中应用，取从某个 \(x\) 唯一定义 \(A\) 的相对 \(L[x]\) 公式，将 \(\delta\) 及所需的有限序数参数固定。令 \(T\) 为所有给出同一个 \(A\) 的实数。它非空、可由 \(A\) 及序数定义，且有实数到 \(T\) 的满射。[Solovay 定理及证明，Chan 事实 4.16](https://williamchan-math.github.io/papers/intro_combinatorics_determinacy.pdf#page=13)

对 \(T\) 上的可数子集使用 Solovay 测度。以 \(A\) 作参数，在每个 \(\sigma\) 上取首个由 \(A,\sigma\) 与序数定义、却不属于 \(\mathrm{OD}^D(A)\) 的 \(\xi\) 子集，默认值取空集。多数值属于 \(\mathrm{OD}^D(A)\)，而 \(\xi\) 在 \(D\) 可数。所以几乎处处有 \(\mathrm{OD}^D(A,\sigma)\cap\mathcal P(\xi)=\mathrm{OD}^D(A)\cap\mathcal P(\xi)\)。按 (4) 至 (7) 的闭包与名字构造，选得非空可数 \(\sigma_G\subseteq T\)，满足该等式。所用的实数名字集 \(S\in V\) 对全部平移封闭，使 \(\dot\sigma=\{(t,1):t\in S\}\) 在每个平移动作下不变。由于 (6)，以 \(\dot\sigma\)、地面序数及可定义的构造为参数的每个语句都由顶条件决定。特别地，由 \(\sigma_G\) 与序数在 \(L(\sigma_G)\) 定义的序数集都在 \(V\) 中：逐一用顶条件的强迫关系决定其成员即可。

**实数名字有共同的小支撑。** 给 \(S\) 的每个成员取一个顶条件强迫相等的 nice 实数名字。坍塌的 \(\delta\)-链条件和正则性使这些可数多个名字的全部支撑有共同界 \(\mu<\delta\)。于是 \(\sigma_G\) 整个属于小扩张 \(V[g]\)，其中 \(g=G\restriction\mu\)。\(\delta\) 在该扩张仍强不可达。令 \(M=L(\sigma_G)\) 以传递闭包为构造的基，令 \(H=\mathrm{HOD}^{M}_{\{\sigma_G\}}\)，仅将 \(\sigma_G\) 整体作单个参数。\(M\) 在 \(V[g]\) 与 \(D\) 中逐层相同。每个 \(x\in\sigma_G\) 都通过选定的同一公式在 \(L[x]\) 定义同一个 \(A\)。所以 \(A\) 在 \(M\) 由 \(\sigma_G\) 与序数定义，并且是序数集，故 \(A\in H\)。

**在小支撑所见的模型内使用点泛型。** 固定任一 \(x\in\sigma_G\)。在 \(M\) 中以序数码表示实数空间的全部非空 \(\mathrm{OD}^{M}(\sigma_G)\) 子集，按所编码点集的包含排序，得到 \(P\in H\)。每条 \(H\) 中的极大反链之并覆盖实数空间，否则其补仍给一个非空条件。故 \(x\) 所在点集的代码组成 \(H\)-泛型滤子 \(h\)；从写下各比特值的条件可读回 \(x\in H[h]\)。在 \(V[g]\) 中，每个条件都对应 \(\mathbb R^M\) 的不同子集。因而 \(|P|^{V[g]}\le 2^{2^{\aleph_0}}{}^{V[g]}<\delta\)。\(H\) 有选择公理，且其对 \(P\) 的最小枚举长度也必为小于 \(\delta\) 的序数，否则外部会得到 \(\delta\) 到 \(P\) 的单射。[Vopěnka 点强迫](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=5)

在 \(H\) 中把这个小偏序的有序数呈示和 \(x\) 的 nice 名字合编进有界 \(B\subset\delta\)，并按同一呈示重命名 \(h\)。于是 \(x\in L[B][h]\)，而 \(h\) 对 \(H\) 和 \(L[B]\) 都泛型。此时 \(A\in H\cap L[B][h]\)。取 \(L[B]\) 中的名字 \(t\) 使 \(t_h=A\)。在 \(H\) 由真值引理取 \(p\in h\) 强迫 \(t=\check A\)。对每个 \(i<\delta\)，两个模型的原子强迫关系 \(p\Vdash\check i\in t\) 相同，因为偏序和名字的递归完全相同。在 \(L[B]\) 内依此分离即得 \(A\in L[B]\)。

最后，\(B\in H\) 是序数集，故在 \(M\) 由 \(\sigma_G\) 与序数定义。平移齐性给 \(B\in V\)，而 \(D\) 中可从 \(\sigma_G\) 定义整个 \(M\)。所以由 \(B\) 定义的 \(\xi\) 子集都属于 \(\mathrm{OD}^D(A,\sigma_G)\)，这给出 (9) 的一个包含。另一个包含来自 \(A\in L[B]\) 的典范良序。∎

式 (9) 的证明对任何 \(V\) 中的序数集 \(A\) 都成立，只要 \(A\in L[x]\) 对某个坍塌后的实数 \(x\) 成立；在 \(A\subseteq\delta\) 的情形这个前提由 Solovay 定理保证。去掉幂集条件，还得到对每个 \(\delta\le\rho<\lambda\) 的地面等式
\[
 \mathcal P(\rho)^D\cap V
  =\bigcup_{\gamma<\delta,\ B\in\mathcal P(\gamma)^V}
                                    \mathcal P(\rho)^{L[B]} .        \tag{10}
\]
给左边的 \(a\)，用 (5) 的地面双射 \(e:\delta\leftrightarrow\rho\) 把 \(e\) 的良序码和 \(e^{-1}[a]\) 合为 \(\delta\) 的一个子集，再用 (9)。右边的每个有界地面参数在 \(D\) 有实码，故其相对构造类包含在 \(D\)。在端点，一条真正的 \(\delta\leftrightarrow\lambda\) 双射的良序码必越出 (10) 右边的全部有界参数模型，见 (8)。

式 (10) 可以在两边同时保留指定的幂集条件。左边只取满足 \(\mathrm{OD}^D(a)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\) 的 \(a\)，右边只取满足相同条件的有界 \(B\)，等式仍成立。具体地，带 \(a\) 作参数应用 (5) 的相对版本，先使 \((a,e)\) 共同保持指定的幂集，再作上述编码。反向由 \(a\in L[B]\) 得 \(a\in\mathrm{OD}^D(B)\)。右边使用 \(K[B]\) 也给出完全相同的族，因为其序数集都在 \(\mathrm{OD}^D(B)\) 内。这个族在 \(\rho=\delta\) 时不能整个作为一个元素落入某个这样的 \(K[B]\)。确实，测度的逐位论证使每个 \(K[B]\subseteq D\) 的 \(\delta\) 后继严格小于 \(\lambda\)，而全族含每个 \(\delta\le\rho'<\lambda\) 的双射关系码。

**可以让 \(L[B]\) 本身包含指定的整个低秩段。** 给 \(\beta<\delta\)、\(\delta\le\rho<\lambda\)，在 \(K\) 中把 \(V_\beta^K\) 编码成大小至多 \(\xi<\delta\) 的序数集 \(a\)，其中 \(\xi\) 也界住 \(V_\beta^K\) 的势。这用到 \(\delta\) 在 \(K\) 不可达。要求双射 \(e:\delta\leftrightarrow\rho\) 保护 \(\mathcal P^K(\xi)\)，将 \(a\) 与 \(e\) 的良序码一同用 (9) 压缩。则 \(a,e\in L[B]\)，且 \(K[B]\) 与 \(K\) 的 \(\xi\) 子集完全相同。按秩归纳，对于 \(\alpha<\beta\)，一个 \(V_\alpha^K\) 的新子集可沿 \(K\) 中的 \(\xi\) 长枚举拉回，故早已在 \(K\)。于是
\[
               V_\beta^{L[B]}=V_\beta^K,\qquad
               L[B]\models |\rho|=\delta .
\]
一个包含 \(\mathbb R^K\) 的固定秩段就能使这些独立的 ZFC 内模型本身具有准确的实部。

**固定幂集的量词有实际边界。** 取 \(\rho=(\delta^+)^K\)，则 (9) 的有界 \(B\notin K\)。因 \(B\subset\gamma<\delta\)，模型 \(K[B]\) 的第一个与 \(K\) 不同的幂集出现在 \((\xi,\delta)\) 中；预先指定的 \(\xi\) 可以任意大。甚至有一个固定 \(A\in K\cap\mathcal P(\delta)\)，不能在 (9) 中让同一有界 \(B\) 同时保护所有 \(\xi<\delta\)。为见此，在 \(K\) 内按 \(\mathrm{Col}(\omega,{<}\delta)\) 坍塌。由 \(\mathrm{AD}_{\mathbb R}^D\)，\(\Theta\) 在 \(K\) 中是 Woodin 基数的极限。其共尾性不可数，因为 \(D\) 中的可数选择会把一列共尾高度上的实数满射合成到 \(\Theta\) 的满射。故 \(\delta\) 以上有 \(\omega\) 个 Woodin 再有一个可测基数，这次小坍塌后 \(L(\mathbb R)\) 满足 AD。记该 \(L(\mathbb R)\) 中的 \(\omega_2\) 为 \(\lambda_K\)。其全部实数可满射到 \(\lambda_K\)，故 \(\lambda_K<(\delta^+)^K\)。对每个有界 \(b\in K\)，相同的实码与测度论证给 \((\delta^+)^{L[b]}<\lambda_K\)；式 (8) 的小名字证明在 \(K\) 内还给出这些后继的上确界恰为 \(\lambda_K\)。[Woodin 2026，定理 5.2、6.3](https://doi.org/10.1007/s11537-026-2541-4)

因为 \(b\) 的支撑低于 \(\delta\)，相对凝聚在 \(L[b]\) 内将 \(\delta\) 的每个子集放进 \(L_{(\delta^+)^{L[b]}}[b]\)：取一个大小 \(\delta\) 的壳，包含全部 \(\delta\) 以下序数、\(b\) 和给定子集，再作传递坍塌即可。因此 \(|\mathcal P(\delta)^{L[b]}|^K\le\delta\)，而 \(K\) 中有界参数总共也只有 \(\delta\) 个。取 \(A\in \mathcal P^K(\delta)\) 在这些模型的并之外。若一个 (9) 的 \(B\) 对所有 \(\xi<\delta\) 成立，取足以包含 \(B\) 的 \(\xi\)，就有 \(B\in K\)，与 \(A\in L[B]\) 矛盾。

**两个单独安全的有界参数能共同恢复任意给定的低秩集合。** 对每个 \(u\in V_\delta\) 及每个 \(\xi<\delta\)，存在有界的地面序数集 \(B_0,B_1\subset\delta\)，使
\[
  u\in L[B_0,B_1],\qquad
  \mathrm{OD}^D(B_i)\cap\mathcal P(\xi)=\mathcal P^K(\xi)
                  \quad(i=0,1).                                    \tag{11}
\]
在 \(V\) 用一份 \(a\subseteq\eta<\delta\) 编码 \(u\) 的带根传递闭包。在开头定理中取保护 \(\mathcal P^K(\delta)\) 的 club 和相应的地面长列 \(c\)。对 \(j<\eta\)，令 \(t_0(j)=c(3\cdot j+1)\)。若 \(j\in a\)，取 \(t_1(j)=c(3\cdot j+2)\)，其余取 \(c(3\cdot j)\)。两列各自严格递增、正确型，取值都在同一个 club 中。在 \(V\) 所选的共尾性数组及这两列在坍塌后均可数，因而属于 \(D\)。式 (3) 逐列保证它们各自保护全部 \(\mathcal P^K(\delta)\)。但从两列可直接读回 \(j\in a\iff t_0(j)<t_1(j)\)。它们的值域同界于某个 \(\rho<\lambda\)，每列就是自己值域的递增枚举。对这两个值域分别用带幂集条件的 (10) 选 \(B_0,B_1\)，即得 (11)。固定 \(\eta,\xi\) 时，\(B_0\) 可以独立于 \(a\) 选定。

例如可取 \(u=\mathbb R^V\) 本身，两个模型各自保实数，而合在一起得到原宇宙的全部实数；若 \(\mathbb R^V\ne Q\)，这给出原地模型中的反例。也可对任意 \(\beta<\delta\) 取 \(u=V_\beta^V\)。由此，单个参数均满足的幂集要求，在选择第二个参数时需要针对第一个参数重新检验。

## 驻定多个较低的测度可与整个 \(K\) 共同放入模型

固定 \(\xi<\delta\)。有驻定多个在 \(V\) 可测的 \(\eta<\delta\)，以及对应的有界地面序数集 \(Z_\eta\subset\delta\)，使 \(M_\eta=K[Z_\eta]\) 保护 \(\mathcal P^K(\xi)\)，并包含
\[
 H_\eta=\mathrm{HOD}^{L(\mathbb R_\eta)},\qquad
 \mathbb R_\eta=\mathbb R^{V[G\restriction\eta]}.
\]
特别地，\(H_\eta\) 在 \(\eta\) 上的 Solovay 正规测度 \(U_\eta\) 也属于 \(M_\eta\)。它的每个成员都含一个原 \(V\) 的 \(\eta\)-club。因此该测度在更大的 \(M_\eta\) 内可生成一个真的正规 \(\eta\)-完备滤子，且外部每个 \(V\) 的 \(\eta\) 上正规测度均扩张 \(U_\eta\)。这提供了属于同一保幂集模型的实际测度对象及外部扩张；\(U_\eta\) 本身的定义域是 \(\mathcal P^{H_\eta}(\eta)\)，更大模型内的超滤存在性还须另证。[测度的迹、滤子及超滤扩张](ULTIMATE_L_MEASURES.md)

**证明。** 在 (4) 中取 \(X=\mathbb R^*\)，以同样的逐位证明保护固定的 \(\mathcal P^K(\xi)\)。对所得外层可数套闭包函数，固定坍塌名字，并在地面给每个 nice 实数名字的有限元组指定其像的一个等价 nice 名字。每个输入输出名字的秩都小于 \(\delta\)。\(\delta\) 的强不可达性给一地面 club \(E\)，使这套名字运算把 \(V_\eta\) 映进 \(V_\eta\)（\(\eta\in E\)）。给 \(E\) 中不可达的 \(\eta\)，较小坍塌的 \(\eta\)-链条件说明 \(\mathbb R_\eta\) 正是这些 \(V_\eta\) 中实数名字的取值集。若名字原先只在初始因子上为 nice，也可直接用同一位的正反反链呈示，把它作为全坍塌名字。故 \(\mathbb R_\eta\) 闭于全部选定的函数，在全坍塌后又是一个可数实集。由 (4) 的加强版，\(\mathrm{OD}^D(\mathbb R_\eta)\cap\mathcal P(\xi)=\mathcal P^K(\xi)\)。可取驻定多个在 \(V\) 可测的这种 \(\eta\)：取 \(\delta\) 的一个足够长的超紧嵌入，使其目标含 \(\delta\) 的一个真实正规测度，再投影到 \(\delta\)；所获正规测度集中在原来的可测基数上。

在 \(V[G\restriction\eta]\) 中有足够多的 Woodin 基数使 \(L(\mathbb R_\eta)\) 满足 AD，且其 \(\omega_1=\eta\)。取 Woodin 的有界生成参数使 \(H_\eta=L[Z_\eta]\)。它的支撑至多为 \(\Theta^{L(\mathbb R_\eta)}\le(\eta^+)^V<\delta\)，因为较小坍塌后的实数势为 \(\eta\)。该模型的所有 OD 序数集都由小坍塌的齐性落回 \(V\)。而 \(L(\mathbb R_\eta)\) 在 \(D\) 从 \(\mathbb R_\eta\) 定义，故 \(Z_\eta\) 由此同一参数及序数定义，\(K[Z_\eta]\) 保护指定的幂集。\(U_\eta\) 是可数闭无界滤子在 \(H_\eta\) 的限制，每个成员在 \(L(\mathbb R_\eta)\) 含 \(\eta\)-club。到 \(V[G\restriction\eta]\) 仍是 club；前面的链条件下推给地面子 club。最后，在 \(M_\eta\) 中从 \(U_\eta\) 和尾部出发，依次作上闭、长度小于 \(\eta\) 的交和对角交，直到集合上的运算稳定。外部每一步均保留含 \(V\)-club 的性质，故不会出现空集。∎ [Solovay 的闭无界测度，Woodin 2017 定理 7.20](https://doi.org/10.1017/bsl.2016.34)

这同一批参数的支撑和后继势还有同时成立的界：
\[
 Z_\eta\subseteq(\eta^+)^V,\qquad
 (\delta^+)^{L[Z_\eta]}
      >\sup\{(\delta^+)^{L[b]}:b\in\mathcal P(\gamma)^V,\ \gamma<\eta\}.
\]
对 \(x\in\mathbb R_\eta\)，记 \(v_x=(\delta^+)^{L[x]}\)。在 \(L[x^\#]\) 内，\(\delta\) 的后继是 \(L[x]\) 的 Silver 不可辨识元，故在 \(L[x]\) 强不可达，严格大于 \(v_x\)。这里用的是有锐时的通常计算：在 \(L[x^\#]\) 内用有限个早期不可辨识元和可数多个 Skolem 项表示序数，不可辨识元列的第 \(\alpha\) 项之势至多 \(\max(\aleph_0,|\alpha|)\)；所以每个不可数基数均为该列的闭包值。由 \(L[x^\#]\) 的典范良序取一个满射 \(f_x:\delta\to v_x\)。在 \(L(\mathbb R_\eta)\) 中，数据 \(a(i)=\{f_x(i):x\in\mathbb R_\eta\}\) 的序数表由 \(\delta\) 定义，故在 \(H_\eta\)。每行在 \(V[G\restriction\eta]\) 的势至多 \(\eta\)，其递增序型小于 \((\eta^+)^V<\delta\)。逐行排序便得 \(H_\eta\) 中的 \(\delta\) 到 \(\sup_x v_x\) 的满射。式 (8) 的小名字论证用 \(\eta\) 作支撑界、保留 \(\delta\) 作后继计算基数，恰给出 \(\sup_x v_x\) 等于所示右端。因此支撑至多 \((\eta^+)^V\) 的一个共同安全参数，已使这个后继严格高于所有 \(\eta\) 以下地面参数给出的上确界。[统一不可辨识元和相对后继的计算](https://arxiv.org/pdf/2212.13797#page=4)

**一个共尾族的所有有限合并可以同时保实数。** 固定 \(\xi<\delta\)，保护 \(\max(\xi,\omega)\) 的幂集。先在 \(V\) 为每个可测 \(\eta<\delta\) 选一个上述 \(Z_\eta\)。这份选择在取 \(G\) 前就可完成：较小坍塌的齐性将 \(H_\eta\) 中的每个序数集放回地面；对地面序数集 \(z\)，“\(z\in H_\eta\) 且 \(H_\eta=L[z]\)”由较小坍塌的顶条件决定。各 \(\eta\) 可从这些地面见证中用选择公理同时选取。

给定可测指标的有限集 \(F\)，若其递增排列的参数元组 \(p_F\) 已保持指定幂集，上面的小名字、闭包函数及测度多数值论证全部可以带 \(p_F\) 作参数。因此有地面 club \(E_F\subseteq\delta\)，使每个更大的可测 \(\eta\in E_F\) 都让 \((p_F,Z_\eta)\) 共同保持该幂集。空元组用无参数版本，其余不符合前提的 \(F\) 取 \(E_F=\delta\)。这些判定涉及的元组都在地面，齐性使其与 \(G\) 无关。按有限集取对角交：先对每个 \(\alpha<\delta\) 将 \(F\subseteq\alpha\) 的全部有限要求取交，再取这些 club 的正规对角交及极限点，得地面 club \(E\)，使有限 \(F\subset\eta\in E\) 时 \(\eta\in E_F\)。令 \(I\) 为 \(E\) 中可测的序数，它属于上面集中在可测点的地面正规测度。对 \(F\in[I]^{<\omega}\) 按递增排列作有限归纳，每个 \(p_F\) 都共同保持指定的幂集。

于是 \(\mathcal U=\bigcup_{F\in[I]^{<\omega}}K[p_F]\) 是按包含有向的传递类，有全部序数、准确的实数 \(Q\) 和 \(\mathcal P^{\mathcal U}(\xi)=\mathcal P^K(\xi)\)。给任意 \(\delta\le\rho<\lambda\)，由 (8) 先找有界参数使其相对后继超过 \(\rho\)，再取高于其支撑的 \(\eta\in I\)。后继的严格增长给 \(H_\eta\subseteq\mathcal U\) 中的双射 \(\delta\leftrightarrow\rho\)。而 \(\mathcal P^{\mathcal U}(\delta)\notin\mathcal U\)：每个有限阶段 \(M_F=K[p_F]\) 都是 \(D\) 的 ZFC 内模型。若 \((\delta^+)^{M_F}>\lambda\)，其中就有 \(\delta\) 到 \(\lambda\) 的满射；若等于 \(\lambda\)，其选择公理则会把 \(\lambda\) 注入 \(\mathcal P(\delta)\)，违反 \(D\) 中的 \(\lambda\)-完备测度。故 \(\rho_F=(\delta^+)^{M_F}<\lambda\)。\(\mathcal U\) 中一条 \(\delta\leftrightarrow\rho_F\) 的良序码是 \(\delta\) 的子集，却不可能属于 \(M_F\)。由传递性，整个 \(\mathcal P^{\mathcal U}(\delta)\) 也不可能属于这个阶段。这里得到的是所有有限合并的共同相容性，完整端点的双射仍须在一个含相应幂集的模型中构造。

这个幂集缺口还给出单一的正向目标。在 \(V\) 令 \(p=\mathcal P^{\mathcal U}(\delta)\)。它作为地面集合恰有势 \(\delta\)：它含有全部单点，且在 \(V[G]\) 是 \(\mathcal P^D(\delta)\) 的子集，后者是全部坍塌实数的满射像，势至多 \(\delta\)。坍塌保持地面的 \(\delta^+\)，所以地面计算亦然。若在某个含 \(K\)、保实数的地面 ZFC 内模型 \(W_0\subseteq V\) 中容纳了 \(\mathcal U\) 的全部元素，则 \(W_0\) 必有 \(\delta\leftrightarrow\lambda\) 的双射。因为各有界 \(Z_\eta\) 在 \(W_0\) 中，而 \((\delta^+)^{L[Z_\eta]}\) 在 \(\lambda\) 中共尾。\(W_0\) 中至多有 \(\delta\) 个有界于 \(\delta\) 的序数集，其相对后继各严格小于 \(\lambda\)。上确界到达 \(\lambda\)，故 \(\lambda<(\delta^+)^{W_0}\)。特别地，若能在 \(V\) 给这个确定的集合 \(p\) 取一份保持 \(K\) 实数的序数关系码（例如一张以 \(\delta\) 为定义域的枚举），则包含此码的相对构造模型已包含各个 \(Z_\eta\) 和整个 \(\mathcal U\)，即给出端点解。这是针对所选有限相容族的充分条件。[有界参数的后继谱判据](ULTIMATE_L_REALS.md)
