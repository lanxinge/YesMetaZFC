# 终极 \(L\) 的超紧测度与低秩段

设 \(P\) 是环境 \(V\) 的传递 ZFC 内模，包含全部序数。Woodin 的弱扩张子模型条件要求在每个高度同时取得环境正规超紧测度、测度在 \(P\) 上的集中性以及属于 \(P\) 的迹。本文考察一个固定内部测度的外延，给出同一内部迹上正规性确实分叉的例子，再连接 Goldberg 的全高度构造与终极 \(L\) 的秩段判据。[Woodin 2026，定义 8.27、9.1、猜想 10.5](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf) · [秩段判据](ULTIMATE_L_LOCAL.md)

## 一个高度上需要哪些数据

固定不可数正则基数 \(\delta\) 和序数 \(\lambda\geq\delta\)。写 \(D=\mathcal P_\delta(\lambda)^V\)，\(I=\mathcal P_\delta(\lambda)^P=D\cap P\)。后一等式用到 \(\delta\) 是环境中的基数。若 \(x\in P\) 是 \(\lambda\) 的子集，在 \(V\) 有大小 \(<\delta\)，则其递增序型也 \(<\delta\)，该枚举属于 \(P\)。令 \(U\) 是 \(D\) 上的环境正规细 \(\delta\)-完备超滤子。

- **集中性**为 \(I\in U\)。由细性和 \(\delta\)-完备性，对每个 \(z\in D\)，锥 \(\{x:z\subseteq x\}\) 属于 \(U\)，与 \(I\) 相交。这给出 \(P\) 在 \(\lambda\) 上的覆盖性。
- **迹**为 \(W=U\cap P\)。在 \(I\in U\) 时，\(W\) 在 \(P\) 的内部幂集 \(\mathcal P^P(I)\) 上逐项决定，成为 \(P\) 自己的测度还需要 \(W\in P\)。
- **种子**由 \(j=j_U\) 读出。细性给 \(j[\lambda]\subseteq[\mathrm{id}]_U\)。若 \([f]_U\in[\mathrm{id}]_U\)，在测度一集合上有 \(f(x)\in x\)，正规性给出某个 \(\alpha<\lambda\) 满足 \([f]_U=j(\alpha)\)。故 \([\mathrm{id}]_U=j[\lambda]\)。反向用同一计算恢复正规性。集中性等价于这个种子属于 \(j(I)\)。

这里 \(U\cap P\) 按载体 \(D\) 的子集理解，任何 \(a\in P\) 若 \(a\subseteq D\)，则传递性给 \(a\subseteq I\)。在 \(I\) 上选出的环境测度可以沿包含映射送回 \(D\)。

**由小测试取得整个迹。** 设 \(P\) 具有 \(\delta\)-逼近性质，\(U\) 集中在 \(I\)。给定 \(b\in P\) 且 \(|b|^V<\delta\)，先限制到 \(b'=b\cap\mathcal P^P(I)\)。对每个 \(a\in b'\)，在 \(a,I\setminus a\) 中取 \(U\) 选中的一侧。所有这些集合有公共点 \(x\in I\)，故

\[
     W\cap b=\{a\in b':x\in a\}\in P.
\]

由逼近性 \(W\in P\)。这个论证只使用外部超滤子和 \(\delta\)-完备性，正规性用于取得精确种子。Goldberg 引 Woodin 与 Usuba 的刻画说明，在全高度上，\(\delta\)-逼近加每个 \(I\) 对某个环境正规超紧测度为正，正好刻画弱扩张子模型。[Goldberg，定义 4.8–4.9、引理 4.10](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf#page=16) · [Hamkins，测度迹定理](https://arxiv.org/pdf/math/0307229#page=9)

**同一超幂嵌入上的两个种子。** 令 \(h(x)=x\cup\{\sup(x\cap\delta)+1\}\)。\(\delta\) 的正则性保证新点仍小于 \(\delta\)。在像上删去 \(\delta\) 以下的最大元便恢复 \(x\)，所以 \(h_*U\) 与 \(U\) 的超幂具有交换典范嵌入的同构。在以 \(U\) 的超幂作共同表示时，两个种子分别为

\[
           j[\lambda],\qquad j[\lambda]\cup\{\delta+1\}.
\]

的确 \(j[\lambda]\cap j(\delta)=\delta\)，且 \(\delta+1\) 落在 \(j[\lambda]\) 之外。函数 \(y\mapsto\max(y\cap\delta)\) 在 \(h\) 的像上退缩，给定任意 \(\alpha<\delta\)，在原测度一的锥 \(\{x:\alpha\in x\}\) 上它的值都大于 \(\alpha\)。故 \(h_*U\) 虽仍细且 \(\delta\)-完备，却失去了正规性。若原测度集中在 \(I\) 且 \(W\in P\)，则 \(h[I]\subseteq I\)，新迹在 \(P\) 内恰为 \((h\!\upharpoonright I)_*^P W\)。这个例子把发生变化的位置精确到种子多出的一个序数。

## 固定内部正规测度，选择环境外延

删去零测的空点，以下以 \(I\) 表示非空点的载体。固定 \(W\in P\)，\(P\) 认为它是 \(I\) 上正规细 \(\delta\)-完备的超滤子。假设每个 \(V\) 中的 \(<\delta\) 个 \(W\)-成员在 \(W\) 内有共同下界。该条件在 \(P\) 具有 \(\delta\)-覆盖时成立。给定 \(\mathcal A\subseteq W\) 大小 \(<\delta\)，用一个 \(b\in P\) 覆盖它，\(|b|^P<\delta\)，在 \(P\) 中取 \(\bigcap (b\cap W)\)（空交取 \(I\)）。于是 \(W\) 在 \(V\) 中生成真正的 \(\delta\)-完备滤子。\(\mathcal R\) 表示 \(V\) 中所有满足 \(f(x)\in x\) 的全函数 \(f:I\to\lambda\)。完整正规性可由这些全函数检验，局部函数在例外集上用 \(\min(x)\) 补齐。

以下仅用到 \(I\) 上每个真正的 \(\delta\)-完备滤子可扩张为 \(\delta\)-完备超滤子。环境 \(\delta\) 强紧时满足这一条件。所得外延沿 \(I\hookrightarrow D\) 推前，就有集中性。任一外延在 \(\mathcal P^P(I)\) 上的迹恰为 \(W\)，因为 \(W\) 在这个代数上已经是超滤子。若恢复先前删去的空点，完整内部迹由 \(\{a\in\mathcal P^P(I\cup\{\varnothing\}):a\cap I\in W\}\) 给出。

**存在一个正规外延的判据。** 存在这样的外延当且仅当可以给每个 \(f\in\mathcal R\) 同时选定 \(B_f\subseteq\lambda\)，\(|B_f|<\delta\)，使得

\[
 \forall a\in W\ \ \forall u\in \mathcal P_\delta(\mathcal R)
 \quad a\cap\bigcap_{f\in u} f^{-1}[B_f]\ne\varnothing .
 \tag{1}
\]

已有正规外延时，令 \(B_f\) 只含该外延给 \(f\) 选中的常值。反过来，取式 (1) 中全部交集为基。任意 \(<\delta\) 个基集的指标可取并，\(W\) 中的条件可取共同下界，故所得滤子 \(\delta\)-完备且为真。把它扩成 \(U\)。每个 \(f\) 在 \(U\) 上落入 \(<\delta\) 个可能值，其中一个纤维必属于 \(U\)。这里选择 \(B_f\) 先于对 \(u,a\) 的测试。若允许见到 \(u,a\) 后选各 \(B_f\)，随取 \(x\in a\) 就能通过该次测试。

**每个 \(\delta\)-完备外延都正规的判据。** 这等价于

\[
 \forall f\in\mathcal R\quad\exists a\in W\quad |f[a]|^V<\delta .
 \tag{2}
\]

若 (2) 成立，任取外延再用 \(\delta\)-完备性即可。若有 \(f\) 在每个 \(a\in W\) 上取至少 \(\delta\) 个值，把 \(a\setminus f^{-1}[b]\) 作为基，其中 \(a\in W\)、\(b\in\mathcal P_\delta(\lambda)\)。每个基集非空，且该族仍对 \(<\delta\) 个约束给出共同下界。扩张出的 \(\delta\)-完备超滤子排除 \(f\) 的每个常值纤维。

**小强迫的实例。** 在 \(V=P[g]\) 中假设 \(\mathbb Q\in P\) 且 \(|\mathbb Q|^P=\rho<\delta\)，\(\delta\) 在 \(P\) 中超紧。小强迫保持超紧性，也给 \(P\) 在 \(V\) 中的 \(\delta\)-覆盖。给定 \(\mathcal R\) 中的 \(f\)，取地模型名字和 \(p\in g\) 强迫其退缩。对每个 \(x\in I\) 在 \(P\) 中取 \(p\) 以下决定 \(f(x)\) 的极大反链。可能值集合 \(F(x)\subseteq x\) 有大小至多 \(\rho\)。在 \(P\) 内用 \(\rho\) 个退缩函数重复枚举各非空 \(F(x)\)。\(W\) 在测度一集合上使这些函数分别常值，再取 \(\rho\) 个测度一集合的交，便有 \(a\in W\) 使 \(|f[a]|\leq\rho\)。由此得到 (2)。对单个 \(f\)，证明只需要有这样一个地模型小宽度枚举。[Goldberg，命题 3.8、3.15](https://math.berkeley.edu/~goldberg/Papers/SomeCombinatorialProperties.pdf#page=14)

## 一个内部迹同时允许两种外延

从一个含超紧 \(\delta\) 的地模型 \(P\) 出发。先加一个 Cohen 实，再从 \(\omega_1\) 以上开始对 \(\delta\) 作 Laver 准备，使其超紧性对 \(<\delta\)-有向闭强迫不可破坏。准备强迫可延迟到任意指定的较低高度之后，取其在 Cohen 扩张中可数闭的版本。固定一个地模型序数 \(\lambda>\delta\)，在准备完毕的模型中仍用地模型集合 \(I=(\mathcal P_\delta(\lambda))^P\setminus\{\varnothing\}\)。[Apter、Gitman、Hamkins，延迟的 Laver 准备](https://victoriagitman.github.io/files/innermodels.pdf#page=6)

最后用从 \(I\) 到 \(\lambda\) 的部分退缩函数强迫，条件图大小 \(<\delta\)，按延拓排序。大小 \(<\delta\) 的有向族之并是条件，故最终环境 \(V\) 仍有超紧 \(\delta\)。后两步的复合在第一步之后可数闭，整个强迫在 \(\omega\) 有闭点。Hamkins 引理 13 给 \(P\subseteq V\) 的 \(\omega_1\)-逼近和覆盖。由于 \(\omega_1<\delta\)，Woodin 定理 8.42 给 \(P\) 在 \(V\) 中的弱扩张子模型性质。[Hamkins，引理 13](https://arxiv.org/pdf/math/0307229#page=11) · [Woodin，定理 8.42](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=57)

最后一步的泛型并 \(f\) 在每个点上有定义。若 \(W\in P\) 是内部正规细 \(\delta\)-完备超滤子，\(a\in W\)，\(\alpha<\lambda\)，则 \(a\cap\{x:\alpha\in x\}\in W\)，其中有至少 \(\delta\) 个点。否则这族小点的并大小 \(<\delta\)，遗漏的一个序数与细性矛盾。准备模型中 \(\delta\) 仍是基数，故任意条件的定义域都不能用尽这些点。在新点赋值 \(\alpha\) 给出一个稠密要求。结果是

\[
                     f[a]=\lambda\quad (a\in W)
\]

对每个这样的地模型 \(W\) 都成立。取弱扩张子模型性质实际提供的一个环境正规超滤子 \(U_0\)，将其限制到 \(I\)，取其地模型迹 \(W\in P\)。此时 (1) 对 \(W\) 成立。弱扩张子模型的 \(\delta\)-覆盖保证了共同下界条件，上述 \(f\) 使 (2) 失败，因而判据的逆向构造产生第二个环境细 \(\delta\)-完备超滤子 \(U_1\)。两者集中于同一个 \(I\)，在 \(P\) 中留下同一个正规迹 \(W\)，其中 \(U_1\) 的退缩函数 \(f\) 没有测度一常值纤维。这个相对一致性例子只以超紧基数为起点。

事实上，每个 \(V\) 中 \(\lambda\) 上的 \(\delta\)-完备超滤子 \(d\) 都能实现为 \(f_*U\)。以 \(a\cap f^{-1}[t]\)（\(a\in W,\ t\in d\)）为基。满射性保证每个基集非空，再按 (1) 的方法扩张即可。把 \(\lambda\) 分成 \(|\lambda|\) 个大小至少为 \(\delta\) 的互不相交块，将 \(\delta\) 上一个非主测度分别沿单射送入各块，便得到至少 \(|\lambda|\) 个不同的不正规外延。

**正规滤子与环境的大基数强度（Gemini 4 Neon 提出，本记录复核）。** 在 \(P\) 中给定一个实际的 \(\lambda\)-超紧测度 \(W\)，用 \(\mathrm{Add}(\omega,\delta)\) 加入 \(\delta\) 条 Cohen 实。令 \(F\) 是 \(W\) 在扩张里生成的向上闭包。给定一列来自 \(W\) 的 \(a_\alpha\)（\(\alpha<\lambda\)），在迫使各项属于 \(W\) 的一个条件以下，每项可能值由地模型的一条可数反链决定。在 \(P\) 内取每条反链对应可能值的交 \(c_\alpha\in W\)。地模型中整列 \(c_\alpha\) 的对角交属于 \(W\)，且包含于对应 \(a_\alpha\) 的对角交。对任意 \(F\) 中的列先选一列这样的 \(a_\alpha\) 作下界，故 \(F\) 在环境中正规。长度 \(<\delta\) 的普通交同理，细性与真性直接由 \(W\) 继承。另一方面，Cohen 强迫保存基数，且 \(2^\omega\geq\delta\)，这排除了环境中 \(\delta\) 的可测性。若存在 \(\mathcal P_\delta(\lambda)\) 上的细 \(\delta\)-完备超滤子，映射 \(x\mapsto\sup(x\cap\delta)\) 会将它推为 \(\delta\) 上的均匀 \(\delta\)-完备超滤子，从而使 \(\delta\) 可测。因此此例中没有这样的超滤子外延。上一例保留了环境超紧性，这里检验的是去掉环境大基数前提后的断点。

## 在一个固定超幂里检查正性

以下给出 (1) 的另一种读法。假设环境 \(\delta\) 超紧，仍去掉空点，令 \(D=\mathcal P_\delta(\lambda)^V\setminus\{\varnothing\}\)。固定 \(\theta\geq 2^{|D|}\) 的超紧嵌入 \(e:V\to Q\)，其中 \(e(\delta)>\theta\)、\(Q^\theta\subseteq Q\)。可具体取一个 \(\mathcal P_\delta(\theta)\) 上正规细测度的超幂。写 \(\mathcal R_D\) 为 \(D\) 上的全部退缩函数。在检验任何给定 \(X\subseteq D\) 之前，先在目标里形成一个集合

\[
 K=\bigl\{s\in e(D):\ e[\lambda]\subseteq s
      \ \land\ \forall g\in e[\mathcal R_D]\ \ g(s)\in e[\lambda]\bigr\}.
\]

这里逐一检查的是 \(e[\mathcal R_D]=\{e(f):f\in\mathcal R_D\}\) 中的原域函数像。由于 \(\lambda\) 可注入 \(D\)，\(|\mathcal R_D|\leq 2^{|D|}\)，故这两个像集都在 \(Q\) 内。此时

\[
 \text{存在环境正规细 \(\delta\)-完备 \(U\) 使 \(X\in U\)}
       \quad\Longleftrightarrow\quad e(X)\cap K\ne\varnothing .
 \tag{3}
\]

左向右，\(e[U]\in Q\) 且其大小在 \(Q\) 中至多 \(\theta<e(\delta)\)。\(e(U)\) 在 \(Q\) 中的完备性给出 \(s\in\bigcap e[U]\)。细性的各个锥保证 \(e[\lambda]\subseteq s\)。每个退缩 \(f\) 在某个 \(U\)-大集合上取常值 \(\alpha\)，所以 \(e(f)(s)=e(\alpha)\)。右向左，用 \(U_s=\{a\subseteq D:s\in e(a)\}\) 取派生测度。临界点给完备性，\(K\) 的两个条件给细性和正规性。取 \(X=I\) 即是 Goldberg 每高度的集中性问题。若指定内部测度 \(W\)，将 \(e(I)\cap K\) 再交 \(\bigcap_{a\in W}e(a)\)，便要求取回同一迹。式 (3) 中的 \(e\) 在这个高度对所有 \(X,W\) 通用。

**哪一些种子成员可以被读出。** 在任意给定的目标 \(Q\) 内，\(s\) 可以含有那些形如 \(e(f)(s)\) 的原域函数值以外的成员。比如先用正规细测度取 \(j:V\to Q_0\)，令 \(a=j[\lambda]\)。取 \(\lambda\geq 2^\delta\)，则 \(Q_0^\lambda\subseteq Q_0\) 保证一个 \(\delta\) 上的正规非主测度也在 \(Q_0\) 内。令 \(k:Q_0\to Q_1\) 为 \(Q_0\) 中该测度的超幂。对 \(e=k\circ j,\ s=k(a)\)，原域的每一项测试 \(s\in e(t)\) 都等价于 \(a\in j(t)\)，所以 \(s\) 派生的正是原正规测度。但是 \(s\cap e(\delta)=k(\delta)\) 而 \(e[\lambda]\cap e(\delta)=\delta\)。因此对预先给定的嵌入，正规性应由式 (3) 的函数测试读取。只有回到派生测度自己的典范超幂中，正规性才给出第一节的种子等式。

## 从各高度浓集得到全模型

对所有 \(\lambda\) 取得 \(P\cap\mathcal P_\delta(\lambda)\) 在某个超紧测度中为正，正是 Goldberg 的 \((\delta,\infty)\)-supercompact 内模。只检验无界多个高度即可。若 \(U\) 在 \(\lambda'\ge\lambda\) 处合适，沿 \(x\mapsto x\cap\lambda\) 推前保留正规性、细性及完备性。该映射把 \(P\) 中的点送到 \(P\)，故保留集中性。如果在上级还给了内部迹，投影亦能在 \(P\) 内从该迹计算。逐高度的存在量词无需先给相容的真类测度列。[Goldberg，定义 4.8](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf#page=16)

Goldberg 的定理 4.11 给出一个弱扩张子模型 \(M\supseteq P\)，且 \(P\) 在 \(M\) 中对 \(<\delta\) 长列封闭。其证明在每个 \(\lambda\) 比较所有集中于 \(P\) 的环境正规测度 \(U\)，证明 \(j_U(P)\cap\mathcal P(\lambda)\) 相同，再由这些截面构造 \(M\)。任意两个符合结论的 \(M_0,M_1\) 在 \(\mathcal P_\delta(\delta^+)\) 上都和 \(P\) 相同，Hamkins 唯一性给 \(M_0=M_1\)。这里 \(\delta^+\) 由环境计算。仅有两模型 \(V_\delta\) 相等时，需要另证更高处数据或后继基数的正确性。[Goldberg，定理 4.11](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf#page=17) · [Woodin，定理 8.15、注 8.16](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=47)

**小泛型扩张在完成中如何传递。** 两个包含全部序数的内模 \(P,M\) 若对 \(\delta\) 的所有有界子集取值相同，则在同一个环境里具有相同的 \(\delta\)-泛型性。这里 \(\delta\) 在环境中不可数正则。证明只需考察 \(\sigma\subseteq\alpha<\delta\)。把一个见证小偏序在提供见证的模型里重编码到某个 \(\mu<\delta\) 上。两模型共享 \(\mu\times\mu\) 的子集，因而共享该序和它的全部内部稠密集，同一个泛型滤子对两模型都泛型。把 \(\sigma\) 的名字改写成由每个 \(\xi<\alpha\) 的反链给出的名字。其码属于 \(\mathcal P(\alpha\times\mu)\)，在两模型中相同。交换 \(P,M\) 完成反向证明。小乘积可用两边一致的序数配对编码到某个 \(\nu<\delta\)。[Woodin，定义 8.50](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=60)

**应用到猜想 10.5。** 设环境有可拓基数 \(\delta\)。取上述 \((\delta,\infty)\)-supercompact 的 \(P\) 及其完成 \(M\)。闭包给两者相同的秩段 \(B=V_\delta^P=V_\delta^M\)。具体地，\(\delta\) 在环境和两内模中都是不可达基数，故 \(B\) 的每个元素均由大小 \(<\delta\) 的带根良基外延关系编码，闭包保证两边对这些码取值相同。由弱扩张子模型性质，\(M\) 有 \(\delta\)-逼近和覆盖且认为 \(\delta\) 超紧。可拓性在环境中给真类 Woodin 基数，其中高于 \(\delta\) 的每一个都由 Hamkins 的定理下传到 \(M\)。于是对这个确定的完成，猜想 10.5 所列要求恰剩两项低秩测试。

1. 在环境里，对每个有界 \(\sigma\subseteq\delta\)，有 \(B\) 中的小偏序及有界名字，经一个与 \(B\) 的全部内部稠密集相遇的滤子解释为 \(\sigma\)。
2. \(B\) 中逐个秩句的真实例在某个 \(A\subseteq\mathbb R^B\) 的 \(L(A,\mathbb R^B)\) 的 HOD 中有对应秩段。\(A\) 的普遍 Baire 性在 \(B\) 检验，具体的双向等价、HOD 的局部计算和内外序数范围见秩段专页。[秩段判据](ULTIMATE_L_LOCAL.md)

这个推论给已取得全高度集中性的 \(P\) 一个可用的完成操作。要由可拓性构造所需 \(P\)，仍须同时生产各高度的集中集合及满足以上条件的同一低秩段。[Woodin，引理 7.13–7.14、定理 8.30](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=36) · [Hamkins，推论 25](https://arxiv.org/pdf/math/0307229#page=18)

**一个待推进的问题。** \(\delta\) 不可达时，全部环境实数的一次枚举可编码为 \(\delta\) 的一个有界子集。因此具 \(\delta\)-泛型性的 \(P\) 在同一 \(V\) 中有一个小泛型扩张 \(P[g]\)，其全部实数恰为 \(\mathbb R^V\)。Goldberg 与 Hathaway 在 HOD 和弱地模型中用这一类捕获比较 universally Baire 集的重新解释。对这里的候选 \(B\)，能否从其中可给出的互补树实际选出秩句所需的环境见证，同时保有 Goldberg 完成所需的各高度集中性？[Goldberg 与 Hathaway，注 1.8、引理 2.13、命题 3.1](https://arxiv.org/pdf/2505.01393)

## 真实边界实例

| 已给条件 | 实例与结果 |
| --- | --- |
| 同一 \(\delta\) 上的逼近、覆盖 | Goldberg 在环境 \(\delta\) 超紧时构造两性质均成立的内模，其中 \(\delta\) 为首个可测基数。内部超紧会给 \(\delta\) 以下的可测基数，故此内模不具该 \(\delta\) 的弱扩张子模型性质。[Goldberg，定理 3.13](https://math.berkeley.edu/~goldberg/Papers/SomeCombinatorialProperties.pdf#page=16) |
| 弱扩张子模型性质 | Woodin 引理 8.60 的非平凡小扩张子超幂 \(\mathrm{Ult}_0(V,E)\)，\(E\in V_\delta\)，拥有该性质，但 \(\delta\)-泛型性在其中失败。[Woodin，引理 8.60](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=62) |
| 全部测度条件、三个接近性条件及真类 Woodin 基数 | 在含可拓基数 \(\delta\) 的模型中先加 \(\omega_2\) 条 Cohen 实得到 \(P\)，再加一条得到 \(V=P[c]\)。小强迫保可拓性。\(P\) 是 \(V\) 的真内模，小强迫定理给弱扩张子模型性质。每个环境小集合本就属于 \(P[c]\)，同一可数强迫给 \(\delta\)-泛型性。\(P\) 内 \(\neg\mathrm{CH}\)，故由 Woodin 定理 9.3，\(P\) 不能满足 \(V=\mathrm{Ultimate}\text{-}L\)。这里 \(P\) 已是它自己的 Goldberg 完成。[Woodin，定理 9.3](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=79) |
