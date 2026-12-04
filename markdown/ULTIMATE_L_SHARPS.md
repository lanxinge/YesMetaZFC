# 从派生 HOD 生成每个见证都必须包含的内模型

固定可拓 \(\delta\) 和前文的 \(K=K_\delta=\mathrm{HOD}^{D^*}\)、\(Q=\mathbb R^K\)。以下给出一个实际定义于 \(V\)、严格包含 \(K\) 的 ZFC 内模型。任何 10.5 见证都必须包含它。由此可以在尚未构造见证时，考察一个确定的实数集是否比 \(Q\) 大。

## 起始代码能小到什么程度

令 \(\Theta=\Theta^{D^*}\)，即 \(D^*\) 内实数能满射到的序数的上确界。Woodin 的定理给 \(Z\in K\)、\(Z\subseteq\Theta\)，使 \(K=L[Z]\)。而且 \(D^*\) 可嵌入 \(K\) 的某个集合泛型扩张，具体地 \(K\subseteq D^*\subseteq K[H]\)。所以 \(D^*\) 中也没有 \(Z^\#\)，因为集合强迫不能为地模型的既定序数集创造 sharp。[Ikegami–Trang，定理 2.1 及定理 3.1 的证明](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=8)

\(\Theta\) 还能从 \(K\) 自身读出。弱封闭嵌入把 \(D^*\) 送入满足 \(\mathrm{AD}_{\mathbb R}\) 的封闭模型，故 \(D^*\) 也满足此公理。Solovay 序列的长度于是为极限，其后继项在 \(K\) 中是 Woodin 基数，在 \(\Theta\) 下共尾。另一方面若 \(K=L[Z]\) 在 \(\Theta\) 上方有可测基数，便会在内部产生 \(Z^\#\)，与相对可构造宇宙的 sharp 定理冲突。因此 \(\Theta\) 恰为 \(K\) 的全部 Woodin 基数的上确界，也是其全部可测基数的上确界。特别，\(K\) 的这些基数构成一个有界的集合。[Sargsyan，推论 2.4、Woodin 定理 2.5](https://arxiv.org/pdf/1206.2712#page=29) · [Woodin 2026，定理 6.19、10.8](https://doi.org/10.1007/s11537-026-2541-4)

## 对真实 sharp 的最小闭包

对序数集 \(a\)，使用经典的 \(a^\#\)。它编码 \(L[a]\) 带 Silver 不可辨识序数的 Ehrenfeucht–Mostowski 理论。对无界于某个不可数序数的 \(a\)，语言还须标记生成基所需的序数参数，整个码可以是不可数的序数集。真类多个可测基数保证每个序数集的 sharp 都在 \(V\) 中存在。若一个传递的全序数 ZFC 内模型含 \(a\) 且在 \(a\) 的秩以上有可测基数，则它构成的 \(a^\#\) 与背景相同。事实上两边的 \(L[a]\) 逐层相同。用高于基的正规测度迭代取得的各自类闭无界不可辨识序数有任意高的公共有限子列，参数化理论因此一致。等价地可用标准 sharp 码的良基序数长 Ehrenfeucht–Mostowski 模型判断。\(a^\#\notin L[a]\) 是相对 sharp 定理。[Kunen，测度迭代与不可辨识序数](https://doi.org/10.1016/0003-4843(70)90013-6) · [Ikegami–Trang，带序数集参数的 sharp 论证](https://math.unt.edu/~ntrang/AD_forcings.pdf#page=8)

从 \(a\) 作以下序数递归。用固定的绝对序数配对给所有表编码。

- \(a_0=a\)，记 \(C_\xi=L[a_\xi]\)。
- \(a_{\xi+1}\) 同时编码 \(a_\xi,a_\xi^\#\) 以及表 \(\langle (b,b^\#): b\in C_\xi\cap\mathcal P(\xi)\rangle\)。用 \(L[a_\xi]\) 相对于该谓词的典范良序排列此表的行。
- 在极限 \(\tau\)，\(a_\tau\) 编码完整的序列 \(\langle a_\xi:\xi<\tau\rangle\)。写 \(S(a)=\bigcup_{\xi\in\mathrm{Ord}}C_\xi\)。

例如表中每个 \(b,b^\#\) 自身都是序数集，行号、列号、成员序数及长度均能由带标记的序数配对读回。每一步是集合运算。\(C_\xi\subsetneq C_{\xi+1}\) 由 \(a_\xi^\#\notin C_\xi\) 得出。

**闭包定理。** \(S(a)\) 是包含 \(a\)、对真实 sharp 运算封闭的最小全序数传递 ZFC 内模型。给 \(b\in S(a)\) 的序数集，等到一层既含它又有 \(\xi>\sup b\)，下一层就加入 \(b^\#\)。反过来，在任何这样的内模型中，从同一 \(a\) 按同一递归构成的逐阶段集合完全一致。极限处用该内模型本身的替代收集整段历史。因此它包含 \(S(a)\) 的每一层。

还须保证类并自身有幂集及替代。给定背景秩 \(\beta\)，在集合 \(V_\beta\) 中，对最终进入该并的各元素取首次出现阶段，所有这些阶段有一个共同序数界。从该界起，\(C_\xi\cap V_\beta\) 就稳定为 \(S(a)\cap V_\beta\)，且这个秩段本身属于更高的一层。\(S(a)\) 以 \(a\) 在 \(V\) 一阶可定义。对分离、替代的给定公式，在 \(V\) 中把公式相对化到此类并作反射；替代时先以背景替代界定值域。在足够高的 \(C_\xi\) 中对已稳定的集合秩段算满足关系，便得到 \(S(a)\) 所需的结果。其余 ZFC 公理由各稳定秩段的闭包及良序得出。∎

## 两个起点给出的约束

**从整个 \(K\) 起步。** 对上节任一生成参数 \(Z\)，令 \(S_\delta=S(Z)\)。若 \(K=L[Z_0]=L[Z_1]\)，则每个 \(S(Z_i)\) 都含另一个生成参数，由最小性二者相同。因此 \(S_\delta\) 独立于该选择，而且

\[
 K_\delta\ \subsetneq\ S_\delta\ \subseteq\ N
 \qquad\text{对每个 10.5 见证 }N .
\]

第一层已加入可指明的 \(Z^\#\in V\setminus D^*\)。第二个包含来自 \(K_\delta\subseteq N\) 和 \(N\) 内真类多个 Woodin、从而真类多个可测基数。于是能另行检查
\[
                         \mathbb R^{S_\delta}\stackrel{?}=Q .
\]
若出现新实数，当前背景在 \(\delta\) 处无 10.5 见证；若等式成立，就取得一个保实数、严格超出派生 HOD 且对 sharp 封闭的统一下界。现有论证未决定这个等式。尤其不能把不可数 \(Z\) 的整个 \(Z^\#\) 认作一个新实数。

这个 sharp 缺口还可化成一条明确的地面可数序列。取 EM 码中恰使用 \(k\) 个不可辨识序数的整行 \(t_k\)，包括全部有限的 \(\Theta\) 以下序数参数。**每个单独的 \(t_k\) 已在 \(K\)。** 在背景中固定这 \(k\) 个不可辨识序数，再选位于它们和 \(\Theta\) 以上的可测基数 \(\upsilon\)。迭代其正规测度得到临界点同为 \(\upsilon\)、临界像无界的嵌入，均固定 \(Z\)。取最小见证秩的论证给 \(L_\upsilon[Z]\prec L[Z]\)。在 \(K=L[Z]\) 对集合结构 \(L_\upsilon[Z]\) 连同选定的序数取满足关系，便一次收得整行。这个证明对每个固定 \(k\) 只用有限个不可辨识序数。[秩段初等性的最小见证论证](ULTIMATE_L_LOCAL.md)

在 \(K\) 固定一个所有这类行代码的良序，长度可取为 \(\chi=(2^\Theta)^K\)。令 \(s(k)<\chi\) 编号 \(t_k\)。于是
\[
            s\in V,\qquad K[s]=K[Z^\#],\qquad s\notin D^* .
\]
对任一 \(\eta<\Theta\)，只保留参数小于 \(\eta\) 的行，则这部分行可在 \(K\) 中用同一个 \(\zeta<\Theta\) 编号，因为 \(\Theta\) 是 \(K\) 中的强极限。\(D^*\) 含一个从全部坍塌实数到 \(\zeta\) 的满射。在外层为可数多个编号取实数原像，将它们编码为一实数并在 \(D^*\) 解码。故 \(Z^\#\) 的每个这种有界参数截面都在 \(D^*\)，完整表才逸出。相同论证表明，\(\operatorname{ran}(s)\) 在原 \(V\) 中可数，却不包含在任何 \(K\) 内部势小于 \(\Theta\) 的 \(K\) 集合中：否则在 \(D^*\) 中该覆盖集已是实数的满射像，重新解码便会错误地得到 \(s\in D^*\)。每个 10.5 见证都包含这条指定的 \(s\)，因此这是各见证共同取得的高处覆盖资料。

还可确定 \(s\) 的上确界。因 \(Z\subseteq\Theta\)，相对 \(L[Z]\) 的凝聚给 \((2^\Theta)^K=(\Theta^+)^K=\chi\)。若 \(s\) 有界于某个 \(\tau<\chi\)，在 \(K\) 取 \(\Theta\) 到 \(\tau+1\) 的满射，将 \(s\) 各项取最小原像。所得 \(\Theta\) 上可数列因 \(\operatorname{cf}^V(\Theta)=\delta\) 而有界于 \(\Theta\)，故如上属于 \(D^*\)。用同一满射会解出 \(s\)，矛盾。因此在实际构出的 \(K[Z^\#]\) 中有
\[
                 \operatorname{cf}\big((\Theta^+)^K\big)=\omega,
                 \qquad |(\Theta^+)^K|=|\Theta|.
\]
后一等式用 \(s\) 的可数共尾值以及各值在 \(K\) 中至多有 \(\Theta\) 大小。另一方面每个 \(a\subseteq\eta<\Theta\)、\(a\in K\) 的真正 \(a^\#\) 已在 \(K\)：在 \(\eta\) 上方、\(\Theta\) 下方取 \(K\) 的一只可测基数即可。\(\Theta\) 于是也是首次必须越出 \(K\) 才能对所有支撑参数取 sharp 的高度。[派生 \(\Theta\) 的地面共尾性](ULTIMATE_L_REALS.md) · [Martin，3.4 节的相对构造与不可辨识序数](https://www.math.ucla.edu/~dam/220c.1.15s/thebook.pdf#page=175)

**从已能稳定读取的底段起步。** 可在 \(K\) 中取 \(x\subseteq\delta\) 对 \(V_\delta^K\) 作带根关系编码。因 \(\delta\) 在 \(K\) 可测，其初段的势为 \(\delta\)。封闭模型的秩段并 \(J\) 含有每个这样的 \(x\)，且 \(J\) 对真实 sharp 封闭。为证后一断言，给 \(b\in J\) 的序数集，作足够大的封闭坍塌 \(W\)，使在 \(H_W=\mathrm{HOD}^{D_W}\) 中 \(b\) 落在其可测基数 \(\rho=\omega_1^W\) 以下。\(H_W\) 中由此可测基数构成的 \(b^\#\) 正确；通常 EM 码的符号和参数只有有限序列，\(b^\#\) 的秩也小于强不可达的 \(\rho\)。故它留在稳定秩段中。由闭包定理有

\[
   V_\delta^K\in S(x)\subseteq J,\qquad
   \mathbb R^{S(x)}=Q,\qquad
   S(x)\subseteq N\quad\text{对每个见证 }N .
\]

中间等式无须 \(N\)。下包含由 \(V_\delta^K\) 的关系码给出，上包含由 \(S(x)\subseteq J\) 及 \(\mathbb R^J=Q\) 给出。这个结果区分了已经能保证不引入额外实数的底段闭包，与从整个生成码 \(Z\) 起步所需的额外论证。[稳定模型 \(J\) 及其端点幂集](ULTIMATE_L_SEALING.md) · [为什么完整见证和 \(K\) 必须有相同实数](ULTIMATE_L_REALS.md)

## 用可数子结构中原参数的迹检查第一步

对第一步 \(M=L[Z,Z^\#]\) 还有一个只检查原参数 \(Z\) 的准则。对可数 \(a\subseteq\Theta\) 定义
\[
        b_a=\{\operatorname{otp}(a\cap\xi):\xi\in a\cap Z\}.
\]
则 \(\mathbb R^M=Q\) 当且仅当 \(M\) 内每个可数 \(a\subseteq\Theta\) 都有 \(b_a\in K\)。还有一个完全在原 \(V\) 中表述的充分条件：使 \(b_a\in K\) 的 \(a\in[\Theta]^\omega\) 在 \([\Theta]^\omega\) 中平稳。正向必要性来自 \(M,K\) 有相同的遗传可数集合。以下说明逆向及平稳性判据。

用真正的 \(Z^\#\) 为 \(L[Z]\) 的各个 Skolem 项取如下闭包函数。对来自 \(\Theta\) 的有限个参数及 \(k\) 个不可辨识序数，若项的值小于 \(\Theta\)，就取该值，否则取零。这个值与具体使用哪 \(k\) 个递增不可辨识序数无关，因为所有 \(\Theta\) 以下的序数都可作底常量。全套函数在 \(M\)。若 \(a\subseteq\Theta\) 对它们封闭，在背景选足够高的可测 \(\upsilon\)，使 \(L_\upsilon[Z]\prec L[Z]\) 且真正 Silver 不可辨识序数在 \(\upsilon\) 的交 \(I\) 为 club。可取在 \(Z\) 之上的足够大背景基数，使用相对不可辨识序数定理。以 \(a,I\) 的各元素及 \(Z,\Theta\) 为参数在 \(L_\upsilon[Z]\) 取 Skolem 包。它与 \(\Theta\) 的交正是 \(a\)。其坍塌模型以 \(b_a\) 代替 \(Z\)，以 \(\bar\theta=\operatorname{otp}(a)\) 代替 \(\Theta\)，高度仍为 \(\upsilon\)，因为包中 \(I\) 已有 \(\upsilon\) 多个序数。由相对构造层的绝对性，坍塌模型是 \(L_\upsilon[b_a]\)。\(I\) 的坍塌像在那里仍是 \(\upsilon\) 上的 club，并对 \(b_a,\bar\theta\) 及所有 \(\bar\theta\) 以下的底常量不可辨识。与真正带标记 \((\bar\theta,b_a)\) 的 Silver 类在 \(\upsilon\) 以下的 club 取交，逐个有限元数比较满足关系，就知 \(Z^\#\) 在 \(a\) 上的拉回等于真正的带标记局部 sharp。[Martin，第 3.4 节定理 3.4.18、推论 3.4.20](https://www.math.ucla.edu/~dam/220c.1.15s/thebook.pdf#page=175)

给 \(x\in\mathbb R^M\)，在 \(M\) 内对足够高的 \(L_\chi[Z,Z^\#]\) 取含 \(x\)、上述函数及所用谓词的可数初等子结构 \(Y\)。令 \(a=Y\cap\Theta\)。坍塌固定 \(x\)，并把两个谓词送到 \(b_a\) 与刚识别的局部 sharp。故 \(x\in L[b_a,(\bar\theta,b_a)^\#]\)。若 \(b_a\in K\)，则 \(\bar\theta<\delta\)，在 \(K\) 中更高的可测基数已给出正确的这个 sharp，因而 \(x\in K\)。若改用背景平稳性条件，则在 \(V\) 取同样的 Skolem 包；可实现的可数交 \(Y\cap\Theta\) 包含一个地面 club，故可选其中满足 \(b_a\in K\) 者。这个充分条件尚未由可拓性证明。

## 全部闭包的共同实部

对背景中任一超紧 \(\kappa\)，取 \(K_\kappa=L[Z_\kappa]\)。用该派生模型中 HOD 的典范良序选择首个合适生成码，以便在不同表示中作同一选择。则 \(\mathbb R^{S(Z_\kappa)}\) 不随 \(\kappa\) 改变；单步扩张 \(\mathbb R^{L[Z_\kappa,Z_\kappa^\#]}\) 也各自不随 \(\kappa\) 改变。这没有断定其中任何一个等于 \(Q\)。

为证，对两个给定的 \(\kappa\) 作一个含所需两种封闭坍塌的共同乘积扩张 \(W\)，令 \(D_W=L(\Gamma^\infty_W,\mathbb R^W)\)。Müller–Sargsyan 的派生模型表示定理给出在进一步外层的初等嵌入 \(j:V\to P\)，临界点为相应的 \(\kappa\)，使 \(D_W\) 是 \(P\) 在 \(j(\kappa)\) 的派生模型。表示定理用旧派生模型；\(P\) 认为 \(j(\kappa)\) 超紧且有真类 Woodin，其完整派生模型由弱封闭满足 \(\mathrm{AD}_{\mathbb R}\)，故旧模型与完整模型相等。于是 \(j(Z_\kappa)\) 就是 \(D_W\) 对同一规则选出的 \(Z_W\)。\(P\) 有真类可测基数，故在 \(P\) 计算 \(Z_W^\#\) 和由 \(Z_W\) 起步的全部闭包递归，都给出外层真正的结果。任一原实数集秩远小于 \(\kappa\)，被 \(j\) 原样固定。把两个 \(\kappa\) 的实部送去同一个 \(W\) 等于比较同一个集合，即得结论。[Müller–Sargsyan，定理 1.10](https://arxiv.org/pdf/2304.07623#page=5) · [Levinson–Trang，注 2.2、2.4](https://arxiv.org/pdf/2501.05954#page=3)

还可把这项比较下移到混合两个有界参数的问题。对每个地面有界 \(a\subset\beta<\delta\)，有
\[
                  V_\delta\cap S(a)\subseteq K_\delta[a].
\]
首先，\(a\) 被背景的各个临界点为 \(\delta\) 的超紧嵌入固定，其传递目标对整个 \(S(a)\) 的递归正确。给 \(x\in V_\delta\cap S(a)\)，首次使 \(x\in L[a_i]\) 的阶段 \(i\) 因而被这些嵌入固定，选临界像超过它可知 \(i<\delta\)。此前各 \(a_j\) 的秩均小于 \(\delta\)，由 \(\delta\) 强不可达以及有限元数 sharp 码的大小界逐阶归纳。另一方面 \(K_\delta[a]\) 处于 \(K_\delta\) 及其一个由大小小于 \(\Theta\) 的 Vopěnka 代数产生的扩张之间。取 \(K_\delta\) 内高于代数大小与 \(\delta\)、低于 \(\Theta\) 的可测基数；原正规测度生成的滤子在中间模型中仍给真正规测度。因此 \(K_\delta[a]\) 对这些秩小于 \(\delta\) 的参数正确计算 sharp，同样递归到 \(i\) 就含 \(x\)。[小强迫及中间模型内测度的证明](ULTIMATE_L_COMPARISON.md)

取任意超紧 \(\kappa<\delta\)，其 \(Z_\kappa\) 是有界于 \(\delta\) 的地面参数。由以上两结论，若能对其中任一个 \(\kappa\) 证明 \(\mathbb R^{K_\delta[Z_\kappa]}=Q\)，就会得到整个 \(\mathbb R^{S_\delta}=Q\)。已有结果给各 \(K_\kappa\) 单独的实数。其与 \(K_\delta\) 共同生成的模型能否保持同一实部，仍是实质条件。
