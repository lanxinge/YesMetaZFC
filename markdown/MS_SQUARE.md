# 奇异基数上的方阵　弱覆盖、传输与列表

本文对应 MAD 稿件第 19 页引理 9.3 和第 18 页命题 9.1(ii)。前者要宽度一的 $\square_\lambda$，后者只要[排程列表](MAD_INNER_MODELS.md)。以下记 $K_*=K_{\rm JS}$，索引约定为 Mitchell–Steel。$K_*$ 与[覆盖主文](DJ_COVERING.md)中的 $K_{\rm DJ}$ 未被认同。

若假设已经加强到没有可测基数内模型，另有[直接构造弱方阵](DJ_SINGULAR_LISTS.md)的候选证明。两条路线在宽度和假设上均有区别。

**边界。** §§1–2 给出依赖两条文献定理的完整引理 9.3 推导。§3 给出只做列表时可提前结束的证明。§4 拆开弱覆盖证明中要新建的数学对象和归纳顺序，保留文献依赖。仓库现成的单测度迭代不能用来宣称已经证明了重叠扩张子的比较定理。

**与 Zeman 一书的关系。** [向上延拓篇 §5](DJ_UPWARD_MAPPING.md) 列出了 Zeman 第 235–249 页的适用范围及其弱覆盖结论。它的强度假设和核心模型构造均须分清，尤其不能把第 7 章的 7.5.1 直接当作此处的 Jensen–Steel 1.1。

## 1　只在所需的一个后继处用弱覆盖

设 $V$ 没有带 Woodin 基数的传递真类 ZFC 内模型。用 [Jensen–Steel，Theorem 1.1(1)、(2)、(5) 及紧接其后的讨论](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=1)。所给 $K_*$ 是传递的可迭代真类前鼠，满足 ZFC。若 $\gamma\ge\omega_2^V$ 是 $K_*$ 的后继基数，则 $\operatorname{cf}^V\gamma\ge|\gamma|^V$。

**引理 1.1。** 若 $\lambda$ 是 $V$ 的奇异基数，则 $\nu=(\lambda^+)^{K_*}=(\lambda^+)^V$。

**证明。** 背景中的基数在内模型里仍是基数。在 $K_*$ 内取 $\gamma=(\lambda^+)^{K_*}$，有 $\lambda<\gamma\le(\lambda^+)^V$。若严格小于右端，则 $|\gamma|^V=\lambda$。因为 $\lambda$ 是奇异基数，足够大，可以在 $\gamma$ 应用上述弱覆盖，得
$$
 \lambda\le\operatorname{cf}^V\gamma\le|\gamma|^V=\lambda .
$$
但无穷极限序数的共尾度是正则基数，与 $\lambda$ 奇异矛盾。$\square$

这一步不需要 $\lambda$ 在 $K_*$ 里也奇异。它在 $K_*$ 里至少是极限基数，因为在 $V$ 中低于它的基数共尾地多，而这些序数在 $K_*$ 里仍是基数。

## 2　宽度一的序列与无贯穿性

由 [Schimmerling–Zeman，Square in Core Models，Theorem 2](https://doi.org/10.2307/2687750)，在 Mitchell–Steel 核心模型的每个无限基数处有宽度一的方阵。仅取 $\lambda$ 的那一列。此处不能把针对 Jensen 索引、以非 subcompact 为条件的另一个结论直接套用到 $K_*$。

若要拆开内部构造，[索引转换篇](MS_INDEX_TRANSLATION.md)在相同纯集合上取得一个避开活动行的 club。[普通迭代篇](MS_ORDINARY_ITERATION.md)给出从一个正规 $s$ 策略到所有普通真段弱可迭代性的新推导。再用[两个凝聚例外](MS_LOCAL_SQUARE.md)及 SZ 2004 的原鼠理论，在 $W$ 内作[宽度一构造](MS_WIDTH_ONE.md)。这条路线只需第二次弱覆盖取得的 $W$。以下关于向上转移的推理对它同样适用。

若文献序列只在 $(\lambda,\nu)$ 上给出，先把这些行都截到严格高于 $\lambda$ 的尾段。仍是 club，新的积点仍严格大于 $\lambda$，相容性由取交交换。再对每个非零极限 $\beta\le\lambda$ 放入 $C_\beta=\beta$。这些短行彼此相容，与尾段行没有交叉的积点条件。这样才与仓库 [`Oc_card_square_d`](../YesMetaZFC/SetTheory/Ideal/CardinalSquare.lean) 的全定义域要求相同。

沿 $K_*\subseteq V$ 上推整张图。给定 $\beta<\nu$，由于传递性，$\beta$ 以下所有序数都在源中，非零极限性、无界性、闭性和积点条件由同一批有界量词检验。若 $r_\beta:C_\beta\cong\theta_\beta$ 见证 $\theta_\beta\le\lambda$，则同一张图仍是序同构。相容等式 $C_\xi=C_\beta\cap\xi$ 只比较已有集合的成员。对应 [`oc_card_square_transfer_l`](../YesMetaZFC/SetTheory/Ideal/CardinalSquareTransfer.lean)，它需要成员满的单射和两端 KP。这里不使用“所有新 club 都已在源中”。

最后单独排除 $V$ 里的新贯穿。若 $D\subseteq\nu$ 是贯穿 club，则 $\nu$ 是真后继且在 $V$ 中正则，故 $D$ 的递增枚举 $d$ 的定义域为 $\nu$。取 $\xi=\lambda+\omega$，有 $\lambda<\xi<\nu$，且 $\xi$ 是非零极限。$d(\xi)$ 为 $D$ 的积点，$D\cap d(\xi)$ 的序型是 $\xi$。这与贯穿要求它等于序型至多 $\lambda$ 的 $C_{d(\xi)}$ 冲突。对应 [`oc_card_square_no_thread_l`](../YesMetaZFC/SetTheory/Ideal/CardinalSquare.lean)。该定理只调用短序型证据和背景的真实后继，未要求再证明一遍相容性。

由此得到引理 9.3。若只供引理 7.2 使用，取每行的单元素列表即可。无贯穿性在这个应用中完全没有被消费。

## 3　只为 MAD 排程而做的较短目标

### 3.1　只在 club 上制表

设在一个含全部序数的传递内模型 $W$ 中，$\nu=\lambda^+$，该后继在背景中正确。取 $\Gamma\subseteq\nu$ 为 club。对 $\zeta\in\operatorname{acc}(\Gamma)$ 假设有非空的 $\mathcal D_\zeta$，其元素都是包含于 $\Gamma\cap\zeta$ 的 club，序型至多 $\lambda$，每行至多 $\lambda$ 项。对任一被使用的 $D$ 及 $\xi\in\operatorname{acc}(D)$，要求 $D\cap\xi\in\mathcal D_\xi$。

取 $\Gamma$ 的递增连续枚举 $e:\nu\to\Gamma$。对每个非零极限 $\gamma<\nu$ 令
$$
 \mathcal C_\gamma=\{e^{-1}[D]:D\in\mathcal D_{e(\gamma)}\}.
$$
$e(\gamma)$ 是 $\Gamma$ 的积点。连续严格递增性使逆像仍闭无界且保留序型。若 $\beta$ 是逆像的积点，则 $e(\beta)$ 是 $D$ 的积点，且
$$
 e^{-1}[D]\cap\beta=e^{-1}[D\cap e(\beta)] .
$$
这给出相容性。把所有行和各行到 $\lambda$ 的单射传到 $V$，上界只会保留。于是每个 $\operatorname{cf}^V\gamma=\omega_1$ 的点都满足 MAD 稿件引理 7.2。不能只在 $W$ 的共尾度为 $\omega_1$ 的点作原始列表，因为两端的共尾度可能不同。

### 3.2　为什么可以停在宽度 $\lambda$

若只为论文应用，优先考虑[用见证顺序直接给出可逼近性](MS_APPROACHABILITY.md)。若沿用扩张子分类，仅在孤立点读取的版本见[截止期篇](MS_DEADLINE.md)。若需要完整弱方阵，先看[一次因子分解的截面计数](MS_TRACE_LISTS.md)。该篇在 $\lambda$ 为模型内正则时直接计数小集合。在模型内奇异时，用较高因子图的临界点把所有早期实际超幂的像在低段重算出来。这样只须保留每行最初的 club。以下仍列出原预印本通过一般参数对的构造，便于比较其额外要求。

[Schimmerling 的预印本，Theorem 1 与 Lemma 1.16 前的说明](https://arxiv.org/pdf/math/9702205#page=24) 给出另一条证明分解。它的 Theorem 1 对各层可迭代的 1-small weasel 证明有限宽度。这里只需其证明中较早的宽度 $\lambda$ 结论。下面逐项说明哪些是引用的精细结构事实，哪些是实际的组合推导。此路线适用于满足该文模型条件的 MS 结构，移植时还须从具体构造验证这些模型条件。

在该结构中工作，沿用文献局部层号。取 $\Gamma$ 为足够靠后的局部 $\lambda^+$，即相应初层认为 $\lambda$ 为最大基数的极限点。这是 $\lambda^+$ 上的 club。对 $\zeta\in\Gamma$，取首次出现 $\zeta$ 被压至 $\lambda$ 的后继层，其前驱号记为 $\beta(\zeta)$。用首次投射到 $\lambda$ 的次数选择编码结构 $N(\zeta)$。第三型活动层的压扁结构可能没有高度 $\zeta$，按原文另取未压扁的 $J_\zeta$。以下分类和初始 club 构造见[该文第 4–8 页](https://arxiv.org/pdf/math/9702205#page=4)。

* **壳情形**使用文献的 $B_{\rm hull}(\zeta)$。需要的事实是它短、闭无界、包含于 $\Gamma$，其所有积点仍属这类并重现相同初段。
* **可数共尾情形**由文献的分类引理得到一条序型 $\omega$ 的共尾列。只在 $\zeta\in\operatorname{acc}\Gamma$ 时需要它，故可逐项改取 $\Gamma\cap\zeta$ 内的更大点并保持严格递增。它在 $\zeta$ 以下没有积点。
* **提升情形**使用顶扩张子的 Dodd 参数。对可用结构 $M\in\mathcal M(\zeta)$、$\alpha<\lambda$ 和第一标准参数的初段 $q$，把余下参数记为 $s$。取由 $\alpha\cup q$ 生成的壳，逆坍塌为 $j_{\alpha,q}$。用其导出的片段在 $\lambda\cup s$ 上对较低编码结构作超幂，记作 $Q_\epsilon$，令 $\lambda_\epsilon=(\lambda^+)^{Q_\epsilon}$。基本活动情形包含以顶扩张子临界点和空参数起步的选择。

需要的深层事实精确到 [Definitions 1.10–1.15 与 Lemma 1.16](https://arxiv.org/pdf/math/9702205#page=20)。一是每点的 $\mathcal M(\zeta)$ 有限，并在必要时容纳经过 scaling 的结构。二是对可用的参数对，$\epsilon\mapsto\lambda_\epsilon$ 在规定的尾 club $\Delta$ 上递增连续并共尾于 $\zeta$，其定义域序型至多 $\alpha^+\le\lambda$。三是当 $\epsilon$ 为该域积点时，$Q_\epsilon\in\mathcal M(\lambda_\epsilon)$，有一个合法的新参数初段 $q'$ 满足
$$
 D(Q_\epsilon,\alpha,q')=D(M,\alpha,q)\cap\lambda_\epsilon,\qquad
 D(M,\alpha,q)=\{\lambda_\epsilon:\epsilon\in\Delta\}.
$$
第三型的特殊处理不能省。原文 [第 12–13 页](https://arxiv.org/pdf/math/9702205#page=12) 说明了直接对中间超幂套凝聚会遇到末扩张子初段条件的问题。

**列表的构造与核对。** 每行放入适用的基本 club，再放入所有合法三元组给出的 $D(M,\alpha,q)$。即使该行本来属于壳或可数共尾情形，也保留上层提升在这一行需要的候选。每个 $M$ 只有有限多个参数初段，$\alpha$ 的取值至多 $\lambda$ 个，故总宽度至多 $\lambda$。基本 club 保证非空。连续共尾映射的像是 club，且每个像积点来自域的一个积点，上式遂给出完整的截面闭合。由 §3.1 拉回即得所需列表。无需继续做该文 Lemma 1.17 以后的有限宽度压缩。这个简化只替代论文中排程的输入，不能声称由弱方阵反推了引理 9.3。

还要注意该预印本的 Corollary 3 另有 sharp 假设。此处取的是**模型内部的构造**，后继正确性由 §1 单独提供，没有把该推论中的额外假设抹去。

## 4　拆开 Jensen–Steel 的弱覆盖输入

这一节标注引用到哪一层，供在 Lean 中重建。原典 [Jensen–Steel §§3–6](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=6) 的 §5 也明确复用 [Mitchell–Schimmerling–Steel §3](https://arxiv.org/pdf/math/9702207) 的证明。不能把后者开头假设的背景可测基数带入这里。

### 4.1　局部构造

下文保留原文的统一模型路线，便于按文献编号对照。只求论文的局部结论时，见[两次覆盖的顺序](MS_COVER_ROUTE.md)。该路线先预迭代再对新模型作反设，并在真实共同后继处改用[固定参数的低迹](MS_LOW_TRACE.md)。

先固定一个**奇异强极限** $\kappa$，暂不把它等同于 §1 的任意奇异 $\lambda$。取 $\chi=\kappa^+$ 和正则 $\Omega$，使 $2^{<\chi}<\Omega$、$\chi^{++}<\Omega$，并使每个 $\alpha<\Omega$ 有 $|\alpha|^\omega<\Omega$。例如取大于前两个界的某个 $2^\xi$ 的后继，$\xi$ 无限。此处的 $W$ 是高度 $\Omega$ 的可迭代前鼠。

使用禁止指定临界点共尾度的 robust $K^c$ 构造。针对 JS 第 20 页脚注 13 的 MS 索引衔接，见[构造及次数次序](MS_ARRAY.md)、[壳认证](MS_CERTIFICATION.md)和[厚壳取表](MS_STATIONARY_CERTIFICATE.md)。下文仍按原文编号说明应取得的性质。若没有最大基数，调用原文 Theorem 4.19 取得堆栈 $S(W)$ 的厚性。若有最大基数 $\gamma_W$，看 $\eta_W=\operatorname{cf}^W\gamma_W$。若它带全测度，用序零测度作一次超幂并截到 $\Omega$，再应用稳定比较。参照原文 Proposition 4.4 与 Theorem 4.20，后一情形构造中还要排除相应的背景共尾度。不能把不稳定的原模型直接作为所有比较的起点。

对合格的 $W$ 取
$$
 D_W=\bigcap_{\Gamma\ {\rm thick\ for}\ W}
             {\rm Hull}^{S(W)}(\Gamma).
$$
这里的 thick 是原文 §4 中对模型和堆栈定义的性质。普通的“无界”不能替代它。比较两份模型得到公共终点 $Q$。原文 Theorem 4.23 将无下降的迭代图延拓到堆栈，并给出连续点和像的厚性。正反包含将两份 $D$ 送到同一 $D_Q$，故传递坍塌与选择无关。这就是 $\widetilde K(\chi,\Omega)$。Lemma 4.31 保证其高度至少为 $\chi$，避免只得到一个太短的坍塌。

### 4.2　为什么只证明一个比较主张就够

取 $\widetilde K(\chi,\Omega)\!\upharpoonright\chi$ 的 very soundness witness $W_0$。反设 $\zeta=(\kappa^+)^{W_0}<\kappa^+$。由于 $\kappa$ 奇异且 $|\zeta|=\kappa$，有 $\operatorname{cf}^V\zeta<\kappa$。这是安排共尾小壳的入口。

在原文 §5 的 phalanx-unstable 情形，设 $\nu=\operatorname{cf}^V(\eta_{W_0})<\kappa$，按从小到大依次在 $\kappa^+$ 以下、背景共尾度为 $\nu$ 的可测点用序零测度，得到替代模型 $W$。原文验证 $(\kappa^+)^W=\zeta$，且相关共尾度的可测点已排除。其他情形保留 $W_0$。取 $\pi:N\to V_{\Omega+\omega}$，其值域包含所需数据且在 $\zeta$ 中共尾，$|N|<\kappa$，对可数列闭合，必要时还对 $\nu$ 列闭合。强极限性在这里实质使用。若 $\theta<\kappa$ 是需要闭合的无限正则大小，选 $\theta,\operatorname{cf}\zeta$ 以上的 $\rho<\kappa$，则 $(2^\rho)^\theta=2^\rho<\kappa$。以这个大小交替取壳与补序列，取长度 $\theta^+$ 的连续并即可。

写 $\bar W=\pi^{-1}(W)$，按递增次序枚举它的无限基数 $\kappa_\alpha$。归纳命题 $I_\alpha$ 为存在 $W$ 上的正规迭代树，使末模型与 $\bar W$ 在 $\kappa_\alpha+1$ 以下相同。取最短树，早期树是后期树的初段，极限取并并沿指定良基共尾分支取直极限。若端点活动还须使用该端点的扩张子。原文 Remark 5.3 指出实际只要推进到 $\bar\kappa+1$。

后继步的核心是比较时保证 $\bar W$ 不被迫移动。把已有树及尾端 $\bar W$ 组成 phalanx，按每个临界基数第一次被越过的位置截取 $P_\beta$ 和实际投射次数 $k_\beta$。用 $\pi$ 的扩张子作
$$
 R_\beta=\operatorname{Ult}_{k_\beta}
       (P_\beta,E_\pi\!\upharpoonright\pi(\kappa_\beta)).
$$
有些 $R_\beta$ 只达到 protomouse 条件，须先执行原文的 $Q_\beta,S_\beta$ 修正。把同一轮涉及的可迭代性按原文编号排序，避免循环依赖。

| 顺序 | 本轮所证 | 使用哪一轮 |
|---|---|---|
| 1 | $(3)_\beta$，下方两模型比较可迭代 | 全部 $\gamma<\beta$ 上的 $(4)_\gamma$，Claim 5.23 |
| 2 | $(2)_\beta$，上方两模型比较可迭代 | 同一 $\beta$ 的 $(3)_\beta$，通过可数完备性回放，Claim 5.22 |
| 3 | $(6)_\xi$，修正后的 $\Psi_\xi^*$ 可迭代 | 所有 $\beta<\xi$ 的 $(2)_\beta$，Claim 5.21 |
| 4 | $(5)_\xi$，$\Psi_\xi$ 的特殊树可迭代 | 同一 $\xi$ 的 $(6)_\xi$，Claim 5.20 |
| 5 | $(4)_\xi$，原 $\Phi_\xi$ 可迭代 | 同一 $\xi$ 的 $(5)_\xi$，Lemma 5.16 |

这五行是引用的比较证明的依赖顺序，不是由形式编号即可推出的逻辑蕴含。稳定性、凝聚、分支选择和各次复制都需要另证。通过 Claim 5.8、5.6 完成 $I_\alpha\Rightarrow I_{\alpha+1}$。

### 4.3　局部矛盾和全局长度

对 $\alpha=\bar\kappa+1$，将 $(W,S_{\bar\kappa},\kappa)$ 与 $W$ 比较，得到临界点至少为 $\kappa$ 的图 $S_{\bar\kappa}\to H$，其中 $H$ 是末模型的初段。原文 §5 末尾给出三者在 $\kappa$ 的幂集上的一致性。接着分两种情况。

* 若 $S_{\bar\kappa}$ 为集合型短模型，由 $\kappa$-健全性和投射到 $\kappa$，比较将其放回 $W$ 的相应初段。一个已经被压到 $\kappa$ 的初段却包含 $W$ 的全部 $\kappa$ 子集，违反 $W$ 中的 Cantor 定理。
* 若为高度 $\Omega$ 的 weasel，沿无下降分支利用厚像和定义性差别，得到首个临界点小于 $\kappa$ 的扩张子 $E$。把末模型的有限壳参数拉回，用有限支撑 $a$ 表示。限制 $E$ 到覆盖 $\kappa+1$ 和这份额外支撑的片段。因子图临界点高于 $\kappa$ 且像含该参数，厚像和壳性质保证小超幂仍有 $W$ 的全部 $\kappa$ 子集。该片段在迭代树的一致区间内由一个 $\kappa$ 子集编码，故代码在 $W$。在 $W$ 内按有限支撑和短函数枚举其低输出，只需 $\kappa$ 个号，再次违反 Cantor 定理。

这两段用到的健全性、定义性失败、参数回拉和扩张子编码分别见 [Jensen–Steel 第 29–32 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=29)。它们是该局部定理最不能略去的证明责任。由此得到 Theorem 3.1 的奇异**强极限**结论。

最后在任意大的正则 $\chi$ 处取共尾度为 $\chi$ 的奇异强极限 $\mu$。例如取严格高于 $\chi$ 的起点，沿 $\chi$ 次严格递增的幂集基数迭代取极限。由原文 Lemma 6.1，$\widetilde K(\chi,\mu^+)\!\upharpoonright\chi$ 满足同一局部归纳定义。Corollary 6.2 使两份这样的初段在公共长度上一致。因此这些初段给出唯一的真类 $K_*$。这解决了模型的拼合。

**还要区分两次弱覆盖。** 拼合本身没有去掉 $\lambda$ 为强极限的条件。一般后继上的共尾度下界使用 [Mitchell–Schimmerling，Weak covering without countable closure](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf) 的去闭包论证和 Jensen–Steel 的最终定理。旧文的原始背景有可测 $\Omega$，故不能单独用它来代替 Jensen–Steel 的结论。要形式化任意奇异 $\lambda$，还需在可用的稳定背景中重建那一段去闭包证明。

### 4.4　去掉可数闭包时究竟要替换哪一步

以下按 [Mitchell–Schimmerling，§§1–3](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=2) 分离组合部分与精细结构部分。这里的 $i,j$ 是壳的**指标**，不用覆盖主文的映射记号。沿用原文的 $W$ 和 $\pi_i:N_i\cong X_i$。下面描述的是在有该文所需的比较与复制结论时，反证怎样闭合。

**定位唯一可能失败的箭头。** 假设 $\lambda$ 是所考察的内模型后继且 $\operatorname{cf}^V\lambda<|\kappa|^V$，其中 $\kappa$ 是该后继的内模型前驱。在目标应用中 $\kappa$ 是奇异基数。取正则 $\varepsilon$ 满足
$$
 \max(\aleph_2,(\operatorname{cf}^V\lambda)^+)
 \le\varepsilon\le|\kappa|^V .
$$
作连续初等链 $X_i$，$i<\varepsilon$，令先前的链作为一个对象进入下一壳，$X_i\cap\varepsilon=\varepsilon_i$ 为序数，$|X_i|=|\varepsilon_i|$。可在初始壳逐点加入一份 $\lambda$ 的短共尾列。每个后继轮还可要求较晚壳的临界点超过先前传递坍塌的序数高度。所加资料均少于 $\varepsilon$，取连续并后在一个 club 上 $\varepsilon_i=i$。

若 $\operatorname{cf}i>\omega$，$X_i$ 内每个可数共尾度的序数都有共尾列在壳中。对原文所用的外部可数列，还可将其逐项信息压在某个较早阶段。由内部可逼近性，那个阶段作为集合在 $X_i$ 中，在所考察序数上的截面或已共尾，或有壳内上界。这是所需的可数共尾度连续性的来源。精确地，若 $\operatorname{cf}^V\alpha=\omega$ 且 $\sup\pi_i[\alpha]<\pi_i(\alpha)$，取外部共尾列 $\alpha_n$。将 $\pi_i(\alpha_n)$ 全部放入一个早阶段 $X_h$。于是
$$
 \sup(X_h\cap\pi_i(\alpha))=\sup\pi_i[\alpha]<\pi_i(\alpha).
$$
左端属于 $X_i$，理应被 $\pi_i[\alpha]$ 中更大一点严格超过，矛盾。

每个壳上取最小失败指标 $\alpha_i$。用原文 Lemma 1.6，在该指标处下方的 $(3)$ 已成立，而且 $(6)\Rightarrow(5)\Rightarrow(4)\Rightarrow(1)$ 均已成立，唯一尚能失败的是 $(2)$。也就是 §4.2 的 $(3)\Rightarrow(2)$ 这一步不能再宣称来自完整的可数闭包。

**把两个壳的局部问题对齐。** 在 $\operatorname{cf}i>\omega$ 的平稳集上，有限个取自 $X_i$ 的参数可以同时固定。若 $z_i\in X_i$，由连续性取 $h_i<i$ 使 $z_i\in X_{h_i}$，第一次压低使 $h_i$ 固定，第二次从 $|X_{h_i}|<\varepsilon$ 个值中取平稳常值纤维。对 $\alpha_i$、关键临界点 $\kappa_i$、相邻后继 $\lambda_i$、对应树位置的像及两个投射次数使用此法。由先前加入的高度间隙，固定的大序数的原像严格增加。

取 $j$ 为该平稳集中的一个自身极限点。把上方坏树压到一份可数数据 $\psi$，允许坏树长度为零，对应超幂本身不良基。再取早期 $i<j$ 捕获 $\operatorname{ran}(\psi)\cap X_j$ 的每个成员。令 $\pi_{ij}=\pi_j^{-1}\pi_i$，则 $\pi_i=\pi_j\pi_{ij}$。不用宣称 $E_{\pi_j}$ 可数完备。

**两种坏性不能混同。** 按原文 Definition 2.4，对给定下方模型 $M$ 写
$$
 \begin{aligned}
 B_\infty(M)&\iff
 (W,\operatorname{Ult}(M,\pi_i,\kappa_i),\pi_i(\kappa_i))
       \text{ 是不可迭代的 phalanx},\\
 B_j(M)&\iff
 (W_j,\operatorname{Ult}(M,\pi_{ij},\kappa_i),\kappa_j)
       \text{ 是不可迭代的 phalanx}.
 \end{aligned}
$$
这里的超幂次数由模型和临界点决定。在 $Q_j$ 中对 $\pi_{ij}[\kappa_i]$ 及指定参数取壳，得到 $Q^*$。要证明它不纳入别的低序数。集合型时还须证明 $\pi_{ij}$ 在 $\lambda_i$ 连续。原文 Lemmas 2.1–2.3 用凝聚和移位得到
$$
 B_\infty(Q^*),\qquad \neg B_j(Q^*).
$$
仅有这两个判断不会导致矛盾。还需 Lemmas 2.10–2.12 的复制、放大和再复制。它们给出 $Q^*$ 可与原先的下方模型串共同迭代，且这种迭代的每个末模型初段均不满足 $B_j$。

**最小坏模型怎样收尾。** 从 $Q_i$ 出发，若某次允许的迭代有真初段满足 $B_\infty$，或有下降后仍满足 $B_\infty$，取见证末模型的最短坏初段继续。原文 Facts 3.2.1–3.2.2 保证仍能比较且过程终止。这是迭代理论输入，不能由“每次取最短”推出。所得 $M^*$ 可在 $X_j$ 中选取，于是 Lemma 2.6 给 $B_j(M^*)$。

在同一组下方模型上比较 $M^*$ 与 $Q^*$。由最小性，$M^*$ 一侧的主分支从它出发且不下降，末模型是 $Q^*$ 一侧末模型的初段。否则后者会是前者的一个仍然 $B_\infty$ 的真初段，或出现最小性所排除的下降。通过 $[a,f]\mapsto[a,\varphi(f)]$ 的移位，$B_j$ 沿临界点足够高的分支图保持。于是这个初段满足 $B_j$，与上段的遗传否定矛盾。原文 Lemmas 3.1–3.4 正是这一收尾。

**仍需从具体背景提供的输入。** 把这个论证移到本题，须先以 Jensen–Steel 的稳定模型证明这里对 $W$ 用到的特殊可迭代性，特别是 Facts 2.11.1、3.2.1、3.2.2。不能仅把旧文的可测 $\Omega$ 改写为“大正则 $\Omega$”。上述分解把依赖集中到了这些具体的复制和终止问题上。

### 4.5　用更高的背景处理一个指定的 $\lambda$

[单个奇异基数的弱覆盖](MS_LOCAL_COVERING.md) 将 JS 6.1 提供的稳定背景用于小于其最大基数的外部共尾度的交换界。其式 (2.2) 说明在最后一个下标，上方交换界因共尾性先等于模型后继，比较才要推出严格小于。第 5 节以一个固定片段码显式重建所有 $\kappa$ 子集，避免把外部数量界当作模型内的枚举。关键的片段码成员关系另见[第零级关系回拉](MS_FRAGMENT_CODE.md)，该文专门处理 MSS 3.11 中不能强迫供体位置为零的问题。[局部弱覆盖 §6](MS_LOCAL_COVERING.md) 列出要重做的复制与终止论证。按[两壳反证篇 §§3–6](MS_ORDER.md)可将 MS 2.8、2.10–12 和 3.2 的用途分开。先对较早位置的上方系统作[特殊树放大](MS_ENLARGEMENT.md)，取得中间商的比较图后，才把它们作为首次失败处的[备用根](MS_JOINT_SOURCES.md)。

## 5　哪些结论可直接供下一层调用

* 对宽度一，直接给出**同一个**核心模型中的 $\lambda,\nu,F$ 以及到背景的传递成员满嵌入。已有 `oc_card_square_transfer_l` 搬运图、序型和相容性。真实后继证明在背景加入，调用 `oc_card_square_no_thread_l`。切勿把目标后继正确性直接放进 `Oc_card_square_d` 的定义。
* 对排程，只需从模型中搬出一个 club 上的列表和每行的短序型、基数见证。可用 §3.1 先拉回，再沿传递成员满嵌入上推。无需另证列表对所有外部候选贯穿的行为。
* 项目目前能直接使用的 Woodin 推论见 [`woodin_measurable_above_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)。它证明了一个方向的强度比较，没有提供 MS 模型的构造、迭代策略、比较或方阵生成。此处不得以一个没有仓库实例的 `K` 参数宣告引理 9.3 已形式化。
