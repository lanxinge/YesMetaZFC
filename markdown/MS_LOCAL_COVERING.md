# 单个奇异基数的弱覆盖　选择背景与最后一个矛盾

本篇接[方阵篇 §4](MS_SQUARE.md)。目标是为一个给定的背景奇异基数 $\kappa$ 得到正确的 $\kappa^+$。这里把大奇异强极限和待处理的小奇异基数分开，给出一个只需处理稳定背景的次序。随后核对最容易混淆的两个指标和最后的计数。仍以文献的迭代、凝聚、复制和比较为深层输入，§6 说明尚未独立证明的部分。

以下简称 [Jensen–Steel 2013 年 2 月 26 日稿](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf) 为 JS，[Mitchell–Schimmerling–Steel 预印本](https://arxiv.org/pdf/math/9702207) 为 MSS，[Mitchell–Schimmerling 1995](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf) 为 MS。引用 MSS 时用预印本页码。所有大小和共尾度默认在 $V$ 中计算。

## 1　先固定很高的稳定背景

令 $\tau$ 为严格大于 $\kappa^+$ 的正则基数，从大于 $\tau$ 的基数开始取长为 $\tau$ 的严格递增连续列，后继步取幂集基数。记上确界为 $\mu$，$\Omega=\mu^+$。则
$$
 \operatorname{cf}\mu=\tau,\qquad
 \forall\alpha<\mu\quad 2^{|\alpha|}<\mu,\qquad
 \forall\alpha<\Omega\quad |\alpha|^\omega<\Omega.
$$
最后一项用 $\operatorname{cf}\mu>\omega$ 把任何 $\omega$ 列界在某个较小的初段中，再把各初段上的计数相加。

只在**高处的 $\mu$** 先取得一个算对后继的模型，见[两轮覆盖 §§1–5](MS_COVER_ROUTE.md)。若直接引用文献，使用 [JS Theorem 3.1](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=7)。截到 $\Omega$ 并按[稳定化篇](MS_STABILIZE.md)重新取这一次的构造输出及其定义壳，得高度为 $\Omega$ 的稳定 collapsing weasel $W$，满足
$$
 \operatorname{cf}^V\gamma_W=\tau,\qquad
 \tau\subseteq\operatorname{Def}^W .
 \tag{1.1}
$$
本篇只对这一只 $W$ 证明
$$
 \lambda=(\kappa^+)^W\le\kappa^+ . \tag{1.2}
$$
这里的目标是排除严格不等号。若另选 [JS 6.1–6.3](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=32) 的统一见证，$W$ 与 $K_*$ 在 $\tau$ 以下相同，因而 $\lambda=(\kappa^+)^{K_*}$。两边任何一张 $\kappa\to\beta$、$\kappa<\beta<\kappa^+$ 的满射都可在各自的 $\kappa^+$ 高度以下找到，故由低段即可判定。但本篇不要求两次选择的模型在所有高度拼合。

若严格小于，则 $|\lambda|=\kappa$，$\operatorname{cf}\lambda<\kappa$，后一个严格不等式由共尾度的正则性和 $\kappa$ 的奇异性给出。以下保留此反设。

**高背景解决的第一件事。** 记 $P$ 为高度 $\Omega$ 的可迭代 collapsing weasel，$\gamma_P$ 为其最大基数，$\eta_P=(\operatorname{cf}\gamma_P)^P$。[JS Proposition 4.4(4)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=8) 给出
$$
 \operatorname{cf}^V\gamma_P=\operatorname{cf}^V\mu=\tau,\qquad
 \eta_P\ge\tau .
 \tag{1.3}
$$
后一个不等式只用模型内共尾图向外仍共尾。因此在已有的稳定模型之间组装 phalanx 时，若各交换界都小于 $\tau$，JS Definition 4.7(2) 的前件 $(\eta_P^+)^P\le\lambda_\xi$ 不可能成立。小于 $\Omega$ 的可迭代模型按 Definition 4.3 稳定。对已组装的稳定 phalanx，后续正规树的高度控制见[稳定高度篇 §§1–2](MS_STABLE_HEIGHT.md) 对 Lemma 4.8 的展开。不能从交换界小直接推出每个单独的模型可迭代或稳定。

**高背景解决的第二件事。** 在 JS Claim 5.12 所考虑的无下降树模型 $P$ 中，若代表函数 $f:[d]^m\to\gamma_P$ 满足 $d<\kappa$，则其值域严格有界于 $\gamma_P$，因为 $|[d]^m|<\kappa<\tau$。就算只在一个正集上取低值，也可在其余处改成 $0$。因此该处的长超幂在最大基数上连续。无须对这些 $d$ 使用从额外的 $\nu$ 列闭包导出的测度完备性。这个结论只涉及最大基数的连续性，尚未排除由可数多行构成的下降链。

可见，本次**低处**的比较不走 JS 第 23 页消除特定共尾度可测点的迭代。高处 Theorem 3.1 自身的证明仍要处理原有不稳定分支。二者不能循环使用。

## 2　归纳只需走到一次真正的后继

令 $\varepsilon=\max(\omega_2,(\operatorname{cf}\lambda)^+)<\kappa$。在容纳 $W,\Omega,\mu,\tau,\kappa,\lambda$ 和比较资料的集合结构上取 [MS §1](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=1) 的连续、内部可逼近链。每个壳包含一张固定共尾映射 $\operatorname{cf}\lambda\to\lambda$，逐点包含其定义域。每个壳的大小严格小于 $\varepsilon$。取适用的指标 $i$，记逆坍塌为 $\pi:N\simeq X_i$，原像加横线。选到满足下文比较要求的 $i$ 是去掉可数闭包的核心，见 §6。

由此有
$$
 \bar\kappa=\pi^{-1}\kappa,\qquad
 \bar\lambda=\pi^{-1}\lambda=(\bar\kappa^+)^{\bar W},\qquad
 \pi[\bar\lambda]=X_i\cap\lambda,\qquad
 \sup\pi[\bar\lambda]=\lambda .
 \tag{2.1}
$$
最后一个等号来自最初放入的共尾映射，与 $X_i$ 是否对所有可数列闭合无关。

用 [JS §5](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=24) 的归纳。枚举 $\bar W$ 的无限基数为 $\kappa_\beta$。取 $\kappa_{\beta_*}=\bar\kappa$，则 $\lambda_{\beta_*}=\kappa_{\beta_*+1}=\bar\lambda$。保留 $\beta_*$ 能避免在整个证明里把基数与它在枚举中的位置混用。每步以最短树为起点，将模型的下一处一致性归约到修正后的两模型 phalanx 的可迭代性。只需要 $\beta\le\beta_*$ 的这些判断。此时下方交换界至多 $\bar\lambda$，相应上方的 $\sup\pi[\lambda_\beta]$ 至多 $\lambda$，故均小于 $\tau$。执行比较时生成的新交换界则交给 JS 4.8，不另外假设它们仍低于 $\tau$。

**记号校正。** [JS 第 28 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=28) 定义 $\Lambda_\beta=\sup\pi[\lambda_\beta]$。因而在所需的这个位置，
$$
 \boxed{\ \Lambda_{\beta_*}=\lambda=(\kappa^+)^W\ } .
 \tag{2.2}
$$
[JS 第 31 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=31) 在解释幂集相同时印成了严格小于。按同一稿前面的定义与选壳，那里不能使用该严格不等式。[MSS 第 30 页 Corollary 3.12 之后](https://arxiv.org/pdf/math/9702207#page=30) 明确把等式和由比较得到的反向严格界分成两步。这里沿用这个次序。仅仅在一个严格低于模型后继的截面上一致，不能推出已收齐该模型的 $\kappa$ 子集。

## 3　只在共同的后继上作最后比较

记 $S=S_{\beta_*}$。由前述归纳，$S$ 在 $\Lambda_{\beta_*}$ 以下与 $W$ 一致，$\Lambda_{\beta_*}$ 在 $S$ 是 $\kappa$ 的后继或初始高度，且 $(W,S,\kappa)$ 可迭代。其中低段和后继的计算见[导出长商 §§3–4](MS_DERIVED_LOW.md)。使用该计算以前，要由前述归纳取得良基性，并在顶行有缺失时先完成修正。由 (2.2) 和可接受性，有
$$
 \mathcal P(\kappa)\cap W\subseteq\mathcal P(\kappa)\cap S . \tag{3.1}
$$

比较 $W$ 和 $(W,S,\kappa)$。[稳定高度篇 §§2–4](MS_STABLE_HEIGHT.md)说明为何有最大基数的背景也能在 $\Omega$ 前结束比较。此处选 $W$ 为[构造输出的定义壳的坍塌](MS_THICK_TRANSFER.md)。它的所有元素均由任意一个 $\tau$-club 的有限参数定义。

* 若 $S$ 为集合型，任何下降来源的末模型首次缺失理论的界至少为 $\lambda$，从 $S$ 无下降所得的相应界却至多为 $\kappa$。严格初段也由共同后继排除，详见[低迹篇 §1](MS_LOW_TRACE.md)。
* 若 $S$ 高度为 $\Omega$，得同一末模型 $B$ 及无下降图 $i:W\to B$、$j:S\to B$，后者逐点固定 $\kappa$ 以下。还有从原树、有限修正和长超幂来的图 $u:W\to S$。由[共同固定点](MS_THICK_TRANSFER.md)得 $i=ju$，故 $d=\operatorname{crit}i\le\operatorname{crit}\pi<\kappa$。下节处理这种情况。

## 4　被使用的扩张子与使用后的模型

令 $\eta+1$ 为 $W$ 侧树 $\mathcal U$ 主分支上 $0$ 以后的第一点。写
$$
 D=M^\mathcal U_\eta,\quad E=E^\mathcal U_\eta,\quad
 P=M^\mathcal U_{\eta+1}=\operatorname{Ult}(W,E),\quad d=\operatorname{crit}(E)<\kappa.
$$
$D$ 提供扩张子，树上的前驱却是 $0$。除非 $\eta=0$，选取扩张子的节点未必在这条主分支上。式 $s=[a,f]_E$ 和小超幂的因子图在 $P$ 一侧读，$E$ 的序列位置则在 $D$ 一侧读。

依[低迹篇 §§2–4](MS_LOW_TRACE.md)，式 (3.1) 中每个 $x$ 都可在 $P$ 中用像参数、$\kappa$ 以下的有限序数和同一个有限参数 $s$ 定义其成员关系。写 $s=[a,f]_E$，$a$ 是自然长度以下有限支撑。令
$$
 A=(\kappa+1)\cup a,\qquad G=E\!\upharpoonright A,\qquad
 k:\operatorname{Ult}(W,G)\longrightarrow P .
$$
因子图 $k$ 的像含全部这些参数和 $\kappa$，逐点固定 $\kappa$ 及以下，故
$$
 \mathcal P(\kappa)\cap W\subseteq
 \mathcal P(\kappa)\cap\operatorname{Ult}(W,G). \tag{4.1}
$$

还要取得 [JS 第 32 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=32) 所用的片段编码。将 $a\setminus(\kappa+1)$ 按递增序重标为有限个额外记号，$G$ 在 $W$ 中有一份 $\kappa$ 子集码。[片段码篇 §§2–5](MS_FRAGMENT_CODE.md) 从树的一致性、次数下界和贴近性回拉 $\Sigma_1$ 关系，允许 $\eta>0$。这里不用 MSS 3.11 Claim 3 的 $\eta=0$，因为 [Mitchell–Schimmerling 2019 年稿第 10 页脚注 4](https://www.math.cmu.edu/~eschimme/Measurables-in-K.pdf#page=10) 已指出那一步的缺口。

## 5　只枚举短值函数即可违反 Cantor 定理

固定 §4 的这一个 $G$。就在 $W$ 中给所有有限个 $d$ 坐标的元组、$A$ 的有限支撑及下述函数和测度问题编号。高支撑用前面的有限标记。拓扑或外部迭代映射均不参与编号。

若 $x=[b,f]_G\subseteq\kappa$，在每个支撑上添入作为坐标的 $\kappa$。该坐标的投影函数 $p$ 在超幂中恰代表 $\kappa$。令 $b'=b\cup\{\kappa\}$，对 $u\in[d]^{|b'|}$ 定义
$$
 g(u)=f(u\!\upharpoonright b)\cap p(u),
$$
其中限制表示从合并后的元组中投影到标号属于 $b$ 的坐标。则 $g\in W$，$x=[b',g]_G$，且 $g$ 的每个值都是 $d$ 的子集。最后一点是因为 $p(u)<d$。故 $g$ 完全由 $[d]^{|b'|}\times d$ 上的一个二元关系表示。在 $W$ 中每个有限元数至多有 $2^d\le\kappa$ 种这样的关系。用到的是 $d<\kappa$ 和 $W$ 的 GCH。若一开始数所有值可落入整个 $W$ 的函数，根本得不到这个上界。

只有代码计数仍不够，须在 $W$ 内有从代码到集合的函数。给定合法 $(b',g)$ 和 $\xi<\kappa$，取 $B=b'\cup\{\xi\}$，置
$$
 \xi\in Z_{b',g}
 \quad\Longleftrightarrow\quad
 \{u\in[d]^{|B|}:u_\xi\in g(u\!\upharpoonright b')\}\in G_B .
 \tag{5.1}
$$
右侧每个询问都用同一个片段码回答。因子图固定这些坐标，式 (5.1) 恰读出 $x$ 的成员关系。$W$ 内形成所有 $Z_{b',g}$，最多 $\kappa\cdot\aleph_0\cdot\kappa=\kappa$ 项。由式 (4.1)，它们覆盖了 $\mathcal P^W(\kappa)$ 的每个元素作为**一整项**。这是 $W$ 中到该幂集的满射，矛盾。这里既不用 $G$ 的整个外部超幂在 $W$ 中，也不能只在 $V$ 中估计 $\mathcal P^W(\kappa)$ 的大小。

## 6　去掉可数闭包的具体剩余责任

对照 [MS §2–3](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=5) 以及 [Mitchell–Schimmerling 2019 草稿第 3–5、13–14 页](https://www.math.cmu.edu/~eschimme/Measurables-in-K.pdf#page=3)。后一文使用了类似的两个要求，但其 §2 明确临时引入可测 $\Omega$ 并指往 JS。因此不能把其 Theorem 3 当成无额外条件的现成替代。

* **哪些性质已经有了背景。** 对小于 $\tau$ 的交换界，式 (1.3) 去掉了 JS 5.5 对不稳定 phalanx 的顾虑，也给 5.12 所需的最大基数连续性。内部可逼近的链给可数共尾度连续性、固定有限个像参数和捕获压缩后反证所需的早期 $i<j$，见[方阵篇 §4.4](MS_SQUARE.md)。
* **两个壳的回拉。** [低序数、共尾性及两张因子图](MS_PULLBACK.md) 给出高背景中的取表办法，单独排除商本身不良基且压缩图有界的情形。商良基时，[真例制表](MS_POSITIVE_DIAGRAM.md) 尝试直接在下方实现一份可数反例。
* **还要成立的复制。** MS 2.1 的集合型 $Q_j$ 要证明压缩图在 $\Lambda_j$ 共尾，原文通过凝聚插入 $W$ 的真初段，复制坏树后矛盾。对长度小于 $\Omega$ 的单树，替代路线使用[可数坏树归约](MS_BRANCH_ABSOLUTENESS.md)和[两张图的跨根复制](MS_TWO_ROOTS.md)。共尾以后按[还原篇 §§4–6](MS_SET_PULLBACK.md) 核对高参数和两个满同构。MS 2.2 的高度 $\Omega$ 情形使用对 $\kappa_j$ 与单个参数的壳的有向极限。这里的 $W$ 有最大基数，不能无证明地把所得 $Q^*$ 当成满足完整 ZFC 的模型。[高度型比较篇](MS_WEASEL_COMPARISON.md) 用集合上的分离、替代和有限投射界给出另一种末分支分类。
* **哪个系统要能迭代。** MS 2.8 是 $\vec P_i$ 以 $Q_i$ 收尾的可迭代性。2.11.1 是将中间超幂放大、复制到 $W$ 上的诸树后，再以 $Q_j$ 收尾。2.12.1 要在任意一次允许的迭代和末模型初段后仍能重复此复制。只验证 $(\bar W_i,Q_i)$ 两个模型的可迭代性，无法替代这一组共同的备用模型。
* **最小坏模型。** MS Facts 3.2.1–2 分别要求替换为最短坏初段后仍能作下一轮、且不能无限进行这种迭代再截断。[集合型直接比较](MS_DIRECT_COMPARISON.md)尝试整个省掉这一段。高度型可只重选固定后继的完整初段，[终止篇](MS_TERMINATION.md)给出低坐标像上界和构造阶段的两种下降。每轮重选后怎样再用原备用根，见[来源篇 §7](MS_JOINT_SOURCES.md)。对唯一需要排除的完整段，见[最后一次复制](MS_LAST_COPY.md)。原文将这些事实追溯至 [Steel，The Core Model Iterability Problem，第 9 章](https://doi.org/10.1017/9781316716892.010) 的方法。[Schimmerling 的 Toolbox，第 52、55 页](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=52) 说明普通来源的 phalanx 怎样复制到背景构造，还特意指出存在修正模型时要用广义版本。单个模型上的可迭代性并非这些事实的证明。

**重建时先读[两个共尾度](MS_REPAIR_BOUNDS.md)和[归纳与比较的次序](MS_ORDER.md)。** 对严格早于首次失败的坐标，先用各自已有的上方两根策略，经过[共同来源](MS_JOINT_SOURCES.md)与[放大](MS_ENLARGEMENT.md)，得到中间商的比较。再把比较的结果用于首次失败处。对于已经给出一棵树的情形，[回溯](MS_RESURRECTION.md)处理两次调用的共同段，[单步改选](MS_CHANG_TRACE.md)处理一条边，[递推](MS_SURVIVAL.md)处理一整轮和重启，[多根分支](MS_MULTI_BRANCH.md)处理极限时要保留什么。最后用次序篇 §§5–6 区分集合型与高度型，核实 MS 2.6 的坏性传递。

这给出了到 §2 所需反证的候选推导。高处的认证与逐次凝聚另按[MS 数组篇](MS_ARRAY.md)展开。还用到该篇 §5 所列的精细结构输入，以及[按需保留坐标](MS_DELAYED_COORDINATES.md)时对同一批测试的实现。正式对外引用一般弱覆盖时仍应引用 [JS Theorem 1.1(5)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=2)。
