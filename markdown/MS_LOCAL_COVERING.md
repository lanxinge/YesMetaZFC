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

现在仅在**高处的 $\mu$** 使用 JS Theorem 3.1。由 [JS Lemma 6.1 的证明](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=32) 和 Corollary 6.2、Definition 6.3，可取高度 $\Omega$ 的稳定 collapsing weasel $W$，其最大基数为 $\mu$，且
$$
 \tau\subseteq\operatorname{Def}^W,\qquad
 W\!\upharpoonright\tau=K_*\!\upharpoonright\tau .
 \tag{1.1}
$$
这里的 $K_*$ 可先只取局部归纳定义给出的公共初段。它的存在性和拼合使用大奇异强极限版本，未在 $\kappa$ 处调用要证明的一般后继正确性。把拼合结论用到任意奇异 $\kappa$ 时，尚有以下工作。

**低后继相同。** 两边都把 $\kappa$ 看成基数，且 $\kappa^+$ 也是两边的基数。任何对 $\kappa<\beta<\kappa^+$ 的满射 $\kappa\to\beta$ 都可在所在模型的 $\kappa^+$ 高度以下找到，因为该图遗传大小至多 $\kappa$，两个前鼠的可接受性把它放在相应基数层。故由 (1.1)
$$
 \lambda=(\kappa^+)^W=(\kappa^+)^{K_*}\le\kappa^+ .
 \tag{1.2}
$$
若严格小于，则 $|\lambda|=\kappa$，$\operatorname{cf}\lambda<\kappa$，后一个严格不等式由共尾度的正则性和 $\kappa$ 的奇异性给出。以下保留此反设。

**高背景解决的第一件事。** 记 $P$ 为高度 $\Omega$ 的可迭代 collapsing weasel，$\gamma_P$ 为其最大基数，$\eta_P=(\operatorname{cf}\gamma_P)^P$。[JS Proposition 4.4(4)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=8) 给出
$$
 \operatorname{cf}^V\gamma_P=\operatorname{cf}^V\mu=\tau,\qquad
 \eta_P\ge\tau .
 \tag{1.3}
$$
后一个不等式只用模型内共尾图向外仍共尾。因此在已有的稳定模型之间组装 phalanx 时，若各交换界都小于 $\tau$，JS Definition 4.7(2) 的前件 $(\eta_P^+)^P\le\lambda_\xi$ 不可能成立。小于 $\Omega$ 的可迭代模型按 Definition 4.3 稳定。对已组装的稳定 phalanx，后续正规树的稳定性才用 Lemma 4.8。不能从交换界小直接推出每个单独的模型可迭代或稳定。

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

## 3　最后一步只需一串包含

记 $S=S_{\beta_*}$。由前述归纳，$S$ 在 $\Lambda_{\beta_*}$ 以下与 $W$ 一致，且 $(W,S,\kappa)$ 可迭代。其与 $W$ 比较，得到正规树 $\mathcal U$ 和 $j:S\to H$，$H$ 为树末模型的初段，$j$ 固定 $\kappa$ 以下每个序数。这是 [MSS Lemma 3.9](https://arxiv.org/pdf/math/9702207#page=31) 与 JS 第 31 页联用的比较结论。

由 (2.2) 和可接受性，$W$ 中的每个 $\kappa$ 子集已在 $W\!\upharpoonright\Lambda_{\beta_*}$ 中，故在 $S$ 中。对这样的 $x$，有 $j(x)\cap\kappa=x$，因为 $j$ 固定各个测试序数并保持隶属。因此
$$
 \mathcal P(\kappa)\cap W\subseteq \mathcal P(\kappa)\cap S
 \subseteq\mathcal P(\kappa)\cap H .
 \tag{3.1}
$$
这已经足够，不需要先声称 $j$ 固定整个幂集。

**若 $S$ 是集合型前鼠。** MSS 3.10 的两种输出是真初段和使用恰在 $\Lambda_{\beta_*}$ 处的扩张子的超幂。后者要求 $E^W_{\Lambda_{\beta_*}}\ne\varnothing$。在 (2.2) 处该指标是 $W$ 的真基数，Mitchell–Steel 好序列没有以真基数为指标的扩张子。可对照 [Schimmerling 第 15 页](https://arxiv.org/pdf/math/9702205#page=15) 的同一索引性质。故 $S$ 是 $W$ 的真初段。在 $W$ 内，用 $S$ 的 $\kappa$-健全性和至多为 $\kappa$ 的投射序数，从 $\kappa$ 与有限标准参数枚举 $S$，至多需要 $\kappa$ 个有限公式和实参。结合 (3.1) 违反 $W$ 的 Cantor 定理。这里真正用到了 MSS 3.10 的无移动论证，即末次下降后两张逆坍塌对同一个标准壳的唯一性。单独的“集合型”不足以说明 $S$ 是 $W$ 的成员。

**若 $S$ 高度为 $\Omega$。** JS 第 31 页由厚像和定义性得到 $H$ 就是 $\mathcal U$ 的末模型，主分支无下降，且 $i^\mathcal U_{0,\infty}$ 的临界点小于 $\kappa$。一个具体理由是从 $W$ 经下方迭代、长超幂再经 $j$ 的复合图，其临界点 $d\le\operatorname{crit}(\pi)<\kappa$，像在 $H$ 中厚。这个像不可由 $d$ 以下参数生成 $d$，而 $W$ 在 $d$ 具有定义性。若主分支图固定 $\kappa$ 以下所有点，定义性会传到 $H$，矛盾。比较需要的厚性和定义性保持仍使用 JS 4.23、5.19 及末段的模型论论证。

## 4　被使用的扩张子与使用后的模型

令 $\eta+1$ 为 $\mathcal U$ 主分支上 $0$ 以后的第一点。写
$$
 D=M^\mathcal U_\eta,\quad E=E^\mathcal U_\eta,\quad
 P=M^\mathcal U_{\eta+1}=\operatorname{Ult}(W,E),\quad d=\operatorname{crit}(E)<\kappa.
$$
$D$ 提供扩张子，树上的前驱却是 $0$。除非 $\eta=0$，选取扩张子的节点未必在这条主分支上。沿用 [MSS 第 33–35 页 Lemma 3.11 的 Claim 1](https://arxiv.org/pdf/math/9702207#page=33)，取得有限参数 $s$ 使 **$P$** 在 $\kappa$ 有带参数的壳性质。这里要按“第一个分支后继”理解 [JS 第 32 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=32) 的位置。等式 $s=[a,f]_E$ 和小超幂的因子图都在 $P$ 一侧读。$E$ 的序列位置则在 $D$ 一侧读。

**回拉这份参数的计算。** 假如在 $P$ 上每个有限参数都失败，沿主分支归纳其失败持续。极限时将一份可能成功的有限参数置于某个较早的像中，取厚集的共同连续点。若较早模型有遗漏的 $\kappa$ 子集，末端用参数像和厚点像定义它的迹，就可沿图反射同一迹，矛盾。后继时将参数写成 $[a,f]_{E'}$。扩张子贴近被作用的模型，因子测度 $(E')_a$ 在该模型中。若后继能以新参数和厚点 $c$ 给出旧集合 $A\subseteq\kappa$ 的迹，取 $c$ 在映射固定点中。对每个 $\beta<\kappa$，
$$
 \beta\in A\quad\Longleftrightarrow\quad
 \{u:\beta\in t(f(u),c,\vec b)\}\in (E')_a ,
$$
其中 $\vec b$ 是有限个 $\kappa$ 以下的参数。这样就在原模型由 $f,(E')_a$ 和这些低参数得到同一迹。与对这一组参数选的遗漏集冲突。后续箭头在 $\kappa$ 以下的固定性来自正规性及首步使用的长度界。共同厚集、固定点与贴近性是该论证的迭代理论输入。由末端存在 $j$ 搬出的壳参数知原来的失败不可能。

取 $s=[a,f]_E$，$a$ 是自然长度以下有限支撑。让
$$
 A=(\kappa+1)\cup a,\qquad G=E\!\upharpoonright A,\qquad
 k:\operatorname{Ult}(W,G)\longrightarrow P
$$
为包含这组支撑的因子图。此处 $a$ 的各坐标均可用。$A$ 包含序数 $\kappa$ 本身，故 $k$ 固定所有 $\xi\le\kappa$，且 $s\in\operatorname{ran} k$。因子图的像厚，因此壳性质将 $P$ 中每个 $\kappa$ 子集放入这个像的传递坍塌。具体说，取像内的厚集，$\kappa$ 以下种子和 $s$ 都在像中，生成壳仍在像中。其坍塌里的低集合 $x$ 由某个 $y$ 的低迹表示。在因子图的源中对 $k^{-1}(y)$ 截到 $\kappa$，得到 $x$。这一步只需逐点固定 $\kappa$ 以下和在源内能对 $\kappa$ 截取。

对 (3.1) 的每个 $x\in W$，首步以后的迭代不再增加这里所需的低集合，按 JS 第 32 页所用的一致性给出
$$
 \mathcal P(\kappa)\cap W\subseteq
 \mathcal P(\kappa)\cap \operatorname{Ult}(W,G).
 \tag{4.1}
$$
还要取得该页所用的**片段编码结论**。将 $a\setminus(\kappa+1)$ 按递增序重标为有限个额外记号，$G$ 在 $W$ 中有一份 $\kappa$ 子集码。[片段码篇 §§2–5](MS_FRAGMENT_CODE.md) 给出本次推导，从树的一致性、度数下界和贴近性回拉 $\Sigma_1$ 关系。尤其允许 $\eta>0$。不能依赖 MSS 3.11 的 Claim 3 来强迫 $\eta=0$，因为 [Mitchell–Schimmerling 2019 年稿第 10 页脚注 4](https://www.math.cmu.edu/~eschimme/Measurables-in-K.pdf#page=10) 已指出那一步的缺口。下一节独立证明从这张代码如何真正数出矛盾。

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
* **最小坏模型。** MS Facts 3.2.1–2 分别要求替换为最短坏初段后仍能作下一轮、且不能无限进行这种迭代再截断。[集合型直接比较](MS_DIRECT_COMPARISON.md)尝试整个省掉这一段。高度型可只重选固定后继的完整初段，[终止篇](MS_TERMINATION.md)给出低坐标像上界和构造阶段的两种下降。每轮重选后怎样再用原备用根，见[来源篇 §5](MS_JOINT_SOURCES.md)。原文将这些事实追溯至 [Steel，The Core Model Iterability Problem，第 9 章](https://doi.org/10.1017/9781316716892.010) 的方法。[Schimmerling 的 Toolbox，第 52、55 页](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=52) 说明普通来源的 phalanx 怎样复制到背景构造，还特意指出存在修正模型时要用广义版本。单个模型上的可迭代性并非这些事实的证明。

**重建时先读[归纳和比较的次序](MS_ORDER.md)。** 对严格早于首次失败的坐标，先用各自已有的上方两根策略，经过[共同来源](MS_JOINT_SOURCES.md)与[放大](MS_ENLARGEMENT.md)，得到中间商的比较。再把比较的结果用于首次失败处。对于已经给出一棵树的情形，[回溯](MS_RESURRECTION.md)处理两次调用的共同段，[单步改选](MS_CHANG_TRACE.md)处理一条边，[递推](MS_SURVIVAL.md)处理一整轮和重启，[多根分支](MS_MULTI_BRANCH.md)处理极限时要保留什么。最后用次序篇 §§5–6 区分集合型与高度型，核实 MS 2.6 的坏性传递。

这给出了到 §2 所需反证的候选推导。未独立消去的输入包括 JS 高处的鲁棒构造、MS 索引下活动行的认证和带次数的凝聚，以及稳定比较的长度与厚集传输。正式对外引用一般弱覆盖时仍应引用 [JS Theorem 1.1(5)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=2)。
