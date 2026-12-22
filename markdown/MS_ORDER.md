# 去掉可数闭包的依赖顺序

这一篇把[局部弱覆盖](MS_LOCAL_COVERING.md)第 6 节拆开的论证重新接起来。简称 [MS](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf) 和 [MSS](https://arxiv.org/pdf/math/9702207) 同前。讨论已经发生最早失败的两个壳 $i<j$。在 $i,j$ 各自的失败坐标，均只知道 (1)、(3)–(6)。在**严格较早**的坐标，可以使用 (2)。采用 [JS 第 24–30 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=24) 的低基数顺序。下文说明每一步要从哪个已有位置取数据。

## 1　较早的修正位置相同

记 $\sigma=\pi_j^{-1}\pi_i$。取链时已让 $X_i$ 和构造它的初段属于 $X_j$，且 $j$ 超过 $N_i$ 的序数高度。对足够高的正则 $H_\Theta$ 作这一步，可使 $N_i,\pi_i$ 本身都是壳中的集合对象。$N_i$ 在 $N_j$ 里有长度小于 $j$ 的枚举。因而 $\pi_j$ 在它及其各元素上固定，且
$$
 \pi_j^{-1}(\pi_i)=\sigma,\qquad \sigma\in N_j .
$$
若改用秩初段，只取所需的有界限制。于是任一有关的 $u\in\operatorname{Ord}\cap N_i$ 满足
$$
 \pi_j(\sup\sigma[u])=\sup\pi_i[u],\qquad
 \sup\sigma[u]<\sigma(u)\ \Longleftrightarrow\
 \sup\pi_i[u]<\pi_i(u).
 \tag{1.1}
$$
左式在 $N_j$ 中对**整张函数**取值域的并再用初等性。即便 $\sup\sigma[u]$ 是 $\pi_j$ 的不连续点，等式也成立。

对 $\beta<\alpha_i$，记 $d_0=\kappa_\beta^i$，$\gamma=\sigma(\beta)<\alpha_j$，$d=\sigma(d_0)=\kappa_\gamma^j$，$b=\sup\sigma[\lambda_\beta^i]$，$L=\lambda_\gamma^j$。这些低序数的对应来自在平稳集上固定了像坐标及共同低段。于是
$$
 d<b\le L,\qquad \pi_j(d)=\pi_i(d_0),\qquad
 \pi_j(b)=\Lambda_\beta^i\le\pi_j(L).
$$
原根 $P_\beta^i$ 需要修正，恰在它是第零次第一、二型、活动临界点 $u<d_0$ 且相应提升在 $(u^+)^{P_\beta^i}$ 不连续的情况，见[活动域篇 §3](MS_ACTIVE_DOMAIN.md)对 MSS 2.5.1–2 的测试域计算。两张图在被测低段上的作用可由[导出长商式 (3.2)](MS_DERIVED_LOW.md)识别。由式 (1.1) $\sigma$ 与 $\pi_i$ 选到**完全相同**的修正位置。这个事实比只知道复合图相等强，后者本身不保证每一层都不连续。

## 2　先定义关系码，再判定它是哪一只模型

下方 $Q_\xi$ 先由[来源篇 §§2–3](MS_JOINT_SOURCES.md)沿严格较早的临界点构造。上方先直接用 $Q_\xi$ 的长超幂作关系码，坏性包括商本身不良基。对较早的 $\beta$，记
$$
 S=\operatorname{Ult}(Q_\beta^i,\sigma,d_0),\qquad
 S_\beta^i=\operatorname{Ult}(Q_\beta^i,\pi_i,d_0).
$$
第二个商已良基且 (2) 已成立。第一个商到第二个商有图
$$
 [a,f]_\sigma\longmapsto [\pi_j[a],f]_{\pi_i}.
 \tag{2.1}
$$
逐张低表用 $\pi_j\sigma=\pi_i$ 检验即可。故 $S$ 良基。同理对较早的原始列 $R_\beta^{i,j}$，只须把其底关系送进 $R_\beta^i$ 的被动段，不能先要求每个 $R$ 都是完整前鼠。

### 2.1　修正与长超幂交换的有界计算

以 $\xi$ 代表两种提升中的任一种。考虑一次下方修正 $u:Q_\gamma\to Q_\beta$，临界点为 $e<d_0$，所用行是 $P_\beta$ 的末行。下标在此小节指同一条修正链。记 $\chi_t:Q_t\to S_t$ 为相应的长超幂图，$t=\gamma,\beta$。设 $\theta=\operatorname{Ord}(P_\beta)$。由 MSS 3.6–7，$P_\beta^-$ 是 $Q_\beta$ 在后继基数 $\theta$ 的被动段，$d_0<\theta<\rho_n(Q_\beta)$。则
$$
 R_\beta^- = S_\beta\parallel\chi_\beta(\theta).
$$
因为落在右边的代表可以逐点改为取值在 $J_\theta$ 的代表。若本来是正次数项，它在输入集合与 $J_\theta$ 的积上的图可用第 $n$ 级理论截取，因为 $\theta<\rho_n$。函数的所有值的出现层号一致有界于 $\theta$，于是整张函数图在 $J_\theta$ 内。这也说明右侧良基就足够给出左侧底关系良基。高度型用分离、替代作同一计算。

在 $S_\gamma$ 上作图
$$
 J([a,f])=\chi_\beta(u(f))(a),\qquad a\subseteq\xi(e)\text{ 有限}.
$$
对低测试 $X$ 使用 $u(X)\cap[e]^m=X$，故图有定义并满足 $J\chi_\gamma=\chi_\beta u$。其临界点是 $\xi(e)$，且 $J(\xi(e))\ge\chi_\beta(\theta)$。检验由它导出的末片段时，对 $Y\subseteq[\xi(e)]^m$ 先在 $S_\gamma$ 取一个以 $e$ 的小子集为值的代表，再把欲测的有限支撑表示成取值在某个 $\delta<\theta$ 的代表。后一项用 $\chi_\beta$ 在 $\theta$ 连续。合并支撑后，所查的是原行在小子集 $X$ 上的截面
$$
 u(X)\cap[\delta]^m .
$$
该截面在 $P_\beta^-$ 内，故其低表像恰是 $R_\beta$ 上的片段测试。由此 $J$ 在 $\chi_\beta(\theta)$ 以前导出的扩张子正是 $F^{R_\beta}$。其超幂到 $S_\beta$ 的因子图满射，因为 $Q_\beta$ 已由 $u$ 的像和 $\theta$ 以下支撑生成，$\chi_\beta[\theta]$ 与 $\xi(d_0)$ 以下支撑都在 $\chi_\beta(\theta)$ 以下。项代入和有限投影的细节同[还原篇 §§5–6](MS_SET_PULLBACK.md)。

这给出由良基直接商到 MSS 修正定义的方向。反过来，若先有良基的修正列，按 [MSS 3.13 的 Claim](https://arxiv.org/pdf/math/9702207#page=37) 复制这条有限链，得到从直接商到修正模型的自然因子图，像含低坐标和生成参数。按[有限修正篇 §3](MS_REPAIR_BOUNDS.md)保留低坐标和一份生成参数，用项代入取满。高度型直接对任意像参数作同一计算。因而直接商本身不良基的情形不能被一个良基的修正列遗漏。

### 2.2　中间商再提升一次

$S$ 和 $W_j$ 在 $b$ 以下一致。给式 (2.1) 的像加入 $\pi_i(d_0)$ 以下全部支撑，再作一次项求值，得到整个 $S_\beta^i$。具体地，$S$ 的任一项参数来自一次 $\sigma$ 代表，送到上方时用 $\pi_j$ 的支撑像，再并入新输入即可。反过来 $\chi_\beta^i$ 的像已在式 (2.1) 的像内。两次计算的等号和隶属仍按式 (1.1) 的函数复合与低截面检验。因此可以用 $\pi_j$ 在共同低段上读这个起始根，同时用 $\pi_j$ 提升各个较早的 $P_\delta^j$。

## 3　为何可以比较中间商

为获得 MS 2.10 的 $N_\beta$，要先使
$$
 ((\vec P_j\!\upharpoonright\gamma,S),\vec\lambda_j\!\upharpoonright\gamma)
 \tag{3.1}
$$
可迭代。按下面的顺序自上而下取得策略。

1. 对 $\delta<\gamma$，用已知的 $(2)^j_\delta$。对最后一根用 $(2)^i_\beta$。各自将两根系统与 $W$ 比较，按 MSS 3.9 取得进入 $W$ 的迭代模型初段的图，比较使用的长度分别至少为 $\Lambda_\delta^j$ 和 $\Lambda_\beta^i$。这里只用稳定普遍性和末分支方向，不用 MSS 3.11 Claim 3 的“首个节点”说法。低界相容是因为
$$
 \Lambda_\delta^j\le\pi_j(d)=\pi_i(d_0)<\Lambda_\beta^i .
$$
2. 以[来源篇 §4](MS_JOINT_SOURCES.md) 在同一个 $W$ 上记录这些不同延续。若最后一根也来自延续，将其它记录先做好，再运行最后的延续。所有旧界都不高于 $\pi_i(d_0)$，它是这条延续中保留的基数。此时对最后的段回溯，只需固定这个基数以下各点。将各根按[放大篇 §1](MS_ENLARGEMENT.md) 送入这些来源，即可处理以 $\vec S_j\!\upharpoonright\gamma$ 为备用、以 $S_\beta^i$ 结束的特殊树。
3. 按[放大篇 §§2–4](MS_ENLARGEMENT.md)把相应的 $\vec R_j$ 特殊树送到上一步。最后一根不变。再用 §2.2 及每个较早坐标的长超幂图把 (3.1) 的树复制到这些特殊树。由此得到所需的可迭代性。

这三步均未使用 $(2)^j_{\alpha_j}$，也还没有用 $N_\beta$。与 (3.1) 比较的另一列以 $P_\gamma^j$ 收尾，直接来自原树的普通记录，不需中间商。

## 4　触发修正的比较分支往哪边走

设 (3.1) 和普通列的比较末端为 $D_S,D_P$。它们在 $b$ 以下从一开始就相同，$S$ 一侧始终以 $b$ 为 $d$ 的后继。需要 $S$ 一侧保留末根并且 $D_S\unlhd D_P$。只在这点确定以后才令 $N_\beta=D_S$，取该侧的无下降图。

**当 $b<L$。** 若普通列保留了最后根，$D_P$ 含 $P_\gamma^j$ 原有的全部 $d$ 子集，因为沿它的图逐点固定 $d$ 以下。特别是 $D_P$ 有一个编码 $b$ 的 $d$ 上良序，$D_S$ 没有，故不可能 $D_P\unlhd D_S$。若普通列没有保留最后根，按[高度型篇 §2](MS_WEASEL_COMPARISON.md) 的三类来源，不能是真初段。该分类在两侧都未保留最后根时还排除相等。因此必有 $D_S\unlhd D_P$ 且 $S$ 一侧保留最后根。

**当 $b=L$。** 两侧在 $d$ 的后继上相同。普通一侧无论真下降、回备用根，还是从 $P_\gamma^j$ 本身出发，都不能成为另一侧的真初段，用[直接比较篇 §2](MS_DIRECT_COMPARISON.md) 的不健全性、低投射和高度三种计算。若 $S$ 一侧也未保留最后根，就只能相等。两边都来自备用根或下降点时已经排除。若普通一边从其最后根出发，仍可用直接比较篇 §§3–6 的同界相容性或不同界的对角化，因为此时参与辨认的根全是普通 $P$ 列的根。

这里没有对所有较早的 $\beta$ 预先压平顶端类型，故须补查同后继时自然长度正好为 $d$ 的例外。这样的第一条回跳边只能索引在 $L$，且必须来自第一型顶端。对严格较早的原根 $P_\gamma^j$ 不会发生。若它在高度 $L$ 是第一型活动段，取定义它的位置 $\eta_j(\gamma)$。最终树与 $W_j$ 一致到并包括 $L$ 处的行，而 $W_j$ 在该基数处无行。若此位置已是末节点，直接矛盾。否则该处用行的长度至少为 $L$，因为它有不低于 $d$ 的生成元，且其长度是末模型的基数。若大于 $L$，$L$ 的行将一直保留。若等于 $L$，第一型的自然长度只有 $d$，不符合 $\eta_j(\gamma)$ 的选法。这个论证同样适用于 $P_\beta^i$。对 $S$，修正过的根严格高于原被动段，未修正的商保持类型，若下方后继是内部元素则上方也是。故这个第一型例外同样不会从 $S$ 出现。这里用到 $\beta<\alpha_i$ 和 $\gamma<\alpha_j$ 两个严格不等式。

**保留所得的次数图。** 在 $b=L$ 与 $b<L$ 两种情形都保留 $S\to D_S$，不要求 $D_S=S$。若将来要从 $S$ 回跳，按[保留比较图篇式 (3)](MS_GUARDED_SOURCE.md)取实际 $S$ 的函数作代表，目标处只在原 $d$ 上取值。若产生末段的第一行只认证到 $d$，用[按需取坐标](MS_DELAYED_COORDINATES.md)传递这一组测试。

由此得到所需的 $N_\beta$ 和图。把普通列一侧重排为原树到 $\eta_j(\gamma)$ 的延续，首次低回跳按各 $P_\delta^j$ 的最大作用段定位，后续按同一前驱界重编号。这就是 MS 2.10 所用的 $V_\beta$。实际上[来源篇](MS_JOINT_SOURCES.md)可以直接在未重排的列上生成所需记录。

## 5　再进入首次失败处

1. MS 2.8 的 $Q_i$ 与备用列由来源篇 §§2–3 准备。对 $Q^*$，先取 §4 全部严格较早的 $N_\beta$。沿 $T^j$ 储存各条延续，启用 $Q_j$ 得 MS 2.11.1 的目标列。对回到第 $\beta$ 根的临界点，只会出现 $\sigma(\kappa_\beta^i)$。先把底下的树按 $\sigma$ 的原始商复制，再放大到修正列，最后用 $S_\beta^{i,j}\to N_\beta$ 的图。这给 MS 2.11 所需的可迭代性。若普通供体多测了一些集合，按放大篇 §5 只求末投射界。
2. **集合型。** 先由[两个共尾度](MS_REPAIR_BOUNDS.md)排除需修正的首次失败，再由[共尾后还原](MS_SET_PULLBACK.md)与[直接比较](MS_DIRECT_COMPARISON.md)对真正的普通根给出同根矛盾。这条候选路线到此结束。
3. **高度型。** 按[高度型比较](MS_WEASEL_COMPARISON.md)只重选完整的坏段，[终止篇](MS_TERMINATION.md)给出两坐标下降。[来源篇 §§6–7](MS_JOINT_SOURCES.md)分别处理最后复制的两种延续和反复重启的普通根。$C\to Q_j$ 的图 $s$ 把 $k$ 送到 $\kappa_j$，把 $a=(k^+)^C$ 送到 $\lambda_j$，在 $J_a$ 上等于 $\sigma$。若 $a<\lambda_i$，则 $s(a)\ne\sigma(a)$。在[最后复制篇](MS_LAST_COPY.md)只把 $s(a)$ 用作界，低处各张测试表才用 $\sigma$ 求像。

## 6　为什么在壳里选出的坏模型也对 $j$ 坏

在以上两种用法中可把 [MS 2.6](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=8) 的绝对性步骤缩到可数反例。设 $M\in X_j$ 且 $M$ 是 $\infty$-坏的。集合型只在已经得到 $Q_i=Q^*$ 时取 $M=Q_i$。高度型只取[完整重选](MS_WEASEL_COMPARISON.md)中的 $M$。记
$$
 \bar M=\pi_j^{-1}M,\qquad
 U^-=\operatorname{Ult}(\bar M,\sigma,k),\qquad
 U=\operatorname{Ult}(M,\sigma,k).
$$
$U^-$ 先在 $N_j$ 内用关系码计算。单个函数或项的合法性以及低表的真假，对所给集合结构绝对。由式 (1.1) 它在 $\pi_j$ 下的像就是上方关于 $\pi_i$ 的商。考虑图
$$
 u([a,f])=[a,\pi_j(f)] .
$$
这里 $\pi_j(f)$ 只搬函数或项的参数，不搬支撑。所有在 $k$ 的有限幂上的点态表都在 $\pi_j$ 的固定域内，因为 $k<j$。故该图保存并反映原子关系。若 $U^-$ 在 $N_j$ 中有下降列，列也在背景中下降，立即得到 $U$ 不良基。

否则反设 $U$ 良基且 $(W_j,U,\kappa_j)$ 可迭代。高度型用完整的点态 Łoś 计算即可知 $u$ 完全初等。集合型可利用更强的方块。[还原篇式 (5)–(6)](MS_SET_PULLBACK.md) 已给出 $U=Q_j$ 和 $S_i\simeq S_j$，在这个同构下
$$
 \chi_j u=\pi_j\!\upharpoonright U^- .
$$
在常值代表上逐点成立。在 $a\subset\kappa_j$ 的支撑上两边都取 $\pi_j[a]$，因此一般代表也成立。若上方商本身不良基，$N_j$ 早已由初等性得到下降列。现在 $\chi_j$ 是 $n$-嵌入，右图完全初等，故 $u$ 是双向 $r\Sigma_{n+1}$ 初等。第三型时右图在自然长度处取等，而 $\widehat\chi_j$ 不送低，故 $\widehat u$ 不会送高。此处直接使用相同上方目标，避免从弱嵌入的名称猜测保真范围。

最后，按[可数分支篇](MS_BRANCH_ABSOLUTENESS.md)在上方取无策略的真实可数反例，包含两张进入目标根的初等图和足够的低段同步。将其存在性经 $\pi_j$ 反射，得到进入 $W_j,U^-$ 的可数见证。该树及其两个可数起始模型被 $\pi_j$ 逐点固定，故坏性在外部仍成立，见[真例表 §5](MS_POSITIVE_DIAGRAM.md)。第二张图后接 $u$，投影保证 $u$ 固定 $\kappa_j$ 以下各点，且常值代表把 $\kappa_j$ 送到 $\kappa_j$。用[两根复制](MS_TWO_ROOTS.md)即与反设冲突。此处只需同步界点及其以下。若最后进入的是完整根，使用完整一阶移位。由此得到所需的 $j$-坏性。

**独立性边界。** 本篇是上述局部推导的组合。高处构造、堆栈与比较的入口见[两次覆盖的顺序](MS_COVER_ROUTE.md)。这里仍须用普通树的带次数初段计算、MSS 的活动修正分解和原树重排，以及 Jensen 关于反射背景和 Chang 层的定理。尤其是带次数的 MS 背景回溯及终点凝聚所要求的精细结构，不能仅凭 Jensen 索引下的同名结论替换。
