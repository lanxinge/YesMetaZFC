# 去掉可数闭包时，怎样把一个坏反例拉回较早的壳

接[局部弱覆盖 §6](MS_LOCAL_COVERING.md)。本文处理 [Mitchell–Schimmerling 1995，下称 MS，第 599–602 页](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=5) 中的回拉。这里把选壳、低表、上方超幂尚未良基的情况和高度 $\Omega$ 的情况分开。特别在高度 $\Omega$ 情形，只使用集合上的分离、替代和小图编码，不要求源模型没有最大基数。末节列出有界时用可数图代替凝聚的尝试和仍需展开的联合迭代。

## 1　大小不同的两次坍塌

沿用 [方阵篇 §4.4](MS_SQUARE.md) 的连续链 $X_\ell$，$\pi_\ell:N_\ell\simeq X_\ell$，$W_\ell=\pi_\ell^{-1}W$。取平稳多的首次失败下标，已将对应序数的像及投射次数压成常值。这里 $\kappa_j,\lambda_j$ 是首次失败处的两个**下方基数**，一般不等于总体要研究的奇异基数及其后继。设
$$
 \pi_i(\kappa_i)=\pi_j(\kappa_j)=\zeta,\qquad
 \pi_i(\lambda_i)=\pi_j(\lambda_j),\qquad
 \Lambda_j=\sup\pi_j[\lambda_j].
$$
$Q_j$ 为下方修正模型，$S_j=\operatorname{Ult}(Q_j,\pi_j,\kappa_j)$。$Q_j$ 与 $W_j$ 在 $\lambda_j$ 以下一致，$\lambda_j$ 是 $Q_j$ 的 $\kappa_j$ 后继，允许在约化时恰好成为约化结构的序数高度。具体超幂次数按 [MSS §2.5](https://arxiv.org/pdf/math/9702207#page=18) 和 MS Notation 1.3 取。已知 $(W_j,Q_j,\kappa_j)$ 可迭代，$(W,S_j,\zeta)$ 有坏反例。若 $S_j$ 不良基，反例直接取商上下降列。

先取 $j$ 是该平稳集的自身极限点，$\operatorname{cf}j>\omega$。在足够大的集合结构中取可数 $Y\prec H_\Theta$，包含坏反例、$\pi_j$、$Q_j$、$W$、$S_j$、低段图和所用结构的满足关系。这里 $S_j$ 若不良基就取未坍塌的关系码。再取同一平稳集中的 $i<j$，使 $Y\cap X_j\subseteq X_i$。令 $\sigma=\pi_j^{-1}\pi_i$。于是
$$
 \sigma(\kappa_i)=\kappa_j,\quad
 \sigma(\lambda_i)=\lambda_j,\qquad
 Y\cap N_j\subseteq\operatorname{ran}\sigma .
 \tag{1.1}
$$
最后一个包含的证明很短。若 $x\in Y\cap N_j$，因 $\pi_j\in Y$，有 $\pi_j(x)\in Y\cap X_j\subseteq X_i$。取其在 $N_i$ 中的原像即可。没有要求 $Y$ 包含后来才选的 $i$ 或 $\sigma$。

尤其，记 $L_j=|W_j\!\upharpoonright\lambda_j|$，则
$$
 T\in Y\cap L_j\quad\Longrightarrow\quad
 T=\sigma(T_0)\quad\text{对某个 }T_0\in L_i .
 \tag{1.2}
$$
这是**整张关系图**的原像。之后可在任意 $a\in\kappa_i^{<\omega}$ 上取值，不要求 $\sigma(a)\in Y$。

## 2　集合型时界住所有坏参数

设 $Q_j$ 为集合型，$n$ 满足 $\rho_{n+1}(Q_j)\le\kappa_j<\rho_n(Q_j)$。在可顺从的第 $n$ 编码结构 $P$ 中工作。用到的精细结构事实如下。

* $L_j\subseteq |P|\subseteq |Q_j|$，$|P|$ 中的 $\kappa_j$ 子集都已在 $L_j$。由[修正界篇式 (3)](MS_REPAIR_BOUNDS.md)及有限降阶，$P$ 可由 $\kappa_j$ 以下序数与有限参数通过一级 Skolem 函数生成。令 $h:\kappa_j\rightharpoonup |P|$ 为其一张规范偏满射。$\kappa_j$ 以下的低标准参数并入输入。
* $Q_j$ 中的每个元素有在 $P$ 中的有限名字。第 $n$ 次超幂允许的代表函数在输入处的成功、等值和成员比较，可在 $P$ 上用标准码读出。对第零次直接读函数图。对正次数用 $n$ 层的名称消去，每一步把参数的 Skolem 图与下一层待查公式合并成同一次标准码判定。参照 [Zeman，§1.3，第 9–11 页](https://doi.org/10.1515/9783110857818) 与[有限降阶](MS_FIRST_COLLAPSE.md)。对变动的公式编号要用统一的该级 Skolem 图，不能把分别存在的可数多张图直接收为一个层内对象。
* 在 $P$ 内不存在从 $\kappa_j$ 的一部分到 $\lambda_j$ 的无界函数。若 $\lambda_j$ 是高度，则由值域的并直接得出。若是内部后继，则由[小满射的统一枚举](MS_APPROACHABILITY.md)得出。

对每个 $p\in|P|$，把 $h$ 限制到最小成功包不晚于 $p$ 的计算，记为 $h_p$。由有界核对，$h_p\in |P|$。置
$$
 c(p)=\sup\{y+1:y\in\operatorname{ran}h_p,\ y<\lambda_j\}.
$$
当 $\lambda_j$ 是高度时，只用序数测试筛选 $y$。$c(p)<\lambda_j$，随 $p$ 在规范序中非降并共尾于 $\lambda_j$。$h$ 的参数和规范选择均放在 $Y$ 中。

**引理 2.1。** 以下两个要求等价。

1. $Y\cap\lambda_j$ 在 $\lambda_j$ 中有界。
2. 有一个 $p\in|P|$，$Y\cap |P|\subseteq\operatorname{ran}h_p$。

若 1 成立，取 $p$ 使 $c(p)>\sup(Y\cap\lambda_j)$。任何 $w\in Y\cap |P|$ 满足 $c(w)\in Y\cap\lambda_j$，故 $w$ 严格早于 $p$。对每个 $y\in Y\cap |P|$，在 $Y$ 中取一个产出 $y$ 的输入和它的最小成功包，该包也早于 $p$，故 $y\in\operatorname{ran}h_p$。反向直接用 $c(p)$。这里 $p$ 无须在 $Y$ 中。$\square$

同样有
$$
 \sup(Y\cap\Lambda_j)=\Lambda_j
 \quad\Longleftrightarrow\quad
 \sup(Y\cap\lambda_j)=\lambda_j .
 \tag{2.3}
$$
向右时，在 $Y$ 中对任给的 $\xi\in Y\cap\Lambda_j$ 找 $\pi_j(u)>\xi$、$u<\lambda_j$。向左时直接取 $\pi_j$ 的逐点像。此处用 $\lambda_j$ 为极限和 $\pi_j$ 严增。

## 3　商本身不良基时不需要先对商用凝聚

**引理 3.1。** 在 §2 的集合型情形，若 $S_j$ 的坏反例是一条隶属下降列，则 $Y\cap\Lambda_j$ 共尾于 $\Lambda_j$。

**证明。** 反设有界。由式 (2.3) 和引理 2.1，取一份 $h_p$ 的值域包含 $Y$ 中的全部名字参数。下降列的每行代表 $[a_l,f_l]$ 都可在 $Y$ 中选取，因为下降列在 $Y$ 中，且所有自然数在 $Y$ 中。每个 $f_l$ 的名字和所用的固定次数程序码也可在 $Y$ 中取到。

先在源中造**一张**关系表。以 $v<\kappa_j$ 指定 $h_p(v)$，用它读出代表函数的名字、元数和代码。无效名字直接略去。把这样的 $v$ 和实际有限输入 $u\in[\kappa_j]^{<\omega}$ 配对，定义
$$
 (v',u')\,R\,(v,u)
 \quad\Longleftrightarrow\quad
 f_{h_p(v')}(u')\in f_{h_p(v)}(u)
 \tag{3.1}
$$
并要求两边合法有值。式中 $f_{h_p(v)}$ 指解码后的源函数，写不出名字的位置不参与关系。第零次用 $h_p$ 中的实际函数作有界求值。正次数先在有界名字域上取固定次数的比较码的迹，再在 $h_p$ 和有限元输入表上拉回。归并的参数仍由 $h_p$ 和低输入集合一次界住。由可顺从性，这张表在 $|P|$ 中。用一份 $L_j$ 的配对表把它编成 $\kappa_j$ 子集，故 $R\in L_j\subseteq N_j$。

$R$ 在背景里良基，因为一次 $R$ 下降就是相应实际求值的隶属下降。因此传递的 $N_j$ 也认为 $R$ 良基。由 $\pi_j$ 初等性，$\pi_j(R)$ 良基。此处原来的反射高度要能容纳低码关系的全部子集，对所用的低序数域，$V_{\Omega+\omega}$ 已足够。

取 $v_l<\kappa_j$ 给出第 $l$ 行的名字。对固定 $v_{l+1},v_l$，式 (3.1) 的截面就是这两行的成员比较表。超幂的读法是在 $\pi_j$ 像的截面上代入 $a_{l+1},a_l$。若使用长扩张子的较小空间，先把截面限到相应空间，或将代表补成共同的 $\kappa_j$ 输入。故
$$
 (\pi_j(v_{l+1}),a_{l+1})\ \pi_j(R)\
       (\pi_j(v_l),a_l).
$$
矛盾。$\square$

这里没有假设 $\pi_j$ 固定支撑，也没有把 $\langle v_l:l<\omega\rangle$ 当作 $N_j$ 的一个成员。对已良基但有坏迭代树的 $S_j$，这一论证只保证没有直接的隶属下降。原文用 MS Claim 2.1.1 的凝聚和复制，将可数坏树移入 $W$ 的真初段。另一条路线见[可数反例的低表表示](MS_POSITIVE_DIAGRAM.md)。

**一个后果。** 在两种坏性都已给出共尾性的情况下，由式 (1.1) 得
$$
 \sup\sigma[\lambda_i]=\lambda_j .
$$
实际用的是 $Y\cap\lambda_j\subseteq\sigma[\lambda_i]$。又 $Y\cap |P|$ 在规范序中共尾。否则有一个 $p$ 界住全部 $Y$ 中的成功包，再次由引理 2.1 得矛盾。因此在压缩高一级计算时，可逐次从 $Y$ 取足够大的见证界。这解释了原文为何在集合型中要先证连续性。

## 4　小壳不会增加低序数

下面在两种情形分别展示低部。记 $a=\sigma[\kappa_i]\subseteq\kappa_j$。

**集合型。** 在 §2 的 $P$ 中取 $H=\operatorname{Hull}_1^P(a\cup(Y\cap |P|))$。对任一固定的有限一级计算，输入取自 $a$，参数取自 $Y\cap |P|$。若它给出一个 $z<\kappa_j$，将这一次成功所需的有限个见证包界在一个取自 $Y\cap|P|$ 的规范序初段内。这可由 §3 末段的共尾性做到。把各步真见证和中间结果包到同一个有界计算中，得到一张从 $\kappa_j$ 的有限幂到 $\kappa_j$ 的部分图 $T$。只在成功行定义，因此无须把全模型中的失败性当作有界性质。壳由偏 Skolem 函数闭合，只用成功项及常数。该图按 $Y$ 中的界和固定公式从 $P$ 唯一算出，故在 $Y$ 中。又因它在 $|P|$ 中且能编为一个低子集，得 $T\in Y\cap L_j$。

**高度 $\Omega$ 的情形。** 取 $H=\operatorname{Hull}^{Q_j}_\omega(a\cup(Y\cap Q_j))$，用充分展开语言中的规范一阶 Skolem 函数。这里 $Q_j$ 是高度 $\Omega$ 的 weasel。对固定公式，连同有限参数和全部低输入，构造输出小于 $\kappa_j$ 的部分图 $T$。这次不需要 $Y\cap\lambda_j$ 共尾。

为说明 $T\in Q_j$，在 $V$ 中取一个真初段 $J_\gamma^{Q_j}\prec Q_j$ 含这些参数和 $\kappa_j$。这样的点共尾，因为 $\Omega$ 正则，每个真初段大小严格小于 $\Omega$。对可数多个公式和一个初段求见证上界，再取闭点即可。只取本题所需的有限公式及其子式也足够。于是 $T$ 可在 $Q_j$ 中通过对这个集合结构的相对化与分离得到。其定义本身只用给定公式、$Q_j$ 和 $Y$ 中的参数，故 $T$ 也在 $Y$ 中。由低图编码得 $T\in L_j$。反射点 $\gamma$ 不必在 $Y$ 中。相同证明给出 $Q_j$ 对集合上的分离和替代，后者再用每个定义域大小小于正则 $\Omega$，将像的秩统一界住。

**共同结论。** 两种情形由 (1.2) 得 $T=\sigma(T_0)$。实际的输入是 $\sigma(\vec u)$，故 $z=\sigma(T_0(\vec u))$。反向包含由种子给出，因此
$$
 H\cap\kappa_j=\sigma[\kappa_i].
 \tag{4.1}
$$
进而 $H\cap L_j\subseteq\sigma[L_i]$。在集合型时，给 $x\in H\cap L_j$，先选 $Y\cap\lambda_j$ 中足够高的初段存放 $x$，其规范枚举 $e$ 以 $\kappa_j$ 为域且属于 $Y\cap L_j$。在 $H$ 中选 $e(u)=x$ 的 $u<\kappa_j$，用 (4.1) 和 (1.2) 即得。高度 $\Omega$ 时可能没有这样的早期初段。改把产生 $x$ 的同一固定项在所有低输入上求值，只保留输出属于 $L_j$ 的行。所得图有至多 $\kappa_j$ 个值，每个值在 $Q_j$ 中的遗传大小至多 $\kappa_j$。该模型有集合上的替代和良序选择，故图本身也在 $H_{\lambda_j}^{Q_j}=L_j$，同样用 (1.2)。

令 $\ell$ 是 $H\cap\lambda_j$ 在 $\sigma$ 下的逐点逆像。它是 $\lambda_i$ 的初段。确实，对其中的 $\xi$，在 $H$ 中按 $\sigma(\xi)$ 选取 $\kappa_j$ 到 $\sigma(\xi)$ 的规范满射。若 $\xi=0$ 则无需选择。满射在 $H\cap L_j$ 中，故有 $\sigma$ 原像。用 $a$ 中的每个低输入求值，就把全部 $\sigma[\xi]$ 放入 $H$。把枚举目标换成 $J_{\sigma(\xi)}$，同法得到
$$
 H\cap L_j=\sigma[\,|W_i\!\upharpoonright\ell|\,].
 \tag{4.2}
$$
这里还用层号在 $H$ 中共尾地覆盖其低元素，这可对每个低元素选择一个包含它的较早层。集合型时 $Y\cap\lambda_j$ 共尾，且 $Y\cap\lambda_j\subseteq H$，故 $\ell=\lambda_i$。高度 $\Omega$ 时只要求 $\ell\le\lambda_i$。

## 5　高度 $\Omega$ 的逆坍塌和两个因子图

取 $\sigma^*:Q^*\simeq H\prec Q_j$。式 (4.1)–(4.2) 及传递坍塌唯一性给出
$$
 \sigma^*(\kappa_i)=\kappa_j,\quad
 (\kappa_i^+)^{Q^*}=\ell\le\lambda_i,\quad
 Q^*\!\upharpoonright\ell=W_i\!\upharpoonright\ell,\quad
 \sigma^*\!\upharpoonright |Q^*\!\upharpoonright\ell|
   =\sigma\!\upharpoonright |Q^*\!\upharpoonright\ell|.
$$
这里 $\kappa_j,\lambda_j$ 都是 $Q_j$ 中的元素且在 $Y$ 中。$Q^*$ 大小至多 $\max(\aleph_0,|\kappa_i|)$，是集合型。它继承 $Q_j$ 的集合分离和替代。若 $Q_j$ 有最大基数，$Q^*$ 同样有最大基数。这与 [MS 2.2](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=6) 低段结论相容，但不能直接援引 MS 3.3 中使用完整 ZFC 的表述。

**下方图。** 对取自 $Q^*$ 的实际函数，在 $\kappa_i$ 上的比较表均在其 $\ell$ 以下，故由 $\sigma^*$ 和 $\sigma$ 读取相同。于是
$$
 [b,f]_{\sigma}\longmapsto\sigma^*(f)(b)
 \tag{5.1}
$$
把零次超幂送入 $Q_j$。等号和隶属由同一张低表检验。对任一固定公式，以层内分离给出其真值表，以规范最小见证和替代给出正点上的见证函数，故 (5.1) 对完整一阶语言保持真值。它的像包含 $\kappa_j$ 以下各点及 $\kappa_j$，前者用相应坐标投影，后者用常值。因此小超幂良基，坍塌后的因子图在 $\kappa_j+1$ 上恒等。这保证与 $W_j$ 上的恒等图在所需界处相容。将树复制到已知可迭代的 $(W_j,Q_j,\kappa_j)$ 后，得到 MS 2.5(c) 的下方可迭代性。

**上方图。** 由 $\pi_j\sigma=\pi_i$，有
$$
 [b,f]_{\pi_i}\longmapsto[b,\sigma^*(f)]_{\pi_j}.
 \tag{5.2}
$$
若 $T$ 是代表的实际比较表，右边读的是 $\pi_j(\sigma^*(T))=\pi_j(\sigma(T))=\pi_i(T)$。因此 (5.2) 在关系码层面已经良定义。其像包含 $Y$ 中的全部目标代表。对 $y\in Y\cap |S_j|$ 在 $Y$ 中选 $[b,g]$ 表示，$g\in Y\cap Q_j\subseteq H$，故 $g=\sigma^*(f)$。若商本身不良基，即可拉回可数下降列。若商良基而有坏树，取 $Y$ 的传递坍塌，将其第二分量经 (5.2) 在上述像上的逆送入较小超幂，第一分量仍用它进入 $W$ 的原图。在交换界下，(5.2) 逐点固定共同坐标。这给出 MS 2.3 复制坏树所需的图。

这两张图方向不同。式 (5.1) 把下方超幂送进 $Q_j$，式 (5.2) 让上方坏性拉回。后续须保持这种区别，不能从一次移位直接推出上下两种坏性相同。

## 6　接下去仍依赖哪些证明

* 集合型且 $S_j$ 良基时，[真例制表篇](MS_POSITIVE_DIAGRAM.md) 给出代替 MS Claim 2.1.1 中凝聚插入的候选论证。它从一份真实的可数坏树得到下方两张在后继以前同步的图。[首次可数化](MS_BRANCH_ABSOLUTENESS.md)和[跨根复制](MS_TWO_ROOTS.md)针对正则高度以内的正规单树展开了所用步骤。§3 专处理商本身不良基的分支。
* 对集合型的式 (4.2)，[共尾后还原篇](MS_SET_PULLBACK.md) 直接在第 $n+1$ 级壳中重复低值计算，再用较早的有界表生成每个序数名字。这样得出 $Q_j=\operatorname{Ult}_n(Q^*,\sigma,\kappa_i)$ 及上方的关系码同构。该篇 §§1、3 列出还需独立证明的壳定理、修正超幂与参数计算。
* 进入 [MS §2.10–3.4](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=8) 后，要将这两个方向的结果延伸到所有备用模型共同参加的迭代，并排除反复下降。§5 自身只给一对因子图。比较以后的两条候选路线分别见[集合型直接比较](MS_DIRECT_COMPARISON.md)和[高度型完整初段的重选](MS_WEASEL_COMPARISON.md)。后者处理最大基数的情形，另需[终止篇](MS_TERMINATION.md)中的联合实现。
