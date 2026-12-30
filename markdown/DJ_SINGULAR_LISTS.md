# 从 Dodd–Jensen 的局部结构直接作截止期列表

**要证明的较弱结论。** 假设没有含可测基数的真类内模型。令 $\lambda>\aleph_1$ 是奇异基数，$\theta=\lambda^+$。对每个极限 $\xi<\theta$ 构造至多 $\lambda$ 个短 club 的列表，使每个 $\gamma<\theta$、$\operatorname{cf}^V\gamma=\omega_1$ 都有一个序型至多 $\lambda$ 的 club，其在所有积点处的截面均在相应列表中。这是 MAD 论文引理 7.2 要求的全部内容。

本篇给出一条**新纸面路线**。它与[覆盖证明](DJ_COVERING.md)复用[有限项图](DJ_EM_DIAGRAM.md)，目标是从推论 1.5 的第一部分移除对 Jensen–Steel 和 Schimmerling–Zeman 的依赖。它没有证明宽度一的方阵，也没有把“无可测内模型”削弱到“无 Woodin 内模型”。后一假设下的原文路线见方阵篇。只要应用时可先读 §9，那里对第零级的情况改用按见证次序提前制表，省去 §3.1 的特殊闭壳和 §4 的底层有界性。

## 0　可单独检验的局部命题

**候选定理。** 在 ZFC 中，设 $\lambda$ 为不可数基数，$\theta=\lambda^+$。下列任一条件足以按本文给出 $\square_\lambda^*$。

* **有界谓词。** 有 $R\subseteq\lambda^2$，对每个 $0<\zeta<\theta$，$J_\theta[R]$ 含一张 $\lambda\to\zeta$ 的满射。
* **单测度层。** 对无界多个 $\lambda<\zeta<\theta$，有一份真实的可迭代单测度 Jensen 层，临界点严格高于 $\zeta$，载体中有一张 $\lambda\to\zeta$ 的满射。这里用 [`Dj_iterable_d`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureHistoryRecursion.lean) 的实际迭代，测度取载体迹。

第二项不要求同一个层适用于所有 $\zeta$。对更小的正序数，截断值域并把越界值改成 $0$ 即可。对每个 $\zeta$ 先由实际实例取得大小至多 $\lambda$ 的壳。只比较这些壳，故可以直接用 $\theta=\lambda^+$。若纯 $L$ 已正确计算后继，则用第一项。否则进入 §2.2。两项都不以覆盖定理、无可测假设或内模型方阵为前提。§1 只负责从本项目的反大基数假设取得这些实例。§§2–7 是局部论证。

**与已有结果比较。** [Koepke–Welch，On the strength of mutual stationarity，第 2–3 页](https://www.math.uni-bonn.de/people/koepke/Preprints/On_the_strength_of_mutual_stationarity.pdf#page=3) 明确把 Dodd–Jensen 核心模型中的全局方阵归于 Welch，且说明文中对该模型只给转移思路。[Welch 本人目录，第 3 页](https://people.maths.bris.ac.uk/~mapdw/cv-02-2018-abbrev.pdf#page=3) 列出的 1979 年牛津博士论文为 *Some Combinatorial Principles in the Core Model*。[Cummings–Friedman，第 2 页及文献 13](https://www.math.cmu.edu/users/jcumming/papers/james_sy_2008_revision_jun11.pdf#page=2) 另有记载。[Koepke–Welch，Global square and mutual stationarity，第 4 页及 §§2–3](https://www.math.uni-bonn.de/people/koepke/Preprints/Global_square_and_mutual_stationarity_at_the_aleph_n.pdf#page=4) 给出经奇异化结构、参数保持和凝聚作全局方阵的另一种方法。本篇未取得 Welch 学位论文全文，不能据这些记载断定证明方法相同或不同。可比较的具体环节是 §5 的首次共尾长度与 §6.2 的有限支撑类型计数。

**文献对照的独立推论。** 若已在某内模型取得相容的全局方阵 $\langle C_\alpha\rangle$，其奇异序数行有 $\operatorname{otp}C_\alpha<\alpha$，则在 $\lambda<\alpha<\lambda^+$ 的非零极限行可以按序数递归把序型压到 $\lambda$。记 $\tau_\alpha=\operatorname{otp}C_\alpha$，$e_\alpha$ 为递增枚举。若 $\tau_\alpha\le\lambda$，令 $D_\alpha=C_\alpha\setminus(\lambda+1)$。否则令 $D_\alpha=e_\alpha[D_{\tau_\alpha}]$。后一情形的索引严格下降，且是区间内的极限序数。每个 $D_\alpha$ 仍闭无界且严格位于 $\lambda$ 之上。若 $\xi$ 为积点，第一种情形直接截断；第二种情形写 $\xi=e_\alpha(\sigma)$，则 $\sigma\in\operatorname{acc}(D_{\tau_\alpha})$ 且 $\sigma>\lambda$。全局相容性给出 $\tau_\xi=\sigma$，由归纳 $D_{\tau_\alpha}\cap\sigma=D_\sigma$，故 $D_\alpha\cap\xi=D_\xi$。再补低行并沿正确的后继上推即可。该推论与后面的新构造互相独立，使用它还需把文献所指的核心模型与具体实现对应起来。

## 1　先把后继和共尾度算对

取 $K=K_{\rm DJ}$。只需覆盖式 (C) 在小于 $\lambda$ 的不可数正则大小处成立。[dj_regular_high_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringSuccessor.lean) 证明，若 $\alpha\ge\lambda$ 在 $K$ 中是正则基数，则 $\operatorname{cf}^V\alpha>\lambda$。事实上，共尾度正则，不能等于 $\lambda$。若它小于 $\lambda$，就在二者之间取一个不可数正则基数，用这个大小覆盖 $\alpha$ 的一条短共尾列，并把覆盖截到 $\alpha$。所得 $y\in K$ 在 $V$ 中大小小于 $\lambda$，故在 $K$ 中也小于 $\lambda$。它在 $K$ 中有界，与共尾性矛盾。

作用于 $\lambda$ 自身即得它在 $K$ 中仍奇异。再令 $\theta_0=(\lambda^+)^K$。由后继的正则性，$\operatorname{cf}^V\theta_0>\lambda$，故 $\theta_0\ge\theta$。反向不等式来自 $K$ 中的单射在 $V$ 中仍是单射。因此
$$
 (\lambda^+)^K=\theta.
 \tag{1.1}
$$
这两步已分别实现为 [dj_core_singular_l 和 dj_singular_successor_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringSuccessor.lean)。下文只使用式 (1.1)。每个 $0<\xi<\theta$ 都有 $K$ 中的满射 $\lambda\to\xi$，图属于 $H_\theta^K$。

先在一个 club $\Gamma\subseteq\theta$ 上处理 $\beta\in\Gamma$、$\operatorname{cf}^V\beta=\omega_1$。预先使 $\beta>\lambda+\omega$ 且 $\omega\cdot\beta=\beta$。以下还会对 $\Gamma$ 取有限次交。目标是给这些 $\beta$ 指定 $C_\beta$，并证明
$$
 \forall\xi<\theta\quad
 \bigl|\{C_\beta\cap\xi:\xi\in\operatorname{acc}(C_\beta)\}\bigr|\le\lambda .
 \tag{1.2}
$$
这里在 $V$ 中计数，$\xi$ 不必属于 $\Gamma$。

## 2　两种局部结构中的同一个分界

对每个这样的 $\beta$，找一个带谓词的 Jensen 层 $M$，具有以下三项性质。

1. $\beta$ 在 $M$ 中或恰好是其序数高度。每个 $0<\zeta<\beta$ 都有 $M$ 的成员作为 $\lambda\to\zeta$ 的满射。
2. $M$ 中没有定义域为 $\lambda$、值在 $\beta$ 中且无界的函数。有一族逐个存在的小满射未必能在这一层内统一收集，所以这里直接排除无界函数。
3. 在某个有限等级，$\lambda+1$ 的全体成员及有限参数经项求值能得到 $\beta$ 中无界的点。

### 2.1　有界谓词

若 $(\lambda^+)^L=\theta$，直接用纯 $J$ 层。若 $H_\theta^K$ 有小底集，由 [`predicate_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateSeed.lean) 的基数编号证明，可取 $R\subseteq i^2$，$i\le\lambda$，且 $H_\theta^K=J_\theta[R]$。这里特意使用 $K$ 中的基数代表，因式 (1.1)，该代表小于 $\theta$ 就至多为 $\lambda$。纯层情形取 $R=\varnothing$，用在 $L$ 内的同一基数层界，或直接在 $L$ 中用 [`ja_predicate_bound_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateBound.lean)。

对 $0<\zeta<\theta$ 预选一个含满射 $\lambda\to\zeta$ 的层号 $b_\zeta<\theta$。使 $\Gamma$ 闭于这张表，故 $J_\beta[R]$ 已含到每个较小非零序数的满射。在 $a\ge\beta$ 中取最小者，使 $J_a[R]$ 上有一个带有限参数的一阶可定义偏函数，从 $\lambda$ 的有限幂到 $\beta$，值域无界。这样的 $a<\theta$ 由预选的满射给出。置 $M=J_a[R]$。第三项由[有限选值层级](DJ_PREDICATE_LIFT.md)给出。

若 $M$ 内已有无界函数 $f$，取其首次出现的 $J_{c+1}[R]$。其值域在 $\beta$ 中无界，故 $\omega\cdot(c+1)\ge\beta$。由 $\beta$ 是左乘 $\omega$ 的极限不动点，得 $c\ge\beta$。图的每一对都属于 $J_c[R]$。宏后继名字消去使 $f$ 在 $J_c[R]$ 上可定义，违背 $a$ 最小。至此得到三项性质。

### 2.2　单测度共同层

还剩 $(\lambda^+)^L<\theta$ 且 [`dj_local_structure_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreLocalStructure.lean) 给出含 $H_\theta^K$ 的单测度可迭代层 $Y$，其临界点为 $\theta$。在 §0 的局部版本中逐个选取相应的 $Y_\zeta$ 即可。下面以 $\Theta$ 标记计算项表的正则点，直接取 $\Theta=\theta$。记 $F_\Theta$ 为背景中的 club 滤子。

考虑所有由 $\lambda+1$ 的全体成员与有限参数在其本级生成、临界界大于 $\lambda$ 的有限项图，简称本节的候选。对候选 $s$ 写 $d(s)$ 为根临界界，$b(s)$ 为在 $\Theta$ 处的宏层号。允许所有有限等级。因为每个根的大小至多 $\lambda$，$d(s)<\theta$。

**比较点。** 从每一份原始 $Y$ 只取它的零级迭代读法和一个小壳。由[有限项图 §2.2](DJ_EM_DIAGRAM.md)，限制图的各个长度直接嵌入原模型实际的相应迭代，所以这个步骤不要求 $|Y|<\Theta$。用 club 滤子读表时才要求根小于 $\Theta$，而这时根已经缩到大小至多 $\lambda$。所有待固定的 $\beta,\xi,\zeta$ 都严格低于 $\theta$，§6.2 加入尾列以前的壳也至多 $\lambda$ 大，所以实际的一个后继正则点就够。候选都是 $\eta=\lambda+\omega$ 的短图。由[有限项图式 (5.3)–(5.6)](DJ_EM_DIAGRAM.md)，低层号和低等级可以在这同一个正则点分别判断。

**计数事实。** 对任一实际出现的宏层号 $b$，满足 $b(s)\le b$ 的候选至多 $\lambda$ 个。确实，对每个在 $b$ 处出现的等级 $r$ 取一个代表，取它的 $\operatorname{Loc}_{\lambda+\omega}$。由[局部比较式 (5.2)](DJ_EM_DIAGRAM.md)，至少一个这样的集合已含所有严格较低的候选，同级同高的也全在相应集合中。每份大小至多 $\lambda$，取可数并仍至多 $\lambda$。这里不要求 $b<\theta$。

对每个 $\lambda<\zeta<\theta$，在 $Y$ 中取一张 $K$ 中的满射 $f_\zeta:\lambda\to\zeta$。用 $\lambda+1$、$\zeta$、$f_\zeta$ 和端点在 $Y$ 的零级项图里取壳。真实函数取值使 $\zeta$ 以下每一点都在壳中，坍塌后的界严格大于 $\zeta$，且 $f_\zeta$ 不变。得到候选 $t_\zeta$。其 $\Theta$ 阶段仍含 $f_\zeta$，因为迭代固定 $\lambda,\zeta$ 及其以下坐标，函数图的定义域没有增加。置
$$
 g(\zeta)=\sup\{d(s)+1:b(s)\le b(t_\zeta)\}<\theta .
$$
不等式用计数事实和 $\theta$ 正则。使 $\Gamma$ 闭于 $g$ 且其点超过 $(\lambda^+)^L$。

给定 $\beta$，在 $d(s)>\beta$ 的候选中选 $b(s)$ 最小的 $s$，同高时任选。存在性由 $t_\beta$ 给出。置 $M=P_\Theta^s=J_{b(s)}[F_\Theta]$。对 $\lambda<\zeta<\beta$ 有 $b(t_\zeta)<b(s)$，否则 $d(s)<g(\zeta)<\beta$。所以 $f_\zeta$ 全在 $M$ 的真初段中。到更小的正序数用恒等截断即可。根中 $\beta$ 以下的序数沿迭代逐点固定，故 $M$ 在 $s$ 的等级上满足第三项。

**必须再取一次对角交。** 对每个 $\lambda<\zeta<\theta$，$t_\zeta$ 的临界列在前 $\theta$ 步中连续共尾于 $\theta$。这是因为根大小至多 $\lambda$，$\theta$ 正则，任意 $j<\theta$ 的项集大小至多 $\lambda$。令 $D_\zeta$ 为这条列在 $\theta$ 中的非零极限点组成的 club。把 $\Gamma$ 缩小到它们的对角交，令每个 $\beta\in\Gamma$ 同时属于一切 $D_\zeta$，$\lambda<\zeta<\beta$。

于是 $P_\Theta^{t_\zeta}$ 中没有从 $\lambda$ 到 $\beta$ 的无界图。写 $\beta=d_\varrho^{t_\zeta}$，$\varrho$ 为极限。若 $f$ 是这样的图，在 $\varrho$ 以前选位置 $j$ 严格超过 $f$ 的有限支撑在该处以前的部分，并使 $d_j>\lambda$。若 $f(x)\ge d_j$，把位置 $j$ 换为任一更靠后的 $l<\varrho$，保留 $f$ 的支撑和 $\varrho$。输入 $x<\lambda$ 已在前段固定。由不可辨性，$f(x)\ge d_l$，这与 $f(x)<\beta$ 冲突。故同一个 $d_j$ 严格界住所有值。这也是[高层提升 §7.2](DJ_MOUSE_LIFT.md)中连续性的计算。

现在若 $f\in M$ 从 $\lambda$ 无界映入 $\beta$，取它首次出现的 $J_{c+1}[F_\Theta]$。由上一段，对**所有** $\lambda<\zeta<\beta$ 必有 $b(t_\zeta)\le c$，否则该层就已含 $f$。于是 $W=J_c[F_\Theta]$ 同时含有所有这些小满射。特别是 $c\ge b(t_{(\lambda^+)^L})>\Theta$，因为 $J_\Theta$ 是纯可构造层，不能有从 $\lambda$ 到 $(\lambda^+)^L$ 的满射。

宏后继名字消去及[谓词切取翻译](DJ_MOUSE_LIFT.md)将 $f$ 的图化为 $W$ 上的一个有限级测试。以 $\lambda+1$、$\beta$ 及定义参数在 $W$ 中取一个足够高的有限级壳。它包含每个 $f(x)$，因为唯一的输出可用再高一级的选值找出。对每个这样的正输出 $\zeta$，用基本选值取一张 $\lambda\to\zeta$ 满射，故 $\zeta$ 以下每个序数也在壳中。共尾性使壳包含 $\beta$ 的所有成员。连同种子 $\beta$，坍塌后的临界界严格大于 $\beta$。由[真初段提取](DJ_EM_DIAGRAM.md)得到一个新候选。

将 $W$、层号和全部定义参数一起用[有限项图式 (5.5)](DJ_EM_DIAGRAM.md)放回 $\Theta$ 以前的一站，取同一只壳。它在 $\Theta$ 的终点嵌入原来的 $W$。因 $W$ 是 $M$ 的真初段，宏层号严格下降，违背 $s$ 的选择。这证明第二项。此处若仅知带等级的字典序变小，就不能排除宏层号相同的情形。

## 3　必须保留的最弱闭壳

这一节解决一个障碍。若完整的 $\Sigma_1$ 壳已在 $\beta$ 共尾，直接以它作每步的闭包会一步到顶。我们只保留保证坍塌为 Jensen 层的操作。以下等级从 $0$ 开始，$0$ 为规范 $\Sigma_1$ 选值级，$r+1$ 对 $r$ 级测试选最小见证。有界谓词情形不用未来点。单测度情形各级还对[未来点测试与低返回](DJ_EM_DIAGRAM.md)封闭。

### 3.1　底层操作

用符号 $-$ 表示下列闭包。它比第 $0$ 级少了无界的一般见证搜索。

* 保留基本 rud 运算、谓词切取、布尔运算、有限列的读写和规范序比较。对 $z\in y$ 中满足给定有界矩阵的点取规范最小者，无解返回失败。矩阵用一个固定的有限公式表示，每种矩阵给一个操作。
* 对 $x$ 取 [`pr_generation_m`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaWitness.lean) 的规范最小整份见证，包含全部存在量词的实参，把需核对的部分留下为有界矩阵。该见证对每个点存在，且在每个含该点的非空真初层已经有见证。规范序是端延伸，因此该选择在向上比较时不变。
* 单测度情形对上述操作生成的有限程序，继续允许未来点测试及低返回，仍只对严格更短的程序递归。

所有非未来点的底层操作都能由第 $0$ 级实现。对底层闭壳，给两个不同元素取其对称差中的有界见证，得外延性。对有界公式逐项取见证，得有界初等性。坍塌后读出每一点的生成证书，使用 [`pr_generation_sound_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaWitness.lean) 和 [`ra_covered_level_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaCondensation.lean) 得到真实 Jensen 层。逆坍塌对规范序的保持只需 [`Spred_s0map_d.order_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMap.lean) 的有界初等性。实际最小见证已在壳内，在坍塌中若有更小见证，映出去便矛盾。

以上闭包有一个特意保留的限制。对每个固定有界矩阵，底层可以在给定集合内取最小解。无界地在整个载体找解，只允许寻找对给定元素**必然存在**的层生成证书。若要判定任意 $\Sigma_1$ 问题，或者从可变公式码取得 `pr_skw_m` 的最小记录，须进入第 $0$ 级。所有操作的图和失败标记均按[有限项图 §1](DJ_EM_DIAGRAM.md)的语言来读。

### 3.2　让序数截面成为初段

在每一种闭壳中再加入下面一条规则。对已在壳中的 $0<\zeta<\beta$，加入 $M$ 中最小的满射 $\lambda\to\zeta$，并对函数求值闭合。因为 $\lambda$ 的每个成员都在壳内，故壳与 $\beta$ 的交是初段。若 $\beta$ 恰为层高，条件 $\zeta<\beta$ 就是序数测试。若 $\beta\in M$，把 $\beta$ 列为一个固定参数。

这条额外规则在第 $0$ 级及以上是现成的见证选择，在底层单独加。它不进入底层未来点语法。以后给底层壳补入临界列的尾部时，拿**已经做过这条闭包的全体元素**作种子，再只取 §3.1 的闭包。对每个仍需使用的小序数，原有最小满射已经在种子中，故在逆坍塌下仍可识别。

### 3.3　消去最高级的未来点

给定一个有限程序 $t(\vec x,p)$，$\vec x$ 从 $\lambda$ 以下取值，$p$ 固定有限。在单测度情形，根临界界超过 $\beta$。因此所有这样的 $\vec x$ 都固定，$p$ 的支撑有一个共同界。凡不在新一级最小见证搜索的测试体内的未来点操作，都可用有限多个实际临界点替代。对 $Q^\ell$，在公共支撑界以后取 $\ell$ 个点代入。对 $R^\ell$，先按同样方法代入，再检验所得值是否为严格低于首点的序数。若不满足返回条件，按失败读。成功返回的序数在包含支撑的旧阶段已是低于该阶段界的值，后续图固定它。因此所有低输入可共用同一批新点。嵌套时从外层未来位置开始编号，内层使用更晚的点。取全程序所有这些点作为额外有限参数。

这种替换对全部 $\vec x$ 同时有效。不能对一次无界搜索的所有候选 $z\in M$ 声称有同一支撑界。故搜索体内的低级测试保留原样。若程序等级为 $0$，无界的基本选值只读原来带谓词的 $\Sigma_1$ 语法，里面没有未来点程序，此时可以消去所有未来点。对底层程序同理。

### 3.4　在同一正则点补上尾列

设 $H\subseteq P_\Theta^s$，$|H|<\Theta$，含端点且对底层或某个完整的前一级闭合。记此级为 $r$，允许 $r=-$。按[有限项图式 (5.5)](DJ_EM_DIAGRAM.md)取 $\zeta<\Theta$，使 $H$ 的元素都来自 $\zeta$ 站，且 $d_\zeta>\beta$。令
$$
 D=\{d_\alpha^s:\zeta\le\alpha<\Theta\},\qquad
 A=\operatorname{Hull}_r^{P_\Theta^s}(H\cup D).
$$
壳只使用该级的普通操作及 $Q,R$，§3.2 额外规则不参加这一次闭包。由[低返回式 (5.6)](DJ_EM_DIAGRAM.md)有 $A\cap d_\zeta=H\cap d_\zeta$，特别是 $A\cap\beta=H\cap\beta$。不要求 $A\cap\Theta=H\cap\Theta$。

由 §3.1 得到逆坍塌 $k:N\to A$，$N$ 是某个谓词迹上的真实 Jensen 层。因为 $\Theta\in A$ 且 $D$ 长为 $\Theta$，$\operatorname{otp}(A\cap\Theta)=\Theta$，故 $k(\Theta)=\Theta$。记 $\bar d_\alpha=k^{-1}(d_\alpha^s)$，$\zeta\le\alpha<\Theta$。这条列仍严格递增、连续且共尾。若 $\delta>\zeta$ 为极限，$z<\bar d_\delta$，则 $k(z)<d_\delta^s$，故有 $\zeta\le\alpha<\delta$ 使 $k(z)<d_\alpha^s$。这给出连续性。列长为正则的 $\Theta$，所以 $\bar D=k^{-1}[D]$ 是 club。并未假定 $k$ 对所有极限连续。

任取 $x\in N$，有界初等性判定 $x\subseteq\Theta$ 当且仅当 $k(x)\subseteq\Theta$。在这种情况下，$k(x)$ 或其补含 $D$ 的一段尾部。对应地 $x$ 或其补含 $\bar D$ 的一段尾部。于是
$$
 x\in F_\Theta\quad\Longleftrightarrow\quad k(x)\in F_\Theta .
$$
所以 $N=J_{a'}[F_\Theta]$，而且 $k$ 保持这级程序在 $N$ 与大层上的**实际**读法。普通底层操作由 §3.1。前一级含完整选值时，每个成功者按闭包已在像中，按等级和子式归纳即可。对未来点操作须另给出证明。

* 对 $Q^\ell$，将参数送到大层。由有限支撑，子测试在 $D$ 的一个尾部上对每个递增 $\ell$ 元组恒真或恒假。按归纳假设，它在 $N$ 中对 $\bar D$ 相应尾部有同一真值。两边用嵌套 club 量词读出相同结论。
* 对 $R^\ell$，若在大层返回 $y$，因 $A$ 闭合有 $y\in A$。把等值测试和低于第一点的测试一起拉回，$N$ 返回 $k^{-1}(y)$。若在 $N$ 中有返回值 $\bar y$，对固定参数 $k(\bar y)$ 作同一等值测试。大层若不返回 $k(\bar y)$，这条测试在 $D$ 的某个尾部恒假，拉回后与 $N$ 的返回判定冲突。故失败也一致。

此证明只在末端做一次弱坍塌。它没有为 $r=-$ 的壳假定全体 $\Sigma_1$ 初等性、额外可迭代性或可定义的 club 滤子。

## 4　为什么底层壳不会一步共尾

**引理 4.1。** 给 $\lambda+1$ 的全部成员添任意有限参数，再取 §3 的底层闭壳。它与 $\beta$ 的交严格小于 $\beta$。

**极限层号。** 先固定一项，实参在 $\lambda$ 的某有限幂上变动。按 §3.3 消去未来点。逐步证明该项的值表属于 $M$。初始列和常值图直接形成。每一步的已有图及全部值都可放入一个共同真初层。对有界选择，见证已在输入元素中，规范序在这段上有实际的限制图。对生成证书，真初层已给出见证，最小见证也在其中。因此把操作限制到真初层就得到所需值图，取一次后继可形成整张表。选真初层时可先留出有限多步容纳固定参数、配对和表的计算。

单独检查 §3.2 的满射选择。若输入序数在 $\beta$ 中无界，则已有一步的图给出从 $\lambda$ 的有限幂到 $\beta$ 的无界函数。用 $\lambda$ 内的配对图和非法点默认值即违反 §2 第二项。故所有合法输入共同小于某个 $0<\epsilon<\beta$。在真初层放入一张 $\lambda\to\epsilon$ 的满射。对每个较小的非零输入，把过大的值改成 $0$ 即有相应满射。故原层的规范最小满射也已在一个共同真初层，所取图仍在 $M$。

于是每个固定项的低序数值域在 $\beta$ 有界。只有可数多个项形状，参数固定，$\operatorname{cf}^V\beta>\omega$，所以并仍有界。

**后继层号。** 设 $M=J_{c+1}$，谓词从上下文读取。此时证明更强的事实，任何有限参数的**第零级**闭壳在 $\beta$ 中有界。若不然，因共尾度不可数，某一固定项在变动的 $\lambda$ 输入上给出无界多个低输出。单测度情形先按 §3.3 消去实际的未来点。把剩余程序展开成有限个原子操作和基本选值。固定一份成功与失败分支，使其实际输出仍无界。失败行可直接写成默认常数，不再检查其失败，成功行则保留原来的单值图。这样只会扩大偏函数的定义域，在实际选中的输入上值不变。序比较的两个方向都可用局部序证书，布尔测试可固定其分支，普通有界原子测试仍按实际值核对。

更具体地说，固定的成功计算由一个存在量词块和一个有界矩阵见证。规范最小值的证书同时给出候选及含它的局部良序初段，在初段中排除更小成功者。基本选值直接用仓库的 `pr_skw_m`。若布尔分支依赖一次存在问题的否定，只在它作为失败标记使用处改成常数。这样做保持单值性，因为留下的程序是逐行的确定计算，不能把同一输入上若干不同分支的输出合并成一个“函数”。

把程序参数及每份存在证书用 $J_c$ 上的有限名字表示。名字模板只有可数多种，实际参数可以留作 $J_c$ 的变量。再取一次不可数共尾度，固定一组模板仍有无界多个实际输出。用[名字消去](DJ_PREDICATE_LIFT.md)把其有界核对式翻译到 $J_c$ 上。单测度情形用[测度切取翻译](DJ_MOUSE_LIFT.md)处理非基名。原来的固定参数取固定名字，证书的参数作存在量化。得到一个有限级可判定的偏函数图，仍有无界多个低输出。任意通过核对的证书给出真实程序的一份成功计算，所以不会引入相互矛盾的值。

在有界谓词情形，这违背 §2.1 的最小性。单测度情形 $c$ 至少为每个 $b(t_\zeta)$，$\lambda<\zeta<\beta$，故 $J_c[F_\Theta]$ 已含所有小满射。按 §2.2 最后一段取有限级壳，又给出严格较低的候选，矛盾。$\square$

## 5　从首次共尾构造短 club

令 $n$ 是使某个有限参数的第 $n$ 级壳在 $\beta$ 中共尾的最小非负整数。它存在，单测度时 $n\le r_s$。若 $n=0$，前一级表示 §3 的底层，若 $n>0$，前一级表示 $n-1$。记取前一级闭包并执行 §3.2 的运算为 $H$。由最小性和引理 4.1，给 $\lambda+1$ 添任意有限多个参数取 $H$ 仍不共尾。

固定一个使低序数输出无界的第 $n$ 级项 $t$ 及有限参数 $p$。它存在，因为项形状可数而 $\beta$ 的外部共尾度不可数。单测度情形作 §3.3 的替换，把新常数也并入 $p$。故一行计算只需前一级操作和**对前一级测试的单次选择**反复有限复合。$n=0$ 时新操作为规范基本见证搜索，成功行携带其全部有界证书。

对每个有限元数预先固定 $\lambda$ 对该元输入的枚举，所有 $\beta$ 共用这些枚举。对第 $i$ 个输入，令 $s_i$ 是算出 $t$ 的有限计算轨迹，包含各新选择的输入、输出及成功时的证书。用 $\operatorname{val}(s_i)$ 表示轨迹中各个真正的层内值，包括各子项的值。选最小的 $\rho\le\lambda$，使存在有限参数 $q$ 满足
$$
 H\left((\lambda+1)\cup p\cup q\cup
        \bigcup_{i<\rho}\operatorname{val}(s_i)\right)\cap\beta
 \quad\text{在 }\beta\text{ 中无界}.
 \tag{5.1}
$$
所有固定的结构参数按前文约定纳入壳。$\rho=\lambda$ 总能作为候选。最小者不为零。若 $\rho=\sigma+1$，把最后一行的有限多个值并进 $q$ 就在 $\sigma$ 处成功，矛盾。故 $\rho$ 是非零极限。固定一组见证 $q$。

把式 (5.1) 中 $\rho$ 换成 $l\le\rho$，记所得壳为 $H_l$，令 $\gamma_l=H_l\cap\beta$。由 §3.2 这是序数。每个 $l<\rho$ 有 $\gamma_l<\beta$，且 $\gamma_\rho=\beta$。闭包运算只需有限多个实参，因此极限处取并，$l\mapsto\gamma_l$ 连续非降。于是
$$
 C_\beta=\{\gamma_l:l<\rho\}
$$
在 $\beta$ 闭无界，序型至多 $\rho\le\lambda$。允许重复值，取每个值的首次出现位置就是从这个有序集到 $\rho$ 的严格递增映射。若 $\xi\in\operatorname{acc}(C_\beta)$，取首次命中 $\xi$ 的 $l$，则 $l$ 是非零极限，$C_\beta\cap\xi=\{\gamma_j:j<l\}$。剩下只需证明式 (1.2)。

## 6　如何复原一个积点以下的整段

固定上节的 $\xi,l$。以下计算有一个共同原则。若在某个层中保留了 $\lambda$、$\xi$、$p,q$ 的对应值以及同一个程序 $t$，且到较大层的嵌入 $k$ 固定 $\xi$ 以下各点，将 $\xi$ 送到 $\beta$，又保持前一级操作，则只要**前 $l$ 行的值都落在其像中**，就能在该层重算所有 $\gamma_j$，$j<l$。当 $\beta$ 是较大层的高度时，把“送到 $\beta$”改为两边均使用层高，较小层的高度为 $\xi$。

具体地，输入枚举使用同一份外部约定，不需要它是模型成员。按计算次序，前一级操作直接交换。对新选值，若成功，实际最小成功者在像中，较小层有更小成功者就会违反大层的最小性。若失败，较小层不可能有成功者。第零级的特殊之处在于必须把成功证书本身也选得规范。把输出和有界核对所需的全部见证打包后按规范序取最小的包，再取所需分量。失败只记录失败标记。这样较小层重算的证书也一致，不会因任取一个存在见证而改变以后生成的壳。

对每个 $j<l$ 由这前 $j$ 行重取闭壳。前一级操作的交换律使其逐点像正好是原来 $H_j$ 的相应副本。额外的满射规则只用 $\zeta<\xi$，每个所需的最小满射也在像中，故同样交换。取小层中 $\xi$ 以下的序数截面，就读出原来的 $\gamma_j$。由此恢复整个 $C_\beta\cap\xi$。

### 6.1　有界谓词时的计数

直接坍塌 $H_l$。低段固定，故 $R$ 也固定。用 §3.1 的生成证书或 $\Sigma_1$ 凝聚，得到 $N=J_{a'}[R]$。逆坍塌恰满足上面的条件，所以前 $l$ 行可以在 $N$ 重算。

若 $\beta$ 是原层高度，则 $\omega\cdot a'=\xi$。若 $\beta$ 在原层中，则逆坍塌把 $\xi$ 送到 $\beta$。此时 $a'<b_\xi$，否则 $N$ 包含预选的 $\lambda\to\xi$ 满射，有界初等性给出原层的 $\lambda\to\beta$ 满射，与 §2 矛盾。故可能的 $a'$ 被一个严格小于 $\theta$ 的序数统一界住。各层大小至多 $\lambda$，因为每一宏后继只作有限 rud 运算，极限取并。每个截面只用层号、有限参数、程序码、等级、端点标记和 $l<\lambda$。至多 $\lambda$ 种。式 (1.2) 成立。

### 6.2　在同一层上复原单测度截面

不能直接把 $H_l$ 的坍塌计为一只由 $\lambda$ 和有限参数生成的低级鼠。它的种子里有 $l$ 行数据，可能无限。但 $|H_l|\le\lambda<\Theta$，故 §3.4 对这个壳可选一处 $\zeta<\Theta$，使 $d_\zeta>\beta$ 且
$$
 A=\operatorname{Hull}_{\rm prev}^{P_\Theta^s}
       \bigl(H_l\cup\{d^s_\alpha:\zeta\le\alpha<\Theta\}\bigr),
 \qquad A\cap\beta=\xi . \tag{6.2}
$$
取逆坍塌 $k:N=J_{a'}[F_\Theta]\longrightarrow P_\Theta^s$。由 §3.4 它保持前一级的全部实际运算，固定 $\xi$ 以下各点并把 $\xi$ 送到 $\beta$。

前 $l$ 行的每个实际值都在 $H_l$ 中，因而在 $A$ 中。§3.3 已消去外层的未来点操作，故比较新选值只需保持前一级测试。§6 开头的复原论证适用。对每个 $j<l$，小层重算壳的像恰是 $H_j$。补入的长列只用于使 $N$ 有正确的谓词迹，不参与重算。

**严格上界。** 令 $T=P_\Theta^{t_\xi}$，其中 $t_\xi$ 为 §2.2 预选的候选。若 $N$ 的宏高度不低于 $T$，则 $T\subseteq N$，故 $N$ 有 $\lambda\to\xi$ 的满射。经 $k$ 立即在原来的 $M$ 中得到 $\lambda\to\beta$ 的满射，与 §2 矛盾。因此 $N$ 是 $T$ 的真初段，特别是 $N\in T$。只需要底层的有界初等性。

**固定 $\xi$ 后只剩 $\lambda$ 种可能。** 把 $N$、它的层号以及重算所需的有限参数作为 $T$ 的一组有限元素。它们在 $t_\xi$ 的 $\Theta$ 阶段由有限多个根常数、程序码和有限递增支撑表示。根大小至多 $\lambda$，所以忘掉位置的具体数值、只保留合并支撑的相对次序，至多有 $\lambda$ 种表示类型。

为何这次遗忘不会改变截面？对同一类型的两次实现，压到同一个有限长度的项商，再分别按两种位置嵌入 $T$。因为 $d(t_\xi)>\xi$，每个 $\xi$ 以下的测试点和 $\lambda$ 的输入都被固定。两端的真初段及其索引由同一个有限支撑对象给出。依[真初段提取引理](DJ_EM_DIAGRAM.md)，该初段上任意一个固定有限程序的读法都通过这两个图保持，哪怕它的等级超过 $t_\xi$ 自己的等级。对每个 $i<l$，实际输入相同，故重算的轨迹相应。对每个 $z<\xi$，它属于重算壳当且仅当某个有限项、有限多个输入和有限多行轨迹给出 $z$。对每份见证分别搬运，反向同样成立。因此各个 $\gamma_j$ 相同。这个论证没有把一列长度 $l$ 的参数随意编码为一个小序数。

最后再允许 $l<\lambda$、有限程序、有限等级和有限标记变化，仍至多 $\lambda$ 种。得到式 (1.2)。

## 7　从截面计数到完整的弱方阵

实际上前文在 $\operatorname{cf}^V\beta=\omega_1$ 的地方只用了 $\operatorname{cf}^V\beta>\omega$，用于可数多个项、分支和模板中取一份无界者。故可同时对 $\Gamma$ 中所有不可数共尾度点作构造。对 $\Gamma$ 中共尾度为 $\omega$ 的积点，任取一条严格递增的共尾 $\omega$ 列，它在该点以下没有积点，不影响式 (1.2)。

令 $e:\theta\to\Gamma$ 递增连续枚举。对每个非零极限 $\gamma<\theta$，设
$$
 D_\gamma=\{\xi<\gamma:e(\xi)\in C_{e(\gamma)}\}.
$$
若 $\operatorname{cf}\gamma>\omega$，两个 club 的交仍是 club，故 $D_\gamma$ 是 club。若 $\operatorname{cf}\gamma=\omega$，上段的共尾列在选取时就要求其点落在 $\Gamma$ 中。这一限制是必要的，可数共尾度下两个 club 可能不相交。所有 $D_\gamma$ 序型至多 $\lambda$。

最后对非零极限 $\xi<\theta$ 定义
$$
 \mathcal C_\xi=\{D_\xi\}\ \cup\
    \{D_\gamma\cap\xi:\gamma<\theta\text{ 为非零极限},\
                          \xi\in\operatorname{acc}(D_\gamma)\}.
$$
若 $\xi$ 是 $D_\gamma$ 的积点，则 $e(\xi)$ 是 $C_{e(\gamma)}$ 的积点。因而第二部分是式 (1.2) 中 $e(\xi)$ 处截面的逆像，个数至多 $\lambda$。每个元素都是短 club。在其中任何一条截面上再截到积点，所得正是原来那一条 $D_\gamma$ 的更短截面，已在相应列表。于是列表非空、宽度至多 $\lambda$ 且完全相容。若有贯穿，按短序型论证取秩 $\lambda+\omega$ 的积点就矛盾。

所以这条路线的纸面输出可加强到 $\square_\lambda^*$。在论文中直接选各行的 $D_\gamma$ 即满足引理 7.2。

## 8　这条路线最先要验证的三个地方

1. §3 的底层闭包。基本生成证书要选择整包，保持性只用有界真值。不能把整个一般 $\Sigma_1$ 见证搜索偷偷加回底层，否则最早共尾可能发生在第零步。
2. §2.2 的两次取交。闭于 $g$ 只保证每张较小满射分别在真初段中。额外的对角交才保证在出现一张无界图时，这些满射同时落在它的前驱层。
3. §6.2 的两个嵌入。$k$ 只需保持前一级和有界真值，$\Sigma_1$ 反射由完整的 $e$ 承担。计数用的是固定 $t_\xi$ 的有限支撑类型，绝不能按任意长度 $l$ 的参数序列计数。

这三个证明点是对本篇新构造的数学要求。仓库中已有的短方阵传输只搬运成品，不证明其中任何一项。

## 9　仅为排程时，可以省去第零级以下的闭壳

本节另给出只取推论 1.5 的较短版本。用提前出现的截面 §§3–5中关于有界见证包的计算。该计算本身只需一个可顺从的 Jensen 层、一张 $\Sigma_1$ 可定义的共尾偏函数，以及层内不存在这样的无界图。这里在 $V$ 中取这些实例，不使用 Mitchell–Steel 模型。替换后的结论是有一条短无界列，其每个真初段都能在截止点以前读取。并不要求在指定积点处相容。

### 9.1　单测度情形，对根临界界的一个严格比较

沿用 §2.2 的候选、$t_\zeta,\Theta$。对任一候选 $h$，定义位置重编号为 $m\mapsto m+1$ 对 $m<\omega$，其余位置不动。它是 $\Theta$ 上的严格递增映射，诱导
$$
 a:P_\Theta^h\longrightarrow P_\Theta^h,\qquad
 a(d(h))=d_1^h>d(h),\qquad a\!\upharpoonright d(h)=\mathrm{id}.
$$
最后一个等式用 $d(h)$ 以下的序数都是根常数的固定像。若该层含一张 $\lambda\to d(h)$ 的满射 $f$，则 $a(f)$ 仍以 $\lambda$ 为定义域，且 $a(f)(x)=f(x)$ 对每个 $x<\lambda$ 都成立，但按有界初等性它要满射到 $d_1^h$，矛盾。于是
$$
 \lambda<d(h)\le\zeta<\theta
 \quad\Longrightarrow\quad b(h)<b(t_\zeta).
 \tag{9.1}
$$
否则 $P_\Theta^h$ 已含 $t_\zeta$ 的那张满射，截断值域便得被排除的满射。因此固定 $d\in(\lambda,\theta)$ 后，所有 $d(h)=d$ 的候选都在 $\operatorname{Loc}_{\lambda+\omega}(t_d)$ 中，至多 $\lambda$ 个。这并没有把任一候选的生成参数列变成一个新的序数指标。

对每个这样的 $d$，提前收集以下一族 $\mathcal B_d$。在每个 $d(h)=d$ 的候选根上，取其本级任意一个固定测试、任意有限参数和 $w<d$，放入它们定义的 $w$ 的子集。每个根大小至多 $\lambda$，故 $|\mathcal B_d|\le\lambda$。特别是允许测试不同、层号不同和等级不同，不需要在背景里对任意长的参数列计数。

### 9.2　让输出严格早于截止点

这里把 §2.2 选 $s$ 的条件改为在 **$d(s)\ge\beta$** 的候选中使 $b(s)$ 最小。等号必须允许，这样任何高度严格较低的候选 $h$ 都满足 $d(h)<\beta$。$P_\Theta^s$ 中仍有 $\beta$ 以下的全部序数由低种子和有限参数生成，因为根包含所有严格小于 $d(s)$ 的序数。所需的 $\beta$ 本身若不在根中，在 $\Theta$ 阶段也已是可用参数。这一修改只用于本节。

§2.2 的三项性质仍成立。$b(t_\zeta)<b(s)$ 来自 $d(s)\ge\beta>g(\zeta)$。对角交仍排除较低的 $t_\zeta$ 层内无界图。从首次出现的无界图取前驱壳时，仍会产生 $d(h)>\beta$ 的更低候选。§3.3 消去外层未来点时，只需变动的输入严格低于根临界界，$\beta$ 若作为常参数出现可计入共同有限支撑。

**有界子集引理。** 对任意 $w<\beta$，若 $x\in M=P_\Theta^s$ 且 $x\subseteq w$，则有 $w<d<\beta$ 使 $x\in\mathcal B_d$。

取 $\max(w,\lambda)<\zeta<\beta$。若 $b(s)$ 为极限，在 $M$ 的一个共同真初段内放入 $x,w,\zeta$ 和 $\lambda\to\zeta$ 的满射，且使该初段含端点 $\Theta$，这可由 §2.2 中 $(\lambda^+)^L$ 的满射所在层做到。若 $b(s)=c+1$，取 $J_c[F_\Theta]$，这些小满射都已在其中。若 $x$ 还不在前驱中，按[单测度篇式 (4.2)](DJ_MOUSE_LIFT.md) 的名字消去，在该前驱上用某个有限等级测试 $z\in x$，并保留定义参数。

在所取真初段以 $\lambda+1$ 的成员和上述有限参数作足够等级的壳，得候选 $h$。选入的满射及其求值使 $\zeta$ 以下全部序数落在壳中，连同 $\zeta$ 本身，故 $d(h)>\zeta$。按[有限项图式 (5.5)](DJ_EM_DIAGRAM.md)从较早的支撑位置取壳，在 $\Theta$ 直接比较，有 $b(h)<b(s)$，所以 $d(h)<\beta$。因 $w$ 以下测试点被固定，根中的同一测试读出 $x$，即 $x\in\mathcal B_{d(h)}$。$\square$

**有界谓词情形的对应结论。** 对 §2.1 的 $M=J_a[R]$，若 $x\in M$ 且 $x\subseteq w<\beta$，则 $x\in J_\beta[R]$。否则取首次出现层 $J_{c+1}[R]$，有 $\beta\le c<a$。在 $J_c[R]$ 上用名字消去定义 $x$，取保持此测试和全部低坐标的有限级壳。与上段一样，取 $\zeta>w,\lambda$ 且 $\zeta<\beta$，把 $\lambda\to\zeta$ 的满射、$w,\zeta,R$ 及定义参数放进种子。坍塌为 $J_{c'}[R]$，$c'\le c$。若 $c'<c$，$x$ 在 $J_{c'+1}[R]$ 出现，与首次性冲突。若 $c'=c$，$J_c[R]$ 由 $\lambda+1$ 和有限个坍塌参数在固定等级生成。其在 $\beta$ 中的输出共尾，因 $\operatorname{cf}\beta>\omega$，有一个固定程序对变动的低实参给出无界值。其图在 $J_c[R]$ 上一阶可定义，与 §2.1 选择 $a$ 的最小性冲突。因此有界谓词情形在第 $d$ 行枚举 $J_d[R]$ 中的 $d$ 的子集即可。

### 9.3　按首次共尾等级分流

若第零级的某个有限参数壳已经共尾，取一个共尾输出项。按 §3.3 用真实临界点替代未来点操作，再按 §4 后继层情形的固定分支论证，得到一张 $\Sigma_1$ 可定义的偏函数，取值在 $\beta$ 中无界。这个步骤只用项的成功图和不可数共尾度，与 $M$ 是否为后继层无关。扩充余下输入时须保留单值性。若 $\beta$ 就是层高，输出过滤只用序数测试，否则以 $\beta$ 作参数。

用最小见证包的式 (3.1)–(3.2)，得到短共尾列 $A_\beta$。由该篇 §4 的有界计算，每个真初段 $x$ 都是 $M$ 的成员且包含于某个 $w<\beta$。在那篇证明中，到取得 $x\in M$ 为止只用可顺从性、序初段和没有层内无界图。接着改用本节的有界子集引理，得到一个早于 $\beta$ 的实际行。按允许截面晚出现的排程收尾。

若第零级不共尾，§5 的最小 $n$ 至少是 $1$。前一级 $n-1$ 是完整等级，所有有限参数的前一级壳都不共尾，直接由最小性得到。此时只用 §§5–6 中完整等级的部分。§6.2 在同一正则点补入临界列的尾部时可直接用[有限项图 §2.2、§3 和 §5.1](DJ_EM_DIAGRAM.md)，不需第零级以下的弱坍塌。将两种情形在同一位置的列表合并，仍至多 $\lambda$ 项。

因此只为论文应用时，§3.1 的特殊底层、§3.4 中对弱坍塌的额外论证及 §4 的底层有界性都可以退出主线。它们仍用于 §§1–7 所称的完整弱方阵。此处的代价仅是第零级允许截面在较晚的位置出现。§9.1 的比较与 §§5–6 的完整等级部分仍依赖真实有限项图的限制、低返回及比较。

[归档中的对应篇目](MAD_INNER_MODELS.md#覆盖探索归档)　`MS_SQUARE.md` 对应「方阵篇」、「短序型论证」。`MS_APPROACHABILITY.md` 对应「提前出现的截面 §§3–5」、「最小见证包的式 (3.1)–(3.2)」、「允许截面晚出现的排程」。
