# MAD 论文所需的内模型论　证明与移植入口

对应 Haoxuan Ye，*Cardinal Conditions for MAD Families with Pseudocompact Hyperspaces*，2026 年 12 月 8 日稿，定义 1.1、推论 1.5、引理 7.2、第 9 节及文献 [12]–[14]。本组笔记把内模型输入还原到论文中实际消费它们的位置。$P$ 表示存在具有所述超空间性质的无限 MAD 族，$P_{\mathfrak c}$ 还要求大小为连续统。

**若目标是推论 1.5，先从排程实际需要的结论往回读。** 原文 7.2 的相容短列表已足够。还可以作以下两项削弱。

1. 在每个相关极限点 $\nu$，只要选定一条短的无界序列，并让它的每个真初段在 $\nu$ 前的某一行出现。该行可以严格晚于截断点。参见[见证包和提前出现的截面 §§3–5](MS_APPROACHABILITY.md)。在无 Woodin 分支，这给出当前最短的候选路线。它从一个算对后继的 Mitchell–Steel 模型出发，仍需[弱覆盖](MS_LOCAL_COVERING.md)和[首次坍缩](MS_FIRST_COLLAPSE.md)的精细结构。
2. 在 $\lambda<\aleph_{\omega_1}$ 时，甚至只需每个有关截止点有一条无界序列，它的任一共尾 $\omega_1$ 子列都能被一个较早的可数表无限命中。参见[只取上端点的排程定理](MAD_DEADLINE.md)。这给论文问题 10.1 一个较弱的充分条件，没有在 ZFC 中单独解决该问题。

**问题 10.1 的进一步限制。** 若三角阵有界列宽理想 $J$ 的分裂数小于 $\mathfrak s$，[把块搜索提前结束](MAD_COLUMN_SPLITTING.md)直接给出 $P_{\mathfrak c}$。反例必须有 $\mathfrak s(J)=\mathfrak s=\aleph_{\omega+1}$ 且 $\mathfrak a(J)=\aleph_1$。[三角阵归约](MAD_BLOCK_REDUCTION.md)和[同步取列](MAD_SIMULTANEOUS_COLUMNS.md)还把反例变成 $\aleph_1$ 张两两只有有限条公共边的局部有限图，任意向前邻居数无界的边集与其中某张图的交仍有无界向前邻居数。这个结论和[严格递降链](MAD_BLOCK_REDUCTION.md)都不需要 $\mathfrak a_*>\aleph_1$。同一批列上的可数权重估计仍保留该附加条件。

**问题 10.2 的进一步限制。** 在 $\mathfrak s<\mathfrak b$ 时，若有大小 $\mathfrak s$ 的分裂族及一条预先给定的趋于无穷的速度，使每个无限集都能被某项分成两边、两边计数同时无穷多次达到该速度，则有 $P_{\mathfrak c}$。见[分裂计数 §§1–3](MAD_SLOW_SPLITTING.md)。在 $\mathfrak s=\aleph_{\omega_1}$ 的假想反例中，[该篇 §4](MAD_SLOW_SPLITTING.md)还把每个有界前缀的反侧限制到可数多种模有限取值，但不同前缀所取子列不能直接合并。

在无可测内模型分支，先做 [Dodd–Jensen 覆盖](DJ_COVERING.md)，再用[奇异前驱的直接构造 §9](DJ_SINGULAR_LISTS.md)简化第零级情形，正则前驱用 §3.1。这样可以把重叠扩张子理论留给较弱假设下的结论。若目标包括原稿**引理 9.3 本身**，见[宽度一的文献证明](MS_SQUARE.md)以及[按成功输入缩短序型](MS_WIDTH_ONE.md)。

**无 Woodin 分支的读法。** 先看[两次覆盖的推导顺序](MS_COVER_ROUTE.md)。高处在一个奇异强极限算对后继，低处从这个见证为指定的 $\kappa$ 选背景。第二轮去掉可数闭包，见[两个壳](MS_ORDER.md)。结尾在选定的模型中直接作首次坍缩和提前出现的截面。若还要恢复原稿较强的方阵，再看改变索引的路线。

**读两本书时的定位。** [向上延拓与整列捕获](DJ_UPWARD_MAPPING.md) 对照 Dodd 第 18–19 章和 Zeman §§5.6、7.5。§2 检查为什么下降列不必逐项选成同一列，§3 检查什么时候可以把整列临界点作为一个对象读回，§4 保留 Dodd 遇到无限列时的原证明。固定谓词的早期搜索采用[式 (7.1)](DJ_PREDICATE_LIFT.md) 的外部上界。

**已有先例。** [Koepke–Welch，第 3 页](https://www.math.uni-bonn.de/people/koepke/Preprints/On_the_strength_of_mutual_stationarity.pdf#page=3) 将 Dodd–Jensen 核心模型内的全局方阵归于 Welch。本文另行尝试的是从两种具体局部结构直接得到弱方阵，绕开在仓库中先建立全局方阵及同一性翻译的工作。

## 阅读顺序与结论边界

| 问题 | 证明入口 | 当前地位 |
|---|---|---|
| 怎样把真类内模型见证落实为一个集合参数 | [序数关系与秩截面](INNER_MODEL_RANK_CODE.md) | 对可测取含测度的传递集。对 Woodin 可[只保留 $V_\Delta$ 并重建嵌入](MS_WOODIN_RANK.md) |
| 如何给最小反例选一个同时能做良基性论证的壳 | [覆盖主文 §§2–4](DJ_COVERING.md) | [双链同步](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseSync.lean)和[可数序型列读回](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseProjectedLine.lean)已形式化 |
| 如何处理向上延拓中潜在的坏序列 | [两次搬运与整列捕获](DJ_UPWARD_MAPPING.md) | 两本原书的页码、证明区别及替代引理 |
| $H_\delta^K$ 有小传递底集时怎么办 | [固定谓词提升](DJ_PREDICATE_LIFT.md) | 已由 `dj_seed_cover_l` 证明不可数正则大小的单份覆盖 |
| 没有小底集时如何越过临界点 | [活动提升](DJ_MOUSE_ACTIVE.md) | 有限程序壳的两次坍塌与临界点消去已通过 Lean |
| 如何识别早期候选 | [普通短鼠的提升](DJ_MOUSE_ORDINARY.md)、[第 $\omega$ 站](DJ_MOUSE_ACTIVE.md) | 首只普通短鼠由完整基族的真实初段识别，推导秩保证参数给出的序型列正确 |
| 如何得到一份属于 $K$ 的集合 | [目标小壳](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveRange.lean) | 在实际生成鼠中取规范壳，逆坍塌固定要覆盖的低序数 |
| 无可测内模型时能否在奇异前驱处直接制表 | [从首次共尾到弱方阵](DJ_SINGULAR_LISTS.md) | 新推导。先定低级闭包，再按所需计算轨迹的最短长度稀疏化，计数积点截面 |
| 没有 Woodin 内模型时怎样得到方阵 | [弱覆盖与短方阵](MS_SQUARE.md) | 本文给出弱覆盖到应用的推导。Jensen–Steel 与 Schimmerling–Zeman 的深层输入仍属文献定理 |
| 高一阶的真值保到哪里 | [纯理论](MS_THEORY_TABLES.md)、[次数超幂](MS_DEGREE_ULTRAPOWER.md)、[移位](MS_DEGREE_SHIFT.md)、[极限](MS_DEGREE_LIMIT.md) | 按实际代表与常值图区分。壳图在共同低段的作用见[导出长商](MS_DERIVED_LOW.md) |
| 高参数和缺失界怎样传递 | [壳内投射](MS_HULL_THEORY.md)、[广义见证](MS_SOLIDITY_CUT.md)、[缺失理论](MS_MISSING_THEORY.md)、[贴近性](MS_CLOSE_PULLBACK.md) | 先按成功站提取真条目，再用包含关系从商的候选行恢复缺失理论 |
| 两条共尾分支怎样给出 Woodin 反证 | [基数截面](MS_CARDINAL_SLICE.md)、[交错边](MS_BRANCH_COMPOSE.md)、[序数子集检验](MS_BRANCH_TEST.md) | 给定共同低段，有限复合保留同一临界点。秩序编号把序数测试换成任意谓词 |
| 鲁棒构造在 MS 索引下怎样运作 | [构造次序](MS_ARRAY.md)、[高处壳认证](MS_CERTIFICATION.md)和[厚壳反射](MS_STATIONARY_CERTIFICATE.md) | 在一个集合高度检验可数测试，用[单个种子](MS_ONE_SMALL.md)先取得 1-小性 |
| 缺失初段如何变成实际候选 | [生成元截点](MS_FIRST_SEGMENT.md)、[长片段的 Woodin 反证](MS_FRAGMENT_WOODIN.md)和[额外坐标](MS_EXTRA_COORDINATE.md) | 在非基数生成元处用[缺失截面开树](MS_OPENING_SLICE.md)，直接比较两图。原书临时第二型的语法核对保留在文献路线 |
| 能否不增坐标就处理非基数生成元 | [两个高度](MS_TWO_HEIGHTS.md)、[双模型树](MS_TWO_HEIGHT_TREES.md)、[两份记录](MS_DUAL_RECORDS.md)、[特殊交错](MS_SPECIAL_CROSSING.md) | 候选证明。把一个指定子集的迹沿供体历史移动，只截取真正前鼠的行 |
| 有机会加行时是否真能留下它 | [阶段定位](MS_STAGE_TIMING.md)、[双头唯一性](MS_NEXT_EXTENDER.md)、[末端树](MS_TERMINAL_TREE.md) | 用[可数端点](MS_COUNTABLE_TOP.md)处理 $\omega_1+1$，再按次数取得下一核心 |
| 第三型内部行的像高于实际层时如何修正 | [被动层内的一级凝聚](MS_PASSIVE_CORRECTION.md) | 把目标行和作用段放进更高的被动层，只从较早的真实阶段传递凝聚 |
| 堆栈高度为何有足够大的共尾度 | [堆栈起点](MS_STACK_BASE.md)、[普通次数](MS_STACK_ALIGN.md)、[压扁边界](MS_STACK_TOP.md) | 用两组递增的低表和真段的直接极限，第三型另按整片测试取回 |
| 没有最大基数时怎样完成长比较 | [被动延续](MS_PASSIVE_STACK.md)、[最后分支](MS_LONG_BRANCH.md)、[堆栈延拓](MS_STACK_MAP.md)、[长比较](MS_LONG_END.md) | 先用短树排除被动延续出现新子集，延拓由[截段与反向恢复](MS_STACK_CUT.md)判断极大性 |
| 怎样取得定义壳 | [厚壳坍塌](MS_HULL.md)、[最小实现像](MS_MIN_IMAGE.md) | 对指定序数比较同一已完成阶段中的两张实现图，再由[平稳取表](MS_STATIONARY_CERTIFICATE.md)得到足够长的定义段 |
| 有最大基数的比较何时停止 | [稳定化](MS_STABILIZE.md)、[稳定高度](MS_STABLE_HEIGHT.md)、[共同固定点](MS_THICK_TRANSFER.md) | 预迭代后按[种子次序](MS_HIGH_SEEDS.md)恢复相等的来源图，在[首次分歧处](MS_FIRST_FORK.md)排除回到旧节点 |
| 修正参数需要多强 | [两个共尾度](MS_REPAIR_BOUNDS.md)、[保留实际比较图](MS_GUARDED_SOURCE.md)、[按需取坐标](MS_DELAYED_COORDINATES.md) | 制表只用有限生成，首个失败若为集合型则不用修正 |
| 弱覆盖最后的矛盾怎样在模型内数出来 | [低迹与共同后继](MS_LOW_TRACE.md)、[短值函数](MS_LOCAL_COVERING.md) | 集合型用缺失理论的两个界，高度型回拉同一个参数，再在原模型中读取有限支撑的表 |
| 怎样安排两次比较以免循环 | [首次失败之前和之后](MS_ORDER.md) | 先用较早坐标的策略，再构造中间商的比较图。最后分别传递两种坏性 |
| 没有可数闭包时怎样压缩反证 | [小壳和低表的回拉](MS_PULLBACK.md) | 处理商不良基的情形，给出高度型的共同低段和两张方向不同的因子图 |
| 商良基而有坏迭代时怎样避免在商上凝聚 | [可数反例的真例表](MS_POSITIVE_DIAGRAM.md) | 候选推导。由[可数化时的分支选择](MS_BRANCH_ABSOLUTENESS.md)取得反例，反射低表，再用[两根复制](MS_TWO_ROOTS.md)拉回策略。限于正则高度以内的单树 |
| 怎样防止压扁以后的复制越过目标序列 | [第三型自然长度的像](MS_TYPE3_SHIFT.md) | 在原表中增加一次比较，再沿后继、极限保持不等式 |
| 共尾以后如何取回集合型下方模型 | [恢复生成参数与两个满同构](MS_SET_PULLBACK.md) | 先用[两个共尾度](MS_REPAIR_BOUNDS.md)排除首次失败的修正，再用普通前鼠壳定理 |
| 能否不选最小坏模型 | [集合型的直接比较](MS_DIRECT_COMPARISON.md) | 候选推导。在共用后继时按来源辨认末模型，以低片段的对角化处理不同界 |
| 有最大基数的背景怎样结束反证 | [高度型的比较与重选](MS_WEASEL_COMPARISON.md)、[两种下降](MS_TERMINATION.md)和[最后一次复制](MS_LAST_COPY.md) | 只重启完整初段。换根时降低低坐标像的上界，同根截短时降低构造阶段。最后先在真实阶段求值再回溯 |
| 换背景时如何认出同一份记录 | [传递初等子结构与有限指派](MS_RECORD_REALIZATION.md)、[复合支撑](MS_DELAYED_COORDINATES.md) | 固定背景高度作删点递归。用两次认证合并第三型内部行和后续回跳的求值，到最后才反向选择 |
| 同一节点的两个初段怎样送回背景 | [回溯](MS_RESURRECTION.md)、[两种单步改选](MS_CHANG_TRACE.md) | 先取共同段，再选保留主图或备用坐标。仍依赖 MS 索引的认证及凝聚 |
| 多根树的整轮选择怎样接到下一轮 | [可数树的递推](MS_SURVIVAL.md)、[极限分支](MS_MULTI_BRANCH.md) | 区分必须保留指定分支与只需同一被动末模型的场合 |
| 修正根和中间比较的备用根从何处得到 | [各批实际来源](MS_JOINT_SOURCES.md)、[特殊树的放大](MS_ENLARGEMENT.md) | 核对有限修正、回跳坐标与供体多测子集的第一步，仍用 MSS 的片段与次数计算 |
| 扩张子在供体模型顶端时怎样把片段码送回原模型 | [零次超幂的截面回拉](MS_FRAGMENT_CODE.md) | 候选推导。从单模型正规树的贴近性出发，避开 2019 年指出有缺口的 MSS Claim 3 |
| 无 Woodin 分支哪里第一次出现偏满射 | [首次坍缩与投射](MS_FIRST_COLLAPSE.md) | [低函数名字](MS_ACTIVE_NAMES.md)解释第三型的原始谓词，以首个缺失子集确定次数 |
| 如何跳过方阵生成 | [从首次坍缩到可逼近性](MS_APPROACHABILITY.md) | 逐站部分图给出低截面，再以[首次出现的行号](MAD_DEADLINE.md)重编号 |
| 若仍想沿用原文的提升分类 | [只在孤立指标读取超幂](MS_DEADLINE.md) | 候选推导。保留普通凝聚，绕开中间超幂的第三型补全 |
| 若还要得到完整弱方阵 | [一次因子分解重算截面](MS_TRACE_LISTS.md) | 候选推导。保留第三型补全，在给定积点按有限参数制表 |
| 原稿若要宽度一，怎样只留一行 | [索引转换](MS_INDEX_TRANSLATION.md)、[普通可迭代性](MS_ORDINARY_ITERATION.md)、[局部凝聚](MS_LOCAL_SQUARE.md)、[缩短序型](MS_WIDTH_ONE.md) | 已有从单树到各真段的候选证明。仍使用 Jensen 的完整可迭代性定理 |
| 原鼠上的选择如何沿各行传递 | [除子小段](MS_DIVISOR_HULL.md)、[公式与投射换算](MS_PROTO_FORMULAS.md)、[一次普通凝聚](MS_PROTO_CONDENSATION.md)、[低迹共同界](MS_DOMAIN_CLOSURE.md)、[正反判定表](MS_DIVISOR_TESTS.md)、[选取的稳定性](MS_DIVISOR_TAIL.md) | 只对这里出现的 A 型及被动段作推导。使用 Zeman 的参数普遍性和凝聚，保留 SZ 的分型 Łoś 定理、插值及广义见证判据 |
| 排程条件还能弱到哪里 | [截止前命中及包含式](MAD_DEADLINE.md) | 与 $P(\mathfrak s,\omega_1)$ 的等价、单个上端点与提前读取 |
| 问题 10.1 还能加什么限制 | [商代数分裂数](MAD_COLUMN_SPLITTING.md)、[同步取列](MAD_SIMULTANEOUS_COLUMNS.md) | 前者让块搜索在 $\aleph_\omega$ 以内分裂，后者从假想反例得到同时增宽的可数子族。没有在 ZFC 中排除全部取值 |
| 问题 10.2 的反例对每个分裂族有什么要求 | [分裂计数与子列](MAD_SLOW_SPLITTING.md) | 同一无限集上每个预置切集都有一侧慢于全部预置速度，速度族可任取小于 $\mathfrak b$ 的大小 |
| 怎样喂给论文的排程 | 本篇 §§1–5 | 计数、正则前驱列表和分情形收尾 |

“已有”指当前源码中有对应声明。“纸面推导”指文中写出了证明，但这些新增步骤没有 Lean 核验。特别是有限项图的论证属于待检验的新方案，不能把这几篇笔记当作已经完成形式化的证明。下一轮最应优先检验的是[低返回与限制](DJ_EM_DIAGRAM.md)及[高层返回运算的保持](DJ_MOUSE_LIFT.md)。若只取排程，[短列表 §9](DJ_SINGULAR_LISTS.md) 已可绕开第零级以下的弱坍塌。较高等级的有限支撑类型计数仍用该篇 §6.2。

## 1　论文在可测基数分支实际用了多少覆盖

令 $W$ 是同一背景 $V$ 中的传递真类内模型，含全部序数、满足 ZFC 和 GCH。以下只用
$$
 \forall x\subseteq{\rm Ord}\quad |x|^V=\aleph_0
 \ \Longrightarrow\
 \exists y\in W\quad x\subseteq y,\quad |y|^V\le\aleph_1^V .
 \tag{1}
$$
在无可测基数内模型时，取 $W=K_{\rm DJ}$。[`dj_core_zfc_gch_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreGCH.lean) 已给出模型论部分；[覆盖主文](DJ_COVERING.md)的目标 (C) 在 $\mu=\aleph_1^V$ 处给出式 (1)。原文献中的相应结论是 [Mitchell，Theorem 1.2 及其前段](https://people.clas.ufl.edu/wjm/files/covering.pdf#page=3)。

设 $\rho$ 不可数，$\operatorname{cf}^V\rho>\omega$。记
$$
 k(\rho)=\operatorname{cof}([\rho]^\omega,\subseteq).
$$
这里 $[\rho]^\omega$ 取恰可数无穷的子集。证明 $k(\rho)=\rho$。

**第一步，候选数。** 每个 $\alpha<\rho$ 对应一份真实集合 $\mathcal P^W(\alpha)$。$V$ 的基数在 $W$ 中仍是基数，因为见证塌缩的双射会向上传输。若 $\alpha$ 无限，令 $\xi=|\alpha|^W<\rho$，则
$$
 |\mathcal P^W(\alpha)|^W=(\xi^+)^W\le\rho .
$$
见证单射属于 $W$，在 $V$ 也成立。有限 $\alpha$ 直接计数即可。用 $V$ 的替代与选择合并各行，取
$$
 \mathcal A=\{y:\exists\alpha<\rho\ (y\in\mathcal P^W(\alpha)),\
           \aleph_0\le|y|^V\le\aleph_1^V\}.
$$
有 $|\mathcal A|^V\le\rho$。并不要求 $\mathcal A\in W$。用仓库的 `Im_class_d` 时，从内部幂集向背景的读法是 $y\subseteq\alpha$ 且 $y$ 属于该类，用类的定义式在 $\mathcal P^V(\rho)$ 上分离即可。

**第二步，细化每个候选。** 若 $|y|^V=\aleph_0$，取单元素族 $\{y\}$。若 $|y|^V=\aleph_1$，在 $V$ 中取双射 $e_y:\omega_1\to y$，取 $\{e_y[\xi]:\omega\le\xi<\omega_1\}$。任意可数无穷子集的逆像都被某个 $\xi<\omega_1$ 严格界住，故此族在 $[y]^\omega$ 中共尾。选择这些图的地方是 $V$，不用 $(\omega_1)^W=\omega_1^V$。

**第三步，共尾与下界。** 给定 $x\in[\rho]^\omega$，取 $\alpha<\rho$ 使 $x\subseteq\alpha$，用式 (1) 得 $z\in W$，再令 $y=z\cap\alpha\in W$。这样 $y\in\mathcal A$，第二步的一行覆盖 $x$。合并的行数至多 $\rho\cdot\aleph_1=\rho$。反过来，任意共尾族的并等于 $\rho$，因为每一点均可扩成一个可数无穷集。若族大小为 $\xi<\rho$，其并至多 $\xi\cdot\aleph_0<\rho$，矛盾。

**可再削弱的输入。** 上述证明只用“每一行的候选数至多 $\rho$”和式 (1)。在真实实例中由 $W$ 的 GCH 提供前者。没有使用任何后继基数正确性。

## 2　相遇族与极限处的例外

$H_\theta(\rho)$ 表示存在至多 $\rho$ 个可数子集，使每个 $\theta$ 元子集都与其中某个集合有无限交。

若 $\operatorname{cf}\rho>\omega$，对任何 $X\in[\rho]^{\aleph_1}$ 取可数无穷子集，再用 §1 的共尾族。若 $\operatorname{cf}\rho=\omega$，在 $\rho$ 中取共尾的不可数后继基数列 $\rho_n$。对每个 $\rho_n$ 用前一种情形。对 $X\in[\rho]^{\aleph_1}$，若全部 $X\cap\rho_n$ 可数，$X$ 也可数，矛盾。取各族之并即可，大小至多 $\rho$。于是所有 $\rho\ge\aleph_1$ 都有 $H_{\omega_1}(\rho)$。这里没有声称对可数共尾度的 $\rho$ 也有 $k(\rho)=\rho$。

对论文命题 9.1(iii)，任一共尾度为 $\omega_1$ 的极限基数 $\gamma$ 以下都有共尾多个不可数后继基数 $\rho$，每个都满足 $k(\rho)=\rho$。所以该命题的例外集 $E$ 是空集，所求退降单射是空图。无需再为例外点安排互不相交的时段。

## 3　引理 7.2 的真正输入

对 $\lambda>\aleph_1$ 记 $\nu=\lambda^+$。只需在每个极限 $\beta<\nu$ 给出一个至多 $\lambda$ 个短 club 的列表 $\mathcal C_\beta$，使每个 $\operatorname{cf}\gamma=\omega_1$ 的 $\gamma<\nu$ 有一个 club $C\subseteq\gamma$ 满足
$$
 \operatorname{otp} C\le\lambda,\qquad
 \beta\in\operatorname{acc}(C)\ \Longrightarrow\ C\cap\beta\in\mathcal C_\beta .
 \tag{2}
$$
这里“短”指序型上界。列表不必在所有点非空。强方阵取单元素列表，弱方阵取已有各行。式 (2) 是原稿引理 7.2 的输入。若重做它的证明，用[单上端点取值](MAD_DEADLINE.md)或[允许截面晚出现](MS_APPROACHABILITY.md)就可以不再要求式 (2) 的逐积点相容性。

### 3.1　正则前驱直接取行

以下一步可直接接在仓库已有的 Shelah 归纳之后。设 $\lambda$ 正则。由 [`oc_small_ordinals_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareDirect.lean) 取小共尾度集 $T$，由 [`oc_shelah_filtration_table_l`](../YesMetaZFC/SetTheory/Ideal/ClubFiltrationTable.lean) 取 $G$。对每个 $i<\lambda$，只保留参数 $\chi=\omega_1$ 的一张 [`oc_shelah_candidates_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareRun.lean) 候选函数 $H_i$。定义
$$
 \mathcal C_\beta=\{H_i(\beta):i<\lambda,\quad
       H_i(\beta)\text{ 是 }\beta\text{ 中的 club 且序型}\le\lambda\}.
$$
它的大小显然至多为 $\lambda$。

给定 $\operatorname{cf}\gamma=\omega_1$，有 $\gamma\in T$。由 [`oc_shelah_ready_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareInduction.lean) 得一 club $E_\gamma\subseteq\lambda$。沿 $E_\gamma$ 严增连续地取 $\omega_1$ 项，其上确界 $i<\lambda$ 仍属于 $E_\gamma$，且 $\operatorname{cf}i=\omega_1$。按 [`Oc_shelah_ready_d`](../YesMetaZFC/SetTheory/Ideal/ClubSquareAlign.lean)，$C=H_i(\gamma)$ 为 club，并且
$$
 C=\gamma\cap\bigl((D\cap T)\cup\operatorname{acc}(D)\bigr),
 \qquad D=G(\gamma)(i),\quad |D|<\lambda .
$$
将每个积点 $\xi$ 送到 $\operatorname{otp}(D\cap\xi)$，不同积点给出严格递增的秩。故积点至多 $|D|+1$ 个，$|C|<\lambda$，从而 $\operatorname{otp} C<\lambda$。由 [`Oc_shelah_good_d`](../YesMetaZFC/SetTheory/Ideal/ClubSquareGood.lean)，对每个积点 $\beta$，$H_i(\beta)=C\cap\beta$ 仍为 club，且序型不增，所以它通过了列表筛选。得到式 (2)。这一证明无需为所有小共尾度同时挑选一族全局相容的分片。

### 3.2　列表怎样保证截止期

设 $X\subseteq\lambda^+$ 的序型为 $\omega_1$，$\gamma=\sup X$。若末段进入一个 $\lambda$ 长的块且 $\gamma$ 不超过该块的末端，用块内排程。余下情形的块边界在 $\gamma$ 中闭无界。

对每个 $u<v<\lambda^+$ 预选 $[u,v)\hookrightarrow\lambda$。按 $C$ 的枚举把一点编码为它所在间隔的索引和间隔内编码，首点之前另加标签，再用固定配对注入 $\lambda$。当 $\beta\in\operatorname{acc}(C)$ 时，$\beta$ 以下每一点的两端点和索引未变，故
$$
 e_{C\cap\beta}=e_C\!\upharpoonright\beta .
$$
用 $H_{\omega_1}(\lambda)$ 取一个可数表 $h$ 与 $e_C[X]$ 有无限交。选取对应的可数无穷多个原点，它们的上确界低于 $\gamma$。在其上取同时为积点和块边界的 $\beta$，使 $\beta+\lambda<\gamma$。这是两个 club 的交，再往后还可取更大的边界。于是预置的 $e_{C\cap\beta}^{-1}[h]$ 含上述所有原点。每块至多有 $\lambda$ 个列表选择、$\lambda$ 个 $h$、每表可数多个序数初段及每段 $\aleph_1$ 个测试，总数至多 $\lambda$。放在该块内严格晚于 $\beta$ 的预留位置即可。这给出论文要求的“高于表且早于截止点”两个严格不等式。

## 4　Woodin 与可测基数的方向

在仓库中使用 `Im_class_d` 所需的定义性及秩截面，可由[序数关系归约](INNER_MODEL_RANK_CODE.md)实作。

仓库 [`Woodin_d`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 采用不可达 $\Delta$ 上的 $A$-strong 刻画。给每个 $A\subseteq V_\Delta$，同一个 $\kappa<\Delta$ 对每个 $\nu<\Delta$ 提供带谓词初等图，保持 $V_\nu$ 上的谓词迹，且 $j(\kappa)>\nu$。可对照 [Welch，定义 4.5、定理 4.6](https://research-information.bris.ac.uk/ws/files/75684898/tutorial4_June2014.pdf#page=23)。原文献若从别的 Woodin 定义进入，仍须证明相应翻译。

在有这种 $\Delta$ 的那个内模型中，任取 $\alpha<\Delta$。用 [`woodin_measurable_above_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean) 得到 $\alpha<\kappa<\Delta$ 和该内模型自己的可测性见证。取一次即够。用同一载体、同一嵌入和同一 ZFC 证书，便得到 [`Im_measurable_d`](../YesMetaZFC/SetTheory/InnerModel/MeasurableClass.lean)。若经过两层内模型，用同文件的 `up_l` 合成。没有把内模型的超滤直接当作背景幂集上的超滤。因此
$$
 \text{没有可测基数内模型}\ \Longrightarrow\
 \text{没有 Woodin 内模型}.
$$
原论文从这里使用[弱覆盖和强方阵](MS_SQUARE.md)。若保留较强的无可测内模型假设，则还可使用[奇异前驱的直接构造](DJ_SINGULAR_LISTS.md)。直接构造不能在较弱的无 Woodin 假设下照搬。

## 5　回到推论 1.5

下列 A、B、C、命题 8.1 和命题 9.1 均指原论文的结果，本篇只还原内模型输入及其接法。记 $\tau_0=\aleph_{\omega_1}$。

### 任意高度，无可测基数内模型

| 基数关系 | 使用的结果 | 条件核对 |
|---|---|---|
| $\mathfrak b=\aleph_1<\mathfrak s$ | 命题 9.1 | §2 给出相遇和空例外集，正则前驱用 §3.1，奇异前驱用[直接构造](DJ_SINGULAR_LISTS.md)或 §4 的文献路线 |
| $\mathfrak b=\mathfrak s$ | 定理 A(a) | 不用任何额外相遇假设 |
| $\mathfrak s<\mathfrak b$ | 定理 A(b) | 取 $\theta=\aleph_1$，用 $H_{\omega_1}(\mathfrak s)$ 及论文 §2 的 $\aleph_1<\mathfrak n(\omega^*)$ |
| $\aleph_1<\mathfrak b<\mathfrak s$ | 定理 B | 同取 $\theta=\aleph_1<\mathfrak b$，对每个 $\mathfrak b\le\rho<\mathfrak s$ 使用 §2 |

每行都给出 $P_{\mathfrak c}$，故也给出 $P$。逆否命题是 $\neg P$ 推出存在带可测基数的真类内模型。不能单凭 $\neg P_{\mathfrak c}$ 和 $P_{\mathfrak c}\Rightarrow P$ 推出 $\neg P$。

### $\mathfrak c\le\tau_0^+$，无 Woodin 内模型

对 $\mathfrak s<\tau_0$，若 $\mathfrak s\le\mathfrak b$ 用推论 1.2。若 $\mathfrak b<\mathfrak s\le\tau_0$，$\mathfrak b=\aleph_1$ 时用奇异前驱列表和推论 9.2 的排程，$\mathfrak b>\aleph_1$ 时用命题 3.1(ii) 和定理 B。因此剩下两种端点。

* $\mathfrak s=\tau_0\le\mathfrak b$。因为 $\operatorname{cf}\tau_0=\omega_1<\tau_0$ 而 $\mathfrak b$ 正则，必有 $\tau_0<\mathfrak b$。由连续统上界得 $\mathfrak b=\mathfrak c=\tau_0^+$，用论文文献 [7]。
* $\mathfrak s=\tau_0^+$。此时 $\mathfrak s=\mathfrak c$ 且 $\mathfrak c$ 正则，命题 8.1 给出 $P$。这一行无需推出 $P_{\mathfrak c}$。

取逆否即得所需的 Woodin 内模型下界。这里不用任意高度分支中从可测基数假设推出的 $k(\rho)=\rho$。

## 6　从纸面证明进入仓库

下表按证明依赖区分已有声明、这批笔记的候选推导和仍要建立的基础定理。引用文献可以完成数学上的应用。在仓库内移植时，文献编号本身不能充当 Lean 证明。

| 目标 | 已有切入点 | 本次推导落在哪里 | 仍需的数学输入 |
|---|---|---|---|
| 无可测内模型下的覆盖 | [dj_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean) | [固定谓词](DJ_PREDICATE_LIFT.md)和[活动提升](DJ_MOUSE_ACTIVE.md)排除正则大小的反例，再以小集族归约奇异大小 | 覆盖定理已形式化 |
| 无 Woodin 内模型时只求推论 1.5 | 共用 Jensen 层、秩段及谓词计算 | [两轮覆盖](MS_COVER_ROUTE.md)只要一个正确后继，再用[可提前出现的截面](MS_APPROACHABILITY.md)接排程 | MS 前鼠、次数超幂、比较、坚实性和凝聚。两次认证各自需要[全体实数和子列的范围](MS_CERTIFICATION.md) |
| 原稿引理 9.3 的内部方阵 | [传输](../YesMetaZFC/SetTheory/Ideal/CardinalSquareTransfer.lean)及[无贯穿](../YesMetaZFC/SetTheory/Ideal/CardinalSquare.lean)已有声明 | [索引转换](MS_INDEX_TRANSLATION.md)后以[两种行](MS_SQUARE_ROWS.md)和[参数稳定性](MS_DIVISOR_TAIL.md)得到闭尾，再按[成功编号](MS_WIDTH_ONE.md)缩短 | Fuchs 的模型和策略翻译，Jensen 3.8.18，Zeman 9.2.15、9.3.1–2，SZ 的分型超幂、插值与直极限。方阵的额外统一可定义性不在目标中 |

本轮采用的原鼠推导有一条容易混淆的先后关系。先以[截面对角化](MS_DIVISOR_HULL.md)认出给定除子的小段。对插值产生的**新**结构，[式 (5) 的移位](MS_PROTO_CONDENSATION.md)先给良基性，再由[公式换算](MS_PROTO_FORMULAS.md)确定投射。此时可用普通凝聚的第一部分得到坚实性，之后才可比标准参数、认出健全性并使用凝聚分类。最后[两张判定表](MS_DIVISOR_TESTS.md)只比较同一个有界问题的答案。问题 10.1 和 10.2 的附加条件都不参与这条证明。

覆盖定理的三个入口是 [dj_regular_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringRegular.lean)、[Dj_core_d.cover_l 和 dj_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean)。它们分别覆盖正则大小、任意不可数大小的 $K$ 集合的外部子集、任意不可数大小的序数集。 从正则大小覆盖已推出[奇异性与后继正确性](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringSuccessor.lean)，即[局部列表 §1](DJ_SINGULAR_LISTS.md) 的起点。

要保留原论文完整的引理 9.3，可直接用 Schimmerling–Zeman 2001 的定理。若要展开构造，[按成功输入缩短序型](MS_WIDTH_ONE.md)给出较短的相容化证明，迭代规则的换算见[展开树](MS_COLUMN_TREE.md)和[极限分支](MS_COLUMN_LIMIT.md)。若只证明无 Woodin 分支的应用，按[两轮覆盖](MS_COVER_ROUTE.md)、[首次坍缩](MS_FIRST_COLLAPSE.md)、[提前出现的截面](MS_APPROACHABILITY.md)、[排程](MAD_DEADLINE.md)推进。[来源篇 §§6–7](MS_JOINT_SOURCES.md)分开处理两批延续与多次重选。高处选行的[直接比较](MS_OPENING_SLICE.md)只处理本题的首个缺失截面。原书定义及反向改选所依赖的输入见[主线 §6](MS_COVER_ROUTE.md)。
