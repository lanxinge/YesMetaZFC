# 从旧层的序数编号到后继基数截面

本篇给[首次坍缩](MS_FIRST_COLLAPSE.md)、[低函数表示](MS_ACTIVE_NAMES.md)、[长商的低段](MS_DERIVED_LOW.md)及[分支检验](MS_BRANCH_TEST.md)统一低段计算。对照 Dodd *The Core Model* §§2–3，特别是书页 15–20、22–24，及 Zeman *Inner Models and Large Cardinals* §§1.1–1.2，书页 1–8。前者的 RA 公理还安排一整族小枚举。这里只证明后者在指定序数上的坍缩形式同仓库单步定义的关系。

## 1　哪些集合可以在同一宏后继取得

下文 $J_\theta$ 以**实际序数高度**为下标，$\theta$ 非零极限。若按宏层号 $\alpha$ 编号，则 $\theta=\omega\cdot\alpha$。写 $J_\theta^+$ 为下一宏层，即高度 $\theta+\omega$ 的层。对有序微层写 $S_\xi$。用标准的相对 Jensen 递归，先在被动层级工作。额外的可顺从谓词在给定集合上取迹，不能任意用它重造早期层。

用到三个基本事实。各微层传递，宏层对固定 rud 运算封闭，给定一个集合并指定其谓词迹后，固定一阶式相对化到这个集合是有界计算。特别地，在 $J_\theta$ 上以其层级谓词定义的 $J_\theta$ 子集属于 $J_\theta^+$。将公式中所有量词限到 $J_\theta$ 后作有界分离即可。若另有顶行，须由该宏后继实际并入的行码读取它。不能把「前驱上任意外加谓词的可定义子集都在后继」当作这一步的含义。

还有两份递归资料。一个微层及其全部较早历史用有限的后继核对和极限取并识别。规范序在旧序之后按运算号和最小输入元组排列新增元素。给定一个已出现的元素，在含它的微层里已有其序初段和相应序图，越过该微层时可作为集合使用。相关的局部结论见 Dodd Lemmas 2.22–25 及仓库的[有序微层](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMacro.lean)。以下只在更大载体中把整个旧层及其迹作为集合界。

## 2　不用假定任意高度对 Gödel 配对封闭

**引理 2.1。** 对每个无限极限序数 $\theta$，在 $J_\theta^+$ 中有 $\theta^2$ 到 $\theta$ 的单射，也有 $\omega\times\theta^{<\omega}$ 到 $\theta$ 的单射。

**证明。** 按最大坐标、第一坐标、第二坐标的次序枚举序数对，记 $p(\xi)$ 为第 $\xi$ 对。两个坐标均不超过 $\xi$。先证若 $\xi$ 是一层中的序数，则 $p\restriction\xi$ 也在该层。成功段的判定为保序单射且值域向下闭，在给定坐标以前的所有前驱可在相应方块中核对。后继步添尚未取到的最小对，两个坐标至多为当前下标。若 $\lambda$ 是极限，在 $J_\lambda$ 内以「某个已经通过判定的更短段含此项」定义图。按归纳，每个严格早于 $\lambda$ 的位置都已被某个这样的段覆盖。全图在 $J_\lambda^+$ 中由 §1 取得。于是对 $\lambda$ 后有限步也可逐次续写。此为 Dodd Lemma 2.28 及 [ja_en_local_l](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrdinalEnumeration.lean) 所用的局部归纳。

现在若 $p[\theta]=\theta^2$，取逆图。否则遗漏的最小对有最大坐标 $\gamma<\theta$。所以 $p\restriction\theta$ 给出 $\theta$ 到 $(\gamma+1)^2$ 的单射。$\gamma+1$ 不可能有限。写 $\gamma+1=\eta+n$，$\eta$ 非零极限，$n<\omega$。将新加的 $n$ 项放在最前面，把自然数部分后移 $n$ 格，其余不动，就有 $\gamma+1\hookrightarrow\eta$。按 $\theta$ 的强归纳，$\eta^2\hookrightarrow\eta$ 的图在 $J_\eta^+\subseteq J_\theta$ 中。因此在 $J_\theta^+$ 中有
$$
 \theta\hookrightarrow(\gamma+1)^2\hookrightarrow\eta^2\hookrightarrow\eta .
$$
将这个单射逐坐标用于 $\theta^2$，再用同一张 $\eta^2\hookrightarrow\eta$ 的图即可。整个构造没有假定 $p[\theta]$ 对每个极限 $\theta$ 都填满方块。对照 [ja_square_into_l](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrdinalCompression.lean)。

固定所得配对单射。对有限串逐项配对，最后编码长度和初始自然数标签。计算中的各中间值小于 $\theta$，故每份有穷历史在 $J_\theta$ 中。即使配对图本身只在宏后继中，也能以 $J_\theta$ 为历史搜索界，按有界分离构成统一图。$\square$

当 $\theta$ 还是更高层 $M$ 的基数，遗漏对的情形会给出 $M$ 内向较小序数的单射，故不可能。这才允许在这种基数上直接采用普通 Gödel 配对。

## 3　把高度换成整个旧层

在 $J_\theta$ 上取统一的有限序数名字。对一个元素，沿它首次出现的基本运算回溯，每次将旧层本身记为带层号的常量，其余旧参数继续回溯。出现次序严格下降，每步有限分叉，所得名字有限。把语法树编成自然数，层号编成有限序数串。用规范层级历史以及有限求值记录核对，结果唯一。也可直接用 Dodd Lemmas 2.33–36 的统一一级 Skolem 枚举。高度恰为 $\omega$ 时用遗传有限集的有限树码。于是一个固定公式给出
$$
               h:\omega\times\theta^{<\omega}\rightharpoonup J_\theta
               \quad\text{满射}.
$$
所有输入输出都在旧层内，故图在 $J_\theta^+$。在下一层按 §2 取每个元素最小的成功序数码，得到
$$
                         e_\theta:J_\theta\hookrightarrow\theta .
 \tag{3.1}
$$
这里选最小值只需在 $\theta$ 中搜索。这张图的形成不要求 $J_\theta$ 满足替代。

假设 $\kappa<\theta$ 且在 $J_\theta^+$ 出现新的 $\kappa$ 子集。则在这一个后继中
$$
  \exists f:\kappa\twoheadrightarrow\theta
       \quad\Longleftrightarrow\quad
  \exists g:J_\theta\hookrightarrow\kappa .
 \tag{3.2}
$$
左向右，按 $f$ 取最小原像再与 $e_\theta$ 复合。右向左，限制 $g$ 到旧层的序数部，反向取值，未用的输入补 $0$。当 $\kappa\ge\theta$ 时，右侧由 (3.1) 直接成立。空起层的单射取空图。因此 Zeman 的逐层可接受性在同一组宏后继上给出仓库的 [Ra_accept_step_d](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateAcceptability.lean)，反向也成立。这个结论比较的是两个数学条件。一个具体 MS 序列如何编码为仓库的一元谓词，仍须核对它在宏后继上的读法。

## 4　基数以下的对子集封闭性

设 $M$ 为可接受的 Jensen 结构，$\lambda\in M$ 是其无限基数。在 $M$ 内有 $\lambda>\omega$ 时，$\lambda$ 为更早宏层高度的极限。它不可能是后继序数，也不能是 $\eta+\omega$，其中 $\eta$ 为无限极限序数。后一种情况把两条自然数列分别放入偶、奇位置，其余逐点固定即在 $M$ 内压小 $\lambda$，参见 [ja_tail_into_l](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrdinalCompression.lean)。

**低子集引理。** 若 $u\in J_\lambda$、$x\in M$、$x\subseteq u$，则 $x\in J_\lambda$。

取较早的 $J_\theta$ 含 $u$，由 (3.1) 在 $J_\lambda$ 中把 $u$ 编号到 $\theta<\lambda$。若 $x$ 的码不在 $J_\lambda$，它首次出现的宏后继之前已有高度至少为 $\lambda$ 的载体。由 (3.2) 把该载体单射到 $\theta$，违反 $\lambda$ 的基数性。将低码按原编号解回即得。$\lambda=\omega$ 时直接用有限集。这个论证只用 $x$ 属于 $M$，不要求 $M$ 有 $u$ 的幂集。仓库的序数域版本见 [ra_acceptable_subset_l](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateAcceptability.lean)。

特别地，若 $\lambda=\kappa^+$ 在 $M$ 内存在，则 $M$ 的所有 $\kappa$ 子集都在 $J_\lambda$ 中。整个族可在 $M$ 中由 $J_\lambda$ 上分离取得。由 (3.1) 其大小至多 $\lambda$。正是这里可以使用低层的 GCH 计数，不能把它用到没有内部后继的最大基数上。

## 5　后继处为何能作替代

令 $\lambda=(\kappa^+)^M$，$\kappa$ 无限。先证在 $M$ 中不存在 $g:D\to\lambda$ 共尾，$D\subseteq\kappa$。每个 $0<\xi<\lambda$ 都有从 $\kappa$ 到 $\xi$ 的满射，其图是 $J_\lambda$ 中一个已知积集合的子集，由 §4 可在 $J_\lambda$ 中找。因 $J_\lambda$ 及其规范序是 $M$ 内对象，可在 $M$ 中以它为界同时选出第一张 $f_\xi$。若 $g$ 共尾，则 $(s,t)\mapsto f_{g(s)}(t)$ 补默认值后才用 §2 的配对，便压小 $\lambda$。

由此，若 $x\in M$，$x\subseteq J_\lambda$，且 $x$ 在 $M$ 中大小至多 $\kappa$，则 $x\in J_\lambda$。对每个枚举值取首次容纳它的微层号。层级是 $M$ 内在 $J_\lambda$ 上可读取的一份历史，故这些层号组成一张 $M$ 内的小域图，值域有共同界。于是 $x$ 是一个较早集合的子集，应用 §4。

对 $J_\lambda$ 上的每个固定公式，在 $M$ 中相对化到该集合得到分离。若需收集见证，在 $M$ 内用该集合的规范序逐点选第一个。输入集在 $J_\lambda$ 中，已能用至多 $\kappa$ 个位置编号，故所选图也是 $J_\lambda$ 的一个大小至多 $\kappa$ 的子集。由上段它属于 $J_\lambda$。因而得到带集合收集和良序选择的 $\mathrm{ZFC}^-$。对额外谓词的同一证明要求其在 $J_\lambda$ 上的迹是 $M$ 中的集合，不能自动加入从外面指定的谓词。

## 6　遗传大小的精确界

对内部无限基数 $\lambda$，有
$$
 J_\lambda=H_\lambda^M .
$$
这里可把「遗传大小小于 $\lambda$」读成存在含该对象的传递集合及其到较小序数的单射。向右用更早的传递层和 (3.1)。向左若失败，取最小的基数反例。极限基数的情形可把给定的遗传大小界提高到某个严格较小的后继基数，$\omega$ 用遗传有限集。故只余 $\lambda=\kappa^+$。在给定的传递小集合中取隶属极小的遗漏对象 $x$，则 $x\subseteq J_\lambda$ 且 $x$ 的大小至多 $\kappa$，由 §5 即矛盾。

这个结论涉及**内部基数**。当一处只知 $\lambda$ 恰为高度，应分别核对所需的封闭性。比如[导出长商](MS_DERIVED_LOW.md)从另一侧的真实 $W_0$ 取得 $J_\lambda$ 的替代，[首次坍缩](MS_FIRST_COLLAPSE.md)在高度处只用序数值域的有界性。不能由「恰好到 $\lambda$」直接套用 §5。
