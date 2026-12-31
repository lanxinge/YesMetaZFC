# 组合实验的纸面审查记录

2026 年 12 月 27 日。审查对象是[本辑](README.md)中的五篇正文。主审复查中间模型和类高度论证，另外三份独立意见分别覆盖中间模型、树与侧条件、共尾度。此次未改动五篇原稿，也没有新增形式化。以下均属内部纸审。

## 结论排序

| 研究稿 | 纸面判断 | 值得单独核验的新意 |
|---|---|---|
| [非平稳支撑](NonstationarySupports.tex) | 未发现推翻 A、B 的反例。须明确地参数和切片编码。 | 同时得到下端 Ord 链条件、中间层完整类选择、全序数依赖类选择和非单生成。一般理想的共同上界判准。 |
| [相干树](CoherentTrees.tex) | 联合取值、函数决定与未来可加枝的三种测试通过纸审。分类有一处交叠。 | 小元组决定所有后续可行值，当且仅当保高度的后续扩张仍能补枝。尤其看定理 4 的必要方向。 |
| [俱乐部与树族](ClubTests.tex) | 未发现主要结论的致命错误。须改一处强弱判断，补极限步。 | 同一族在 CH 下兼具最大规模、全局无平稳反链、平稳层分离和任意子族独立特殊化。 |
| [共尾序列](CofinalReadings.tex) | 块长与矩形染色假设分明时推导成立。单份力迫的问题 5.7 未解决。 | 任意两个把同一旧正则不可数基数的共尾度降到可数的集合力迫，统一用相对次序读出 Cohen 实数。 |
| [真类高度](ClassHorizons.zh.md) | 两侧使用的稠密类不同。宜用显式类名字补齐失败证明。 | 同一误差树在一整列背景中的稠密子树序型，及行、列信息对两种支撑的不同影响。 |

## 中间模型主稿

[AFG 作者版第 17 页](https://victoriagitman.github.io/files/BooleanCompletions.pdf#page=17)规定单生成所用的是带参数的一阶定义。[第 24–25 页定理 5.6、5.7 与问题 5.8](https://victoriagitman.github.io/files/BooleanCompletions.pdf#page=25)区分了具类选择的一般反例和失去类选择的 Ord 链条件反例。[综述问题 8.6](https://victoriagitman.github.io/files/ClassForcing.pdf#page=13)以相反方向问同一件事。文稿若成立，只计一个相对一致性结果。外部强不可达基数用作充分假设，树的链条件在下端结构里计算。

1. **第 85–94、187、200、237、261 行。** 明写历史的每个有效切片都有标记，哪怕它编码空类。否则裸配对不能区分空历史和一个空回答。可采用 [AFG 第 4 页](https://victoriagitman.github.io/files/BooleanCompletions.pdf#page=4)的约定，或在每个切片标记存在，再用另一标签存值。对非法历史指定平凡输出。
2. **第 97–139 行。** 保留带高度的原偏序。若取分离商，应先拉回泛滤。单点检验中的 $R,S$ 同属地模型。若允许新的 $R$，取两侧等势且无界的旧 $S$、旧双射 $h:S\to\kappa\setminus S$，令 $R=\{i\in S:x(h(i))=1\}$。虽然 $R\subseteq S$，其定义域已经泄露被删的一半，原判准的宽读法错误。
3. **第 151–198 行。** 逐个参数由同一支撑上的投影码读出。类量词在外部集合宇宙中遍历整个中间类域，该类域作为集合在有限翻转下不变。删去有界位置后重新在全部可用码中选第一个有效值。可变的是见证，固定的是原条件和公式。再对地模型里预选的支撑列取对角并。这里没有预设中间结构的类选择。
4. **第 203–286 行。** 任何一个生成元或候选泛滤均落在某个 $V[x_S]$。以它求值的所有地名都在该子扩张内，而支撑外有无界的新读数。单个生成元与任意一整列合法见证的量词次序不同。若谈两个理想的并，允许并生成的理想为全幂集。短长度分离只在这族模型中陈述。

## 其余各篇的具体修改

- **相干树第 270–288 行。** 第三种情形显式排除已经有枝，否则与第一种重叠。第 212–246 行保留序型小于原 $\kappa$ 的论证，较小基数可能在外模型坍塌。
- **俱乐部第 81 行。** 在 ZFC 下，从平稳多层的避关系集合逐层选一对即可得严格保序保高映射，逆向取图。因此两种存在性等价。排除这类映射才比排除俱乐部同构更强。第 253 行把单项要求重编号为零。第 265–273 行把归纳的初段保持写成 $q_{n+1}\upharpoonright\alpha_n=q_n$，逐次写明所选 $d_n\in N\cap D_n$ 的初段在泛滤中，尾段由后续加强。由其支撑包含于 $N\cap\eta$ 得并条件保证 $d_n$ 入滤。
- **共尾度第 119、160、183–216 行。** 要得到长于 $\eta$ 的块，下一切口应越过 $\alpha+\eta$。若用基数计数证明满射为新，写 $|\theta|^V>\lambda$。平方论证先指定 $W=V[G]$。第 229–233 行的区间编码直接引 [FKW 命题 5.3(3)](https://www.logic.univie.ac.at/~vfischer/fresh_function_spectra.pdf#page=16)。相干测度序列版见 [Benhamou–Gitik 定理 6.1](https://sites.math.rutgers.edu/~tb822/Inter_Part2.pdf#page=63)，预备后的另一种力迫见 [Benhamou–Poveda 第 3 页](https://arxiv.org/pdf/2405.16704#page=3)。
- **真类高度第 139、143–145、216 行。** 编号串限于长度小于 $\sigma$。在坏环境中不要假定扩张仍有全部类理解。直接在较细背景给类名字，放入所有 $(\check{\langle\xi,\eta\rangle},t)$，其中 $\eta\in B(t)$ 且 $\operatorname{otp}(B(t)\cap\eta)=\xi$。端延长不改变已经编号的失败。对每个 $\xi<\sigma$ 可连续追加 $\xi+1$ 个失败块，故名字的值是定义域为 $\sigma$、值域无界的函数。矩阵版对每个可数 $\xi$ 用旧单射 $(\xi+1)\times\omega\to\omega$ 给每个块的每一行分配不同列，故每列最多再改一位。这直接见证类替换失败。

## 先例和检索边界

- [Bergfalk–Lambie-Hanson，定义 3.34 与引理 3.36](https://clambiehanson.github.io/papers/the_cohomology_of_the_ordinals_i.pdf#page=37)已有有限修改树及其链条件。取 $n=1$、系数群为二元群，将相干序列条件投到最顶代表的有限差类，就得到本文使用的商表示。[Eskew，定理 3.3](https://arxiv.org/pdf/1901.01117#page=8)也有后继基数处模小误差的二值森林。
- [Gitman–Hamkins–Johnstone，定理 19、21](https://arxiv.org/pdf/2601.23165#page=12)已有两个长度端点的分支选择失败。它们不含本稿要求的全部正向选择。此处也未解决 [Friedman–Gitman 问题 16.2、16.3](https://victoriagitman.github.io/files/inaccessibleJensen.pdf#page=60)。
- [Abraham–Shelah，定理 7.3](https://arxiv.org/pdf/math/9812115#page=39)已有有限乘积模式。[Krueger，定理 3.3–3.4](https://arxiv.org/pdf/2202.06144#page=4)已有分支与特殊化的基本桥梁。本文联合相关的枝可以安全共存，并不意味着独立乘积安全。
- [Hrušák–Martínez Ranero，定理 4–5](https://www.matmor.unam.mx/~michael/reprints_files/some_remarks_on_non-special_coherent_Aronszajn_trees.pdf#page=3)已有单棵树。[Krueger，定理 3.1](https://arxiv.org/pdf/2101.01814#page=9)针对不可数正则基数的后继。[Polymeris，定理 4.5](https://arxiv.org/pdf/2610.05582#page=8)已有最大规模的相干远树族。侧条件与局部检验应分别引 [Neeman](https://math.ucla.edu/~ineeman/ttms.pdf/#page=12) 和 [Krueger](https://johnkruegermath.com/paper33.pdf#page=3)。
- [Bukovský–Copláková-Hartová 第 287 页](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/bukovsky.pdf#page=23)已记载 Hart 对特定 Namba 平方的 Cohen 读法。取值染色用 [Rinot–Todorcevic](https://www.impan.pl/shop/publication/transaction/download/product/89041)。Namba 平方的精确等价宜列应用。
- [Switzer 2021 年的公开答复](https://mathoverflow.net/questions/403073/class-theoretic-sentences-that-are-pi1-1-or-pi1-2)已有固定 Ord 树的 Souslin 性随类背景变化的现象。两种类坍塌稠密表示的差异可见 [Antos–Gitman 第 8–9 页](https://victoriagitman.github.io/files/ClassForcing.pdf#page=9)。

本轮沿 [AFG 论文](https://doi.org/10.4064/fm20-7-2021)的 [OpenAlex 引用记录](https://openalex.org/works?filter=referenced_works%3AW3205252421)、Semantic Scholar、OpenCitations 及作者公开稿、arXiv 作有限核对。数据库覆盖与版本日期不一致。未定位到同时满足主稿全部条件的同结论。这个陈述不能替代首创性证明或独立同行评议。
