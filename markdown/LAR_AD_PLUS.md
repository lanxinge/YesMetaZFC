# 同一可测上界下 $L(A,\mathbb R)$ 的 $\mathrm{AD}^+ + \mathrm{DC}$

[Lean 主定理](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) · [证明模块对照](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) · [完整 DC](#62-完整-dc-的精确背景条件) · [下传 D](LAR_AD_PLUS_TRANSFER.md) · [互补树 T](LAR_AD_PLUS_TREES.md) · [第二个证明](LAR_AD_PLUS_BASIS.md) · [阅读顺序与依赖](LAR_AD_PLUS.md#8-阅读顺序与依赖) · [原 LAR 专题](LAR_AD.md)

## 1. 定理及证明边界

令 $B=\omega^\omega$，本文的 $\mathbb R$ 均用 $B$ 表示。在 ZFC 中设
$$
 \eta=\langle\delta_n:n<\omega\rangle,\qquad
 \delta_0<\delta_1<\cdots<\kappa,\qquad
 \lambda=\sup_{n<\omega}\delta_n.
$$
每个 $\delta_n$ 是 Woodin 基数，$\kappa$ 可测。由于 $\kappa$ 正则，$\lambda<\kappa$。$\lambda$ 为 Woodin 基数的极限，因而是强极限基数。**不假定 $\lambda$ 本身是 Woodin，也不要求它正则。**

**主定理。** 在上述假设下，
$$
 \boxed{\quad\forall A\in\Gamma^\infty\quad L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}.\quad}
$$
$\Gamma^\infty$ 取仓库的[拓扑条件](../YesMetaZFC/SetTheory/Descriptive/UniversallyBaire.lean#L36)与[对象语言谓词](../YesMetaZFC/SetTheory/Descriptive/UniversallyBaire.lean#L93)。对任意拓扑空间及任意到 $B$ 的连续映射，$A$ 的原像有 Baire 性质。$L(A,\mathbb R)$ 以包含 $A,B$ 的最小传递集合为种子，取[相对 Jensen 并类](../YesMetaZFC/SetTheory/InnerModel/Relative/LarSeed.lean)。$\mathrm{AD}^+$ 在该内模型中解释，采用含 $\mathrm{DC}_{\mathbb R}$、全部实数集的 $\infty$-Borel 性质和 $<\Theta$-决定性的版本。后者包括普通 AD。精确定义见[技术篇 D 第 1 节](LAR_AD_PLUS_TRANSFER.md)。

联合结论中的 $\mathrm{DC}$ 适用于任意集合。[第 6.2 节](#62-完整-dc-的精确背景条件) 证明，单独得到这一项时，背景 ZFC 已经足够，$A$ 只需是实数集。

**同时证明的局部形式。** 固定上面的见证列 $\eta$，只要求 $A\in\mathrm{UB}_\lambda$ 即可。这表示存在同一对互补树，它们在每个大小严格小于 $\lambda$ 的集合力迫下仍然互补。等价地，只要求对每个 $n$ 和非扩张 $g:\delta_n^\omega\to B$，$g^{-1}[A]$ 有 Baire 性质。[定理 T](LAR_AD_PLUS_TREES.md) 还把这些测试合成了一次固定连续原像测试。无需假定该局部点类与 $\Gamma^\infty$ 严格不同。

### 1.1 用了哪些结果

* 原有 [`wd_ub_lar_ad_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean#L124) 已经给出 AD 的对象语言推导。第一条纸面证明复用它以下的**实数吸收和正规测度尾迭代**，并在末模型改用更强的派生模型结论。单靠原 AD 结论并不能把任意一个给定的策略变成序数步策略。
* 第一条证明的主要外部定理是第 2 节列出的 Woodin 派生模型定理。本文使用其经典的互补树版本。没有把“$L(A,\mathbb R)$ 满足 $\mathrm{AD}^+$”放进派生点类的定义。两条证明都另用了大基数提供的结构，均未从任意模型的普通 AD 推出 AD⁺。
* [Steel，The Comparison Lemma，第 23 页脚注 29](https://math.berkeley.edu/~steel/papers/comparisonlemma.03.07.22.pdf#page=23) 记录了同一大基数前提下的 AD⁺ 结论。同一脚注也列出 $V=L(\mathcal P(\mathbb R))$。下文独立给出从派生模型到地面相对模型的推导。
* [Neeman，Determinacy in $L(\mathbb R)$，第 8.19 至 8.24 节](https://math.ucla.edu/~ineeman/detLR.pdf/#page=76) 给出规范延拓和提高模型高度的原型。这里必须同时传递谓词，并为 $\mathrm{AD}^+$ 补上普通 AD 不需要的下传论证。

**形式化范围。** [`wd_ub_lar_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) 沿[第二个证明](LAR_AD_PLUS_BASIS.md)给出上述主定理的对象语言推导。先得到 `wd_ub_lar_ad_plus_d`，再用 [ZF 中的闭句等价](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) 加入完整 DC。它没有调用下文第一条证明使用的经典派生模型定理 W。第 7 节说明 Lean 版本如何处理三项定义、有限反射和逐坐标检验。第一条证明、定理 T 的全部等价刻画和后续探索仍按各自的纸面陈述阅读。

### 1.2 短证明

先用三个引理和一次反证建立 $\mathrm{AD}^+$。[第 6.1 节](#61-完整的依赖选择与实数着法的障碍) 说明如何由其中的实数依赖选择取得完整 DC。

**从地面到对称实数域。** 反设 $L(A,B)\not\models\mathrm{AD}^+$。把这个否定连同下传证明实际需要的有限 ZF 片段一起反射到可数传递模型 $P$。写 $B_0=B\cap P$，$A_0=A\cap B_0$。由引理 M，吸收极限 $N_\infty$ 同时有两个初等映射
$$
            V_\kappa \xleftarrow{\ e\ } N_\infty
                          \xrightarrow{\ j\ } N .
$$
$e$ 把源谓词和 Woodin 列送回原参数，$j$ 则逐点固定源模型，把可用的序数高度提高到 $P$ 以上。$N$ 上的坍缩泛型 $H$ 满足 $B^*=B_0$。

**找回谓词。** 定理 T 给出互补树，沿 $e$ 反射存在性，再沿 $j$ 原样保留。每个 $x\in B^*$ 都已在某个足够小的前缀中，故在正树 $T$ 或负树中有枝。沿 $e$ 逐个送回有限节点，得到第一坐标仍为 $x$ 的地面分支。两侧分别对应 $x\in A$ 和 $x\notin A$，于是 $p[T]^{N[H]}\cap B^*=A_0$。

**下传。** 在 $N[H]$ 中用定理 W 得派生模型 $D$。它含 $A_0,B_0$，满足 AD⁺，且恰有 $B_0$ 中的实数。它有足够高的序数，可重作 $P$ 的全部相对层。因此
$$
       C=L^P(A_0,B_0)\subseteq D,\qquad B^C=B^D=B_0 .
$$
由定理 D，实数链直接解码，序数着法的策略图由编码引理读回，任意大小的无穷 Borel 码先压缩分叉再读回。故 $C\models\mathrm{AD}^+$，与反射到 $P$ 的否定相矛盾。

这一论证中有两处方向容易颠倒。树的有限节点沿 $e$ 回到地面，而 AD⁺ 从较高模型 $D$ 回到 $C$。并不需要把外层的整条分支放进 $N_\infty$，也不需要两个模型的满射界相等。

## 2. 派生模型定理的准确接口

设 $N$ 是 ZFC 的传递地模型，$\Lambda$ 在 $N$ 中是 Woodin 基数的极限。令 $G$ 是 $\operatorname{Col}(\omega,{<}\Lambda)^N$ 泛型，$E=N[G]$。在 $E$ 中定义
$$
 B^*=\bigcup_{\alpha<\Lambda} B^{N[G\upharpoonright\alpha]} .
$$
定义 $\mathcal H^*$ 为如下形式的实数集的全体
$$
 p[T]^E\cap B^*,
 \quad
 T\in N[G\upharpoonright\alpha]\ \text{对某个 }\alpha<\Lambda,
 \qquad N[G\upharpoonright\alpha]\models
 \text{“}T\text{ 有 }<\Lambda\text{ 绝对互补树”}.
$$
其中“有互补树”要求该阶段有一棵树 $S$，使二者在该阶段每个大小 $<\Lambda$ 的力迫后投影互补。特别地，在 $N$ 中已经有这种树对时，可以直接取平凡阶段。

**所用定理 W。** 在 $E$ 中，
$$
 D=L^E(\mathcal H^*,B^*)\models \mathrm{ZF}+\mathrm{AD}^+,
 \qquad B^D=B^*.
$$
参见 [Steel，The Derived Model Theorem，定义 1.14 至 1.16、定理 6.1](https://math.berkeley.edu/~steel/papers/dm.pdf#page=27) 和 [Steel，无驻集塔证明，定理 0.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf#page=1)。使用的是整个派生模型的定理，并非只在 $L(B^*)$ 中得到 AD。它允许 $\operatorname{cf}^N(\Lambda)=\omega$。下文把它作为 ZFC 的力迫定理在 $N$ 内使用。

### 2.1 为什么实数恰为 $B^*$

为说明实数域的选择，补出标准的对称性论证。$B^*\subseteq B^D$ 由传递性得到。反向用有界阶段之上的尾部齐性。

对每个 $\beta<\Lambda$，固定前 $\beta$ 坐标而只在后面各坐标内作有限置换的自同构保持所有阶段子力迫。它们保持 $B^*$ 和 $\mathcal H^*$ 的规范名字，至少在力迫等价的意义下如此。对后者，任一早期树名及其互补性证书会移到同一阶段的另一份证书，逆映射给出反包含。可从所有好实数名组成的集合及其加权子集名中作分离，保留能在某条件下由这样的阶段树名表示的名字和相应条件。对树名只用存在量化，无须把无界秩的树名收成一个集合。

任一 $x\in B^D$ 可由 $\mathcal H^*,B^*$、有限多个种子闭包中的元素及序数参数唯一定义。这是相对构造层逐层定义的有限参数性质，亦可在层上归纳，将有限多个旧的定义代入新定义。除 $\mathcal H^*,B^*$ 外，所需种子参数可由有限多个 $B^*$ 中的实数、有限多个 $\mathcal H^*$ 中的集合和自然数恢复。对每个这样的集合选一个早期树名，对每个实数选一个早期实数名。这有限份资料共同落在某个 $\beta<\Lambda$ 的阶段。树所表示的集合仍按全扩张的 $p[T]\cap B^*$ 解释。

在该阶段之上的尾部，任意两个条件可由这样的自同构移至相容。于是断言指定定义有唯一实数解，以及该解第 $i$ 位取值 $m$，一旦有条件迫使，就由尾部顶条件迫使。用该阶段的力迫关系作分离，得到 $x\in N[G\upharpoonright\beta]$。故 $B^D=B^*$。当 $\Lambda$ 的共尾性为 $\omega$ 时，不能将 $B^*$ 擅自换成 $B^E$。

### 2.2 仓库的乘积给出同一个对称实数域

以下核对可在任一地模型 $N$ 中完成。给定严格递增且上确界为 $\Lambda$ 的无限基数列 $\langle\xi_i:i<\omega\rangle$，仓库的 [`Fp_product_d`](../YesMetaZFC/Model/Forcing/Collapse/ProductCoordinates.lean#L158) 用有限坐标块表示
$$
 Q=\prod_{i<\omega}^{\mathrm{fin}}\xi_i^{<\omega}.
$$
每个坐标按延长加强。删除末尾的空行得到通常的有限支撑表示。反过来，给定旧行数，任何更强的有限支撑条件都能补空行到至少这个行数。故此投影保持并反映相容性，诱导相同的泛型扩张，也保留每个固定长度的前缀泛型。

选用有限支撑的 Lévy 坍缩表示，各 $\alpha$ 坐标为 $\alpha^{<\omega}$，$2\le\alpha<\Lambda$。使用有限部分函数的版本时，初段函数形成稠密子集。把坐标分为
$$
 I_0=[2,\xi_0],\qquad I_{i+1}=(\xi_i,\xi_{i+1}].
$$
第 $i$ 块的力迫 $Q_i$ 大小为 $\xi_i$，其中末坐标把 $\xi_i$ 坍为可数。下面验证 $Q_i$ 有与 $\xi_i^{<\omega}$ 同构的稠密子序。

在 $Q_i$ 中固定一个被迫为从 $\omega$ 到旧 $Q_i$ 的满射的名字 $\dot d$。从顶元开始造树。对深度 $m$ 的每个节点，在它下方取极大反链，使每个成员都决定 $\dot d(m)$ 的值 $r$，并且或者延长 $r$，或者与 $r$ 不相容。先决定值，再作相容性细化，故这样的条件稠密。将每个反链成员的末坐标再延长一位，取该位的所有 $\xi_i$ 种值。仍为原节点下的极大反链，大小恰为 $\xi_i$。按 $\xi_i$ 枚举作全部直接后继。

各层都是极大反链。给定任意 $r\in Q_i$，取 $q\le r$ 及 $m$ 使 $q\Vdash\dot d(m)=\check r$。第 $m+1$ 层有与 $q$ 相容的节点。它决定的值只能是 $r$，又不能与 $r$ 不相容，故延长 $r$。树的像稠密。因同层不同节点不相容，树次序也被反映。

逐块取上述稠密嵌入并作有限支撑乘积。于是给定 $Q$ 泛型 $H$，可在同一扩张中取得对应的 Lévy 泛型 $G$，两者满足
$$
 N[H]=N[G],\qquad
 N[H\upharpoonright(i+1)]=N[G\upharpoonright(\xi_i+1)].
$$
这些端点在 $\Lambda$ 中共尾，故两个表示下有界阶段实数的并相同。特别地，每个前缀的大小都 $<\Lambda$，但全乘积的大小可等于 $\Lambda$。

## 3. 从已形式化的吸收论证提取一组模型

本节在原背景 $V$ 中工作。所有“可数”“传递”“泛型”均在 $V$ 内部解释。将 $\kappa$ 上的测度正规化。$V_\kappa$ 满足 ZFC，且包含 $A,B,\eta$ 及 $\lambda$。对每个 $\delta_i$，关于 $V_{\delta_i}$ 的谓词、集合结构和嵌入见证均可在 $V_\kappa$ 中读取，故该序列在其中仍为 Woodin 序列。采用[仓库的 $A$-strong 刻画](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L63)，参见 [Welch，定义 4.5 及定理 4.6](https://people.maths.bris.ac.uk/~mapdw/Birkbeck-NDJFL.pdf#page=15)。

### 3.1 吸收所需的结论

**引理 M。** 给定一份固定的有限反射要求，允许带参数 $A,B$，可以取得下列对象。

* 可数传递测试壳 $P$ 和它的反坍塌 $\pi$。令 $B_0=B\cap P$，$A_0=A\cap B_0$。两者属于 $P$，$\pi(B_0)=B,\ \pi(A_0)=A$。$P$ 对指定的有限要求与 $V$ 一致。
* 传递 ZFC 模型 $N_\infty,N$，初等映射
  $$
  e:N_\infty\longrightarrow V_\kappa,\qquad
  j:N_\infty\longrightarrow N .
  $$
  $e$ 固定 $\omega$ 及其每个元素。$j$ 逐点固定 $N_\infty$ 的全部元素。$N$ 的序数高度超过 $P$ 的序数高度。
* $N_\infty$ 中的 $\bar A,\bar\eta$ 满足 $e(\bar A)=A$、$e(\bar\eta)=\eta$。令 $\xi_i=\bar\eta(i)$、$\Lambda=\sup_i\xi_i$。在 $N$ 中它们仍是同一列 Woodin 和同一上确界，$N$ 中的相应乘积 $Q$ 有一个 $N$-泛型 $H\in V$，且
  $$
  \bigcup_{m<\omega}B^{N[H\upharpoonright m]}=B_0 .
  \tag{M}
  $$

特别要区分 $\bar A$ 和 $A_0$。前者来自初始小源沿迭代的像，后者是整个测试壳所见的谓词。一般不能把它们直接相等。第 4 节将证明的是 $\bar A$ 在对称实数域上的**规范延拓**等于 $A_0$。

### 3.2 如何从仓库构造得到引理 M

沿 [`MeasuredStart.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredStart.lean#L158) 的构造提取。该文件的顶层定理 `nm_counterexample_run_l` 以旧 AD 反例为输入。本文不会从 AD⁺ 的否定推出这个输入。以下列出替换反例资料后仍然成立的步骤。

1. **初始壳。** 用常零二值实数取代反例实参数。由 [`wd_bounded_rank_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/BoundedLimit.lean#L13) 取得列的秩界、首项和准备资料。由 [`nm_root_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRoot.lean#L22) 在包含正规测度的较高秩层取可数坍塌，同时得到低层 $X$ 及返回映射 $e_0:X\to V_\kappa$。把 $A$ 与准备所需的序列一同列入低层参数，故有 $a_0,\eta_0$ 满足 $e_0(a_0)=A,\ e_0(\eta_0)=\eta$。由 [`wd_prepare_rank_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L330) 得到初始乘积和泛型，再用 [`ab_original_zero_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/TestRun.lean#L71) 启动零轮。高层有测度的记录与低层的记录配对。此处只需一列 Woodin，不必为旧查询树另保留首项。
2. **反射。** [`ab_test_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/Links.lean#L840) 接受一个任意的指定公式 $\varphi$，并可附加测度运行所需的固定公式列。把本次需要同时为真的有限要求合取为 $\varphi$，把 $A,B$ 和运行资料加入有限参数列。取 $P,\pi$，使初始可数低层及其元素、初始泛型均被固定。[`Rf_hull_d.formula_l`](../YesMetaZFC/Model/SetTheory/Reflection/ReflectedSeed.lean#L68) 给出所要求的真值。把 $B=\omega^\omega$ 及 $A\subseteq B$ 放入要求中。借 $\omega$ 上的逐点固定和函数图的绝对性，$B$ 的原像正是 $B_0$，每个这样的实数也被固定。于是 $A$ 的原像正是 $A_0$，亦见 [`pred_trace_l`](../YesMetaZFC/Model/SetTheory/Reflection/ReflectedSeed.lean#L649)。这一部分没有使用原反例的十八项证书。

3. **同时吸收。** 在 $V$ 中枚举 $B_0$，按零轮所要求的实数补齐开头，保留后段满射。这里 $B_0$ 在背景可数，但不要求在 $P$ 内可数。由 [`ab_measured_hull_run_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredTestRun.lean#L100) 对每个实数及调度中的稠密要求推进同一列高低层记录。低层新条件保留已冻结前缀，前缀实数的反向读取仍在 $P$ 内，所以吸收极限给出恰好为 $B_0$ 的实数域。高层逐步复制低层活动边，在极限由 [`ab_measured_limit_compare_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRealLimit.lean#L40) 识别同一低层载体及返回图。
4. **提高序数高度。** 在 $V$ 中取极限序数 $\ell$ 严格超过 $P$ 的全部序数的一个上界。用 [`nm_support_height_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/NormalSupport.lean#L273) 给出正规迭代的支撑模型，再用 [`ab_measured_real_limit_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRealLimit.lean#L131) 完成高层迭代。该步骤的结论 [`Ab_measured_final_d`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRealLimit.lean#L107) 含有从低层极限到末模型的 $j$，满足 $j(x)=x$ 对一切 $x\in N_\infty$ 成立，且 $\ell\subseteq N$。[`ab_tail_reals_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredTail.lean#L151) 保留同一乘积、同一泛型和同一有界阶段实数迹，得到 (M)。
5. **核对两个参数。** [`Ab_measured_root_leg_d`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRealLimit.lean#L100) 给出从 $X$ 到 $N_\infty$ 的初等映射 $q$，满足 $e\circ q=e_0$，其 $\eta_0$ 的像是极限乘积的字母表列。取 $\bar A=q(a_0)$，$\bar\eta=q(\eta_0)$。由交换等式得到所需的两条像等式。$j$ 的逐点固定性同时保留这些参数。谓词像等式的验证与[现有的返回方块计算](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredCounterPayoff.lean#L77)相同。

**按源码逐项核验。** 有三处资料需要在抽取引理时保留。

* [`wd_prepare_rank_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L330-L347) 的结论同时给出首项和整列的像等式。证明在[选取原像](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L373)时取得 `aA`，并在[返回结果](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L415)时保留它。这里 `A₁` 表示序列，本文的实数谓词 $A$ 对应原测度启动文件的 `U₀`。构造乘积时用整列的等式 $e_0(\eta_0)=\eta$，仅有首项相同还不够。
* 反射之后直接由 [`reals_l`](../YesMetaZFC/Model/SetTheory/Reflection/ReflectedSeed.lean#L587) 得到 $B_0\in P$，由 [`real_image_l`](../YesMetaZFC/Model/SetTheory/Reflection/ReflectedSeed.lean#L551) 识别其像，再用 `pred_trace_l`。配对的初始记录本身和高低目标、测度、基数都列在测试参数里。枚举首项取 [`ab_original_zero_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/TestRun.lean#L71) 给出的帧实数，它属于初始低层，故属于 $B_0$。按 [`ce_prefix_l`](../YesMetaZFC/SetTheory/Card/EnumerationPrefix.lean#L16) 补齐所需开头。不需要帧实数等于准备阶段使用的常零二值实数。
* [`Ab_measured_final_d` 的最后一项](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRealLimit.lean#L127) 是逐个 $x$ 的 `Rp_bg_d` 双向条件。[其定义](../YesMetaZFC/Model/Forcing/Collapse/ProductRealCollapse.lean#L776) 量化某一实际有限前缀、投影滤子及实数名字。由同文件的 `rp_background_l`，该名字语义与传递扩张中的实数函数图相符。这正是 (M) 的两个包含，未把整个乘积扩张中的每个实数都当作前缀实数。

由此得引理 M。该构造不需假定 $P$ 满足完整 ZFC，不需假定 $H$ 对 $V_\kappa$ 泛型，也没有给出 $N$ 到 $V_\kappa$ 的全域初等嵌入。

## 4. 谓词延拓与原测试壳的逐点一致

在 $V_\kappa$ 中，由[定理 T 第 6 节](LAR_AD_PLUS_TREES.md#6-进入可测基数以下的秩层) 有一对 $<\lambda$ 互补树表示 $A$。由于 $e(\Lambda)=\lambda$、$e(\bar A)=A$，初等性给出 $N_\infty$ 中的一对树 $T,S$，表示 $\bar A$，在大小 $<\Lambda$ 的所有力迫下绝对互补。我们只须从目标反射**存在性**，并不要求某一对预选的树恰在 $e$ 的值域中。$e(T),e(S)$ 在 $V_\kappa$ 表示 $A$ 及其补集。

由 $j$ 的初等性和逐点固定性，同一对 $T,S$ 在 $N$ 中具有相同性质。把 $E=N[H]$ 在 $V$ 中取传递呈示，参见 [`bg_extension_l`](../YesMetaZFC/Model/Forcing/Ground/BackgroundExtension.lean#L260)。第 2.2 节和 (M) 表明 $B^*=B_0$。放
$$
 A^*=p[T]^E\cap B^* .
$$
由早期树的定义 $A^*\in\mathcal H^*$。断言
$$
 \boxed{\quad A^*=A_0=A\cap B_0 .\quad}
 \tag{R}
$$

任取 $x\in B^*$，由 (M) 它属于某个 $N[H\upharpoonright m]$。该段力迫在 $N$ 中大小 $<\Lambda$，故在此段有 $x$ 对应的 $T$ 枝或 $S$ 枝。分支在 $E$ 中仍是分支。两树的纤维积在 $N$ 中有良基秩，故在 $E$ 中不能同时有两侧的分支。这里没有对整个 $Q$ 使用 $<\Lambda$ 互补性。

若某侧有分支，设该侧树为 $W$，分支的长 $k$ 节点为 $u_k$。每个 $u_k\in W\in N_\infty$，故 $u_k\in N_\infty$。在 $V$ 中形成
$$
 b=\{e(u_k):k\in\omega\}.
$$
$e$ 保持初段关系，固定每个自然数，在目标把长 $k$ 的第一坐标仍送到 $x\upharpoonright k$。于是 $b$ 是 $e(W)$ 上第一坐标为 $x$ 的分支。这个结论处理的是**每个节点**，不需要原分支本身在 $N_\infty$ 中。因为 $b\subseteq e(W)\in V_\kappa$，所以 $b\in V_\kappa$。正侧推出 $x\in A$，负侧推出 $x\notin A$。由覆盖和互斥即得 (R)。

这个证明也适用于背景自身的非标准自然数。固定长度的结论由返回图对内部自然数的逐点固定及函数取值的保持得到。形成 $b$ 用的是背景的集合替换。

## 5. 在同一个实数域上比较两层模型

假设所求的 $\mathrm{AD}^+$ 在 $L(A,B)$ 中失败。令 $\mathcal F$ 为[定理 D 第 7 节](LAR_AD_PLUS_TRANSFER.md#7-为什么有限反射已经足够)给出的有限片段。为引理 M 的测试壳预先选定下列一阶要求，并把它们的合取作为第 3.2 节中的 $\varphi$。

* $B$ 是全体 $\omega$ 到 $\omega$ 的函数，$A\subseteq B$。
* 足以形成传递种子、作相对 Jensen 递归并识别相对层的有限 ZF 片段。可以直接包括“每个序数处有所需的递归证书”和“每个相对模型元素属于一层”等固定的一阶定理。
* 按种子相对化后，$L(A,B)$ 满足 $\mathcal F$ 且不满足 $\mathrm{AD}^+$。

这些要求均在 $V$ 为真。最后一项用到 [`lar_model_zf_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarSeed.lean#L151) 和反证假设。这里只相对化固定公式，不量化一个真类模型的真值谓词。取引理 M 的见证。则
$$
 C=L^P(A_0,B_0)\models\mathcal F+\neg\mathrm{AD}^+.
 \tag{1}
$$

另一方面，在 $E=N[H]$ 中应用定理 W 得到
$$
 D=L^E(\mathcal H^*,B^*)\models\mathrm{ZF}+\mathrm{AD}^+,\qquad
 B^D=B_0,\qquad A_0\in D .
 \tag{2}
$$
最后一式来自 (R)。在 $E$ 内 $D$ 是相对可构造并类，在 $V$ 中可由对集合 $E$ 的分离把它作为传递集合处理。$C$ 类似。

现在在 $V$ 中比较两者。

1. $C$ 传递，包含 $B_0$ 及每个 $B_0$ 中的实数。$P$ 自己有恰好这些实数，而 $C$ 中的实数仍是 $P$ 中的实数。因此 $B^C=B_0=B^D$。
2. $D$ 包含 $E$ 中的所有序数。$N$ 中的序数在 $E$ 中仍是序数，且 $\ell\subseteq N$，故 $P$ 的全部序数均在 $D$ 中。
3. $P$ 和 $D$ 在共同背景中从同一 $A_0,B_0$ 出发。传递闭包由有限次隶属下降给出，因而种子 $S_0=\operatorname{TC}(\{A_0,B_0\})$ 相同。每个 $\alpha\in\mathrm{Ord}^P$ 处，两边有
   $$
   J_\alpha(S_0)^P=J_\alpha(S_0)^D .
   $$
   一种证明是在 $V$ 中按 $\alpha$ 归纳。零层相同，后继所用的基本 rudimentary 运算及其内部有限闭包在传递包含下相同，极限取相同指标上的并。也可把两边的递归证书分别送入 $V$，用递归唯一性，见 [`ja_value_image_l` 与 `ja_common_layer_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean#L733)。对有限片段的 $P$ 只用已反射的层证书存在性和单个证书的向上保持，无须把 $P$ 宣称为完整的 KPi 模型。
4. $C$ 的任一元素出现在这样的一个层中，该层在 $D$ 中也存在。于是 $C\subseteq D$。

注意 $C$ 的每层是在 $D$ 内以 $S_0$ 再构造的，未断言 $C$ 是以 $\mathcal H^*$ 为参数生成的 $D$ 的某个初段。也未断言 $P\subseteq E$。

由定理 D 的有限片段版本，(2) 推出 $C\models\mathrm{AD}^+$，与 (1) 矛盾。局部形式得证。因 $A\in\Gamma^\infty$ 给出定理 T 的第 3 条，再由第 6.1 节的内部提升可得联合结论。$\square$

## 6. 对象理论与适用范围

所有派生模型、相对并类和力迫断言都可对固定语句作一阶相对化。在任意满足题设的一阶模型内部重复上述论证。计数、递归、极限和秩均由模型内部的集合实现。应用定理 W 的方式是让 $N$ 满足该定理的力迫表述，再由实际 $N$-泛型取得结论。没有对一个外部可能非良基的结构施加外部良基归纳。

因此，在通常的集合论证明层面得到
$$
 \mathrm{ZFC}+\text{一列 }\omega\text{ 个 Woodin 和上方一个可测基数}
 \ \vdash\
 \forall A\,\bigl(A\in\Gamma^\infty\ \longrightarrow\
 L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}\bigr).
$$

* $A=\varnothing$ 时，由 [`lar_model_empty_eq_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarSeed.lean) 得到 $L(\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$。其对象推导是 [`wd_lr_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean)。
* 在 $L(A,\mathbb R)$ 内有 $V=L(\mathcal P(\mathbb R))$。其内部以 $\mathcal P(\mathbb R)$ 作参数的相对模型包含 $A$ 和全体实数，故由相对构造的最小性得到全部原模型。此式不把内外两个幂集等同。
* 证明没有给出所有实数集都在背景泛 Baire，也没有给出 $L(\Gamma^\infty,\mathbb R)$ 的包络封闭性。对单个谓词，能进一步确定下面的正反结论。

### 6.1 完整的依赖选择与实数着法的障碍

**推论。** 在同一大基数前提下，甚至对每个 $A\in\mathrm{UB}_\lambda$ 都有
$$
 \begin{aligned}
 L(A,B)\models{}&\mathrm{ZF}+\mathrm{AD}^+ + \mathrm{DC}+V=L(\mathcal P(B))\\
                 &{}+\neg\mathrm{Uniformization}+\neg\mathrm{AD}_{\mathbb R}.
 \end{aligned}
 \tag{3}
$$
这里 $\mathrm{Uniformization}$ 指对每个 $R\subseteq B^2$，有一个在其定义域上逐点选择 $R$ 的第二坐标的函数。实数着法的游戏仍为两人交替走 $\omega$ 步。

在 $C=L(A,B)$ 中工作。每个对象可由 $A$、一个实数和有限个序数参数唯一定义。原因是相对构造的每个后继步骤只用有限多个先前参数，种子中的元素又可由 $A$、实数及自然数等恢复。精确地，可把定义放在带齐参数的某一集合层中，用层号、公式号和序数参数的良序编码合成一个序数。相对层本身由 $A$ 和层号决定。这样只用集合满足关系。

**从实数链到任意链。** 在 $C$ 中固定非空集合 $W$、起点 $a\in W$ 及在 $W$ 上处处有后继的关系 $R$。取种子 $S=\mathrm{TC}(\{A,B\})$。由[实参数呈示](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean)，每个后继都可用 $S$、一个实数和一个序数码定义。

从当前点 $x$ 出发，给定实参数 $u$。若某个用 $(S,u)$ 求值的序数码定义了合法后继，就用[最小的这种码](../YesMetaZFC/SetTheory/InnerModel/HOD/BracketChoice.lean)。因此固定 $x,u$ 后至多有一个输出，而每个 $x$ 至少有一个可用的 $u$。将空历史及每次追加实参数的操作编码为实数。由初始标记与追加标记的不交性、追加编码的单射性及上述唯一性，每段合法历史都唯一决定末点。对历史码上的延伸关系应用 $\mathrm{DC}_{\mathbb R}$，从空历史出发取链，逐项读出末点即得 $W$ 中从 $a$ 出发的 $R$-链。序数码由规则确定，历史中只记录实参数。

[`lar_choice_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarChoice.lean) 在模型内部使用最小闭包实现这段递归。[`lar_dc_internal_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) 将结论写成
$$
 \mathrm{ZF}\vdash\ \forall A\subseteq B\quad
 L(A,B)\models(\mathrm{DC}_{\mathbb R}\leftrightarrow\mathrm{DC}).
$$
其中从 DC 到 $\mathrm{DC}_{\mathbb R}$ 直接限制定义域即可。这里使用了单个实数集参数的相对构造。式 (3) 中有关一致化、实数着法游戏和 $V=L(\mathcal P(B))$ 的其余断言仍按纸面结果阅读。

**Solovay 的对角反例。** 定义
$$
 R_A(x,y)\quad\longleftrightarrow\quad
 x,y\in B\ \land\ y\notin\mathrm{OD}^{C}(A,x).
$$
这里允许 $A,x$ 及任意有限个序数作参数。用秩层上的唯一定义表达 $\mathrm{OD}$，所以 $R_A$ 是 $C$ 中的集合。固定 $x$ 后，可按最小定义代码良序所有例外实数。若有一行为空，整个 $B$ 就可良序，与 AD 矛盾。事实上，若能良序 $B$，可沿其基数依次为每个整数步策略选取尚未使用的败局，构造一个不决定的收益。

若 $u$ 一致化 $R_A$，由第一段呈示取实数 $b$ 使 $u\in\mathrm{OD}^{C}(A,b)$。则 $u(b)$ 也在 $\mathrm{OD}^{C}(A,b)$ 中，与 $R_A(b,u(b))$ 矛盾。令第一方先走 $x$，第二方再走 $y$，第二方以 $R_A(x,y)$ 为胜，此后着法忽略。行均非空排除第一方胜策，第二方胜策又会给出一致化。故 $\mathrm{AD}_{\mathbb R}$ 失败。参见 [Larson 对 Solovay 定理 1.3 的证明](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=3)。该论证在满足 AD 的 $C$ 内使用，没有对整个 ZFC 背景假设实数不可良序。

最后，$R_A$ 虽有 $\infty$-Borel 码，在 $C$ 中却不可能是 Suslin 集。若有一棵树投影到它，给定 $x$ 后，在其截面上每步选择仍可延长成完整分支的最小一对字母。辅助字母为序数，第二个实数逐位由自然数给出，故有固定良序可用。递归得到一条分支及相应的 $y$，替换就给出被排除的一致化。这也解释了第二个证明为何在更大的模型中取尺度。

### 6.2 完整 DC 的精确背景条件

前一节在固定的相对模型内比较两条选择原则。现在转到背景模型，并对**全部**实数集参数量化。[`dcr_iff_lar_dc_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDCExact.lean) 给出
$$
 \mathrm{ZF}\vdash\quad \mathrm{DC}_{\mathbb R}
 \ \longleftrightarrow\
 \forall A\subseteq B\ \bigl(L(A,B)\models\mathrm{DC}\bigr).
 \tag{4}
$$

**正向。** 背景与 $C=L(A,B)$ 有相同的实数。给定 $C$ 中实数子集上的关系和起点，背景中的 $\mathrm{DC}_{\mathbb R}$ 给出一条实数链。用 $C$ 中选定的 $\omega\times\omega$ 到 $\omega$ 的双射，把链的各行交织为一个实数。该实数属于 $C$，在 $C$ 中按同一张表解码就得到整条链。由[序列下传](../YesMetaZFC/Model/SetTheory/Images/RealSequencePull.lean) 和第 6.1 节的内部提升，$C$ 满足完整 DC。特别地，取背景为 ZFC 就得到 [`lar_dc_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean)。

**反向。** 在背景中给定 $X\subseteq B$、$a\in X$ 及在 $X$ 上处处有后继的关系 $R$。取
$$
 A=\{x\oplus y:x,y\in X,\ x\mathrel{R}y\},
$$
其中偶数位读作 $x$，奇数位读作 $y$。[交织引理](../YesMetaZFC/SetTheory/Descriptive/Game/Alternating.lean) 保证每一对端点都有这种编码。两张位置表和起点都是实数，故都属于 $L(A,B)$。在该模型中解码 $A$，得到边集 $R\cap(X\times X)$。每个 $x\in X$ 都有后继，所以边集的第一坐标投影恰为 $X$。现在对恢复的关系和起点应用完整 DC，将所得链读回背景。这里选取的 $A$ 随关系变化，逆向需要式 (4) 右侧对任意实数集参数的保证。$\square$

## 7. 第二条路线的形式化

[模块导航和核验命令](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) 列出完整入口。下表按证明依赖列出纸面与 Lean 的对应关系。

| 纸面步骤 | Lean 入口 | 已证明的接口 |
| --- | --- | --- |
| D | [ADPlus](../YesMetaZFC/Model/SetTheory/Images/ADPlus.lean)、[FiniteADPlus](../YesMetaZFC/Model/SetTheory/Images/FiniteADPlus.lean) | 同实数模型中逐集合下传，及反射所用的统一有限片段 |
| B1 至 B4 | [DualTrees](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/DualTrees.lean)、[MeasuredRankBelow](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredRankBelow.lean) | 由带符号的传递见证查询选取一个反例，控制双树的支撑高度 |
| B5 和局部检验 | [CollapseTest](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/CollapseTest.lean)、[Stabilization](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/Stabilization.lean) | 每项坍缩可分别取一对树。已有首项检验时，再通过另一固定坐标就能通过整列检验 |
| E1 的坍缩检验形式 | [CollapseMonotonicity](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/CollapseMonotonicity.lean)、[BoundedPlus](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/BoundedPlus.lean) | 由积吸收和秩反射得到检验的向下单调性。原大基数前提下，可先选一个 Woodin 坐标，再对通过检验的所有 $A$ 推出 AD⁺ + DC |
| S0 | [ScaleTrees](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/ScaleTrees.lean)、[SingleTowerWords](../YesMetaZFC/SetTheory/Stationary/SingleTowerWords.lean)、[ScaleQueries](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/ScaleQueries.lean) | 对选出的有支撑界的反例及其补集，在原可测上界内构造两张可实数编码的半尺度表 |
| B6 | [RecoverComparisons](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/RecoverComparisons.lean) | 以单个实数集为参数的上方模型同时含原谓词和两张比较表 |
| K、O 和 B7 | [AnswerTable](../YesMetaZFC/SetTheory/Descriptive/Partition/AnswerTable.lean)、[Preimage](../YesMetaZFC/SetTheory/Descriptive/OrdinalGame/Preimage.lean)、[SuslinCode](../YesMetaZFC/SetTheory/Descriptive/Borel/SuslinCode.lean) | 在上方模型内对选中集合构造实际获胜策略与良基码 |
| B8 | [ScaleObstruction](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/ScaleObstruction.lean)、[LRealPlus](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) | 下传排除反例，消去可数背景限制，由完备性取得原 AD⁺ 推导 |
| 完整 DC | [LarChoice](../YesMetaZFC/SetTheory/InnerModel/Relative/LarChoice.lean)、[LarPlus](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) | 从单谓词模型内的实数依赖选择恢复完整 DC，再利用两个闭句的等价取得联合推导 |

### 7.1 闭句的数学规格

固定顺序对和有限串的原编码。令 $\Phi^+$ 为 [`Axioms.ad_plus`](../YesMetaZFC/SetTheory/Descriptive/Game/ADPlus.lean)。在它所解释的模型内取 $\omega$ 和 $B=\omega^\omega$，作三项合取。[`ad_plus_iff_l`](../YesMetaZFC/SetTheory/Descriptive/Game/ADPlusCriteria.lean) 在 ZF 中证明以下读法与闭句等价。

1. 对 $R\subseteq B\times B$、非空 $D\subseteq B$ 及 $x_0\in D$，若每个 $x\in D$ 有一个 $R$-后继在 $D$ 中，则有从 $x_0$ 出发的 $D$ 内 $R$-链 $\omega\to D$。
2. 对 $X\subseteq B$，存在序数 $\xi$、有根树 $T\subseteq\xi^{<\omega}$、基本柱的有限串标签、补节点集及严格沿子边下降的序数秩图。其余节点取并，空并给出假。对每个 $x\in B$ 存在按标签局部求值的函数 $T\to 2$，根值为一当且仅当 $x\in X$。在 Lean 中，`Bsem_d` 用取值为一的节点集表示这张二值函数表。局部方程只访问一个节点、它的直接后继和输入实数。良基秩保证求值唯一。由下传篇第 5 节，这一规格正好表示 $\infty$-Borel 性质。
3. 对每个非零序数 $\gamma$ 和满射 $p:B\to\gamma$，给定 $f:\gamma^\omega\to B$ 和 $X\subseteq B$，若 $f$ 连续，就有一方和定义在该方所有合法有限局面上的单值着法图，使每个服从它的对局由该方取胜。连续性用“每个输出有限初段在输入的某个基本邻域上恒定”表达。这样无需先定义全局序数 $\Theta$ 的运算，也不会误用背景的 $\Theta$。

令 $\Psi=\Phi^+\land\mathrm{DC}$，即 [`Axioms.ad_plus_dc`](../YesMetaZFC/SetTheory/Descriptive/Game/ADPlus.lean)。其中 [`Axioms.dc_axiom`](../YesMetaZFC/SetTheory/Axioms/DependentChoice.lean) 将第一项的定义域扩展到任意集合。用 $\operatorname{Rel}_{A,B}(\Psi)$ 将合取的全部集合量词同时限制到相对 Jensen 并类，泛 Baire 条件仍在背景中检验。于是目标闭句为
$$
  \forall A\ \left(A\in\Gamma^\infty\ \to\
       \exists B\left[B=\omega^\omega\land\operatorname{Rel}_{A,B}(\Psi)\right]\right).
$$

[`ub_lar_ad_plus_dc_axiom_sat_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) 分别读出内模型满足 AD⁺ 和完整 DC。`ub_lar_ad_plus_iff_dc_d` 在 ZF 上证明此句与原 AD⁺ 闭句等价。将双条件推导搬到 [`ZFCWoodinMeasurable`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)，对 `wd_ub_lar_ad_plus_d` 应用双条件消去，得到 `wd_ub_lar_ad_plus_dc_d : Definitional.Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad_plus_dc`。

### 7.2 依赖边界

* 原泛 Baire 谓词经滤子读取和双向查询给出 `Tc_low_d`。每个坐标上，`Tc_stage_d` 要求地面投影给出正确的正负答案，并由每个正条件迫使覆盖所有实数。`Tc_each_d` 允许不同坐标使用不同的树。`wd_tc_lar_ad_plus_dc_l` 可直接处理这种输入。
* `wd_tc_eventual_l` 在不使用上方可测基数时就给出整列检验的稳定化。`wd_bounded_lar_ad_plus_dc_d` 在原理论下把单阶段推论写为闭句，先取 $\delta$ 再量化 $A$。这里的判据专指 $\operatorname{Col}(\omega,\delta)$，与[探索篇 E1](LAR_AD_PLUS_EXPLORATION.md) 里量化所有小偏序的表述分开。
* 背景模型的内部自然数可以是非标准的。可数背景只用于取得真实泛型，最后通过一阶反射消去。最左分支的比较在扩张内用截面秩核验，序数商的刚性用扩张内的最小反例证明。主定理没有外部良基性前提。
* K 和 O 使用上方模型的 AD、依赖选择与两侧的半尺度，给出本次任务的码和胜策。B8 只需对这个集合应用 D 的有限片段。整个过程不要求先把所有集合放入一个满足 AD⁺ 的派生模型。

## 8. 阅读顺序与依赖

**只读主结论。** 第 1 至 5 节和下面的 D、T 两篇构成第一条证明。第 6 节给出完整 DC 以及不能进一步要求实数着法决定性的原因。若要核对已形式化的路线，可先读 B 篇和第 7 节。

| 分篇 | 内容 | 主要输入 |
| --- | --- | --- |
| [D　同实数下传](LAR_AD_PLUS_TRANSFER.md) | 在不同高度和不同 $\Theta$ 之间读回胜策与码树 | 上方模型的 AD 及逐项见证 |
| [T　局部测试](LAR_AD_PLUS_TREES.md) | 一次非扩张原像测试与一对互补树 | ZFC，给定强极限及共尾列 |
| [B　第二个证明](LAR_AD_PLUS_BASIS.md) | 选取一个带传递集合证书的反例，再逐个排除 | M、T、D、双树决定性、S0、K、O |
| [S0　半尺度](LAR_AD_PLUS_SEMISCALE.md) | 由弱齐性清单和 Martin–Solovay 树构造半尺度 | 有界阶段的稳定化 E1、两次可数平稳塔 |
| [K　弱分割](LAR_AD_PLUS_PARTITION.md) | 用首次见证高度编码较短的序数函数 | 单谓词模型的 AD、D1 中的编码博弈 |
| [O　序数博弈](LAR_AD_PLUS_ORDINAL.md) | 两个辅助博弈及二色分割，消去对秩标号的依赖 | ZF、DC、弱分割性质 |

**后续探索。** 第一条证明不依赖以下各篇。第二条证明若展开半尺度步骤，就用到 01 的 E1。其余探索均不作为主定理的前提。局部版以 $\Gamma=\mathrm{UB}_\lambda$ 为准。涉及全局泛 Baire 力迫问题的类比会单列更高假设。

| 分篇 | 主要结果 |
| --- | --- |
| [01　有界阶段](LAR_AD_PLUS_EXPLORATION.md) | 一列局部点类最终稳定，固定测试可降至一个有界阶段 |
| [02　真值表](LAR_AD_PLUS_SHARP.md) | 同一 $\lambda$ 下，$L(A,B)$ 的每个实数集和带谓词的真值表都在 $\Gamma$ 中 |
| [03　小力迫](LAR_AD_PLUS_GENERIC.md) | 规范延拓与真值表相容，给出单谓词相对模型之间的初等映射 |
| [04　模型的并](LAR_AD_PLUS_UNION.md) | 共同坍塌给出同时适用于各个模型的映射，模型的并在实数处没有幂集 |
| [05　统一选取](LAR_AD_PLUS_UNIFORM.md) | 原模型中的胜策可适用于外部收益，较大模型可以按任务码统一选取旧答案 |
| [06　共尾与可定义性](LAR_AD_PLUS_BOUNDING.md) | Wadge 共尾的连续性刻画及序数可定义实数的充分判据 |
| [07　可数覆盖](LAR_AD_PLUS_COVER.md) | 证明 proper 情形，给出较大字母表的必要条件和最小反例大小的限制 |
| [08　同实数包络](LAR_AD_PLUS_ENVELOPE.md) | 不增加实数且共尾性失败时，旧点类生成的模型已满足 AD⁺ |
| [09　不动点](LAR_AD_PLUS_FIXED.md) | 统一识别真值表，新满射界必须对旧序数函数封闭 |

探索 02 至 04 依次使用前一篇的结论。05 的 H1 是主定理和 D1 的直接推论，统一选择另用 02 和半尺度。07 的 (P) 使用 01、S0 的弱齐性清单及超滤的提升。其第 7 至 8 节另用双树决定性，最后的最小大小结论还用 04 的比较。不需要 02 至 06 的新比较。08、09 使用 02 和 04 中的结构结论。06 至 09 给出充分条件和反例必须满足的限制。**一般 SSP 力迫的 uB-bounding 问题仍未在此解决。**
