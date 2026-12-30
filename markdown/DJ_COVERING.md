# Dodd–Jensen 覆盖引理　从最小反例到可提升的壳

[源码与定理入口](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/README.md)

**Lean 入口。** [dj_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean) 已证明无含可测基数的真类内模型时，任意不可数基数大小的序数集有一份 $K_{\rm DJ}$ 覆盖。同文件的 `Dj_core_d.cover_l` 允许输入为任意一个 $K$ 集合的外部子集。正则大小的证明分为[固定谓词](DJ_PREDICATE_LIFT.md)、[普通短鼠](DJ_MOUSE_ORDINARY.md)与[活动提升](DJ_MOUSE_ACTIVE.md)。[论文应用](MAD_INNER_MODELS.md)说明覆盖和方阵的用途。

**原书与本篇。** [向上延拓中必须保存什么](DJ_UPWARD_MAPPING.md) 逐项对照 Dodd 18.1–19.26 和 Zeman 7.5.1–3，给出 §4 中允许两次选取不同下降列的证明及捕获整条临界点列的取值次序。原书分别使用规范坏序列与频繁延拓，本文只在具体两类源上作比较。

## 1　量词与目标

所有集合、基数、可数性与良基性先在同一个背景 $V\models\mathrm{ZFC}$ 中解释。形式化时 $V$ 表示给定的 `Structure`。例如“可数列”是这个结构里定义域为其 $\omega$ 的函数图。以下的归纳、选取和坍塌都要在集合上表述。对真类只取定义式和实际用到的集合截面。

记 $K=K_{\rm DJ}$，其载体由 [`Dj_core_d`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreSlice.lean) 给出。设不存在满足 ZFC 并有可测基数的真类内模型。目标为

$$
 X\subseteq{\rm Ord},\quad |X|^V\le\mu
 \quad\Longrightarrow\quad
 \exists Y\in K\quad X\subseteq Y,\quad |Y|^V\le\mu .
 \tag{C}
$$

这里的真类内模型在 Lean 中用 [`Im_measurable_d`](../YesMetaZFC/SetTheory/InnerModel/MeasurableClass.lean) 表达。如何把任意传递见证替换成带参数定义的类，见[秩段编码](INNER_MODEL_RANK_CODE.md)。

原论文只用 $\mu=\aleph_1^V$。下文长为 $\mu$ 的连续链论证先取**不可数正则** $\mu$。§6 将已经证明的正则情形推广到奇异大小。覆盖集可以有很大的 $K$ 内基数。把外部大小界换成 $K$ 中的单射会改变命题。

**记号。** $\delta=(\mu^+)^V$。$\tau$ 表示最小反例高度，$\eta$ 是它在小壳中的原像，$\kappa$ 是逆坍塌的临界点。这里的 $\tau$ 与原论文固定的 $\aleph_{\omega_1}$ 无关。$J_a[R]$ 用仓库的宏层号，序数高度为 $\omega\cdot a$。$J_a(T)$ 表示从传递底集出发的 `Relative.Ja_value_d`。两者的初值和后继运算不同。$j[A]$ 表示逐点像，$j(A)$ 表示对象像。

## 2　已证明的归约

第 3 至 5 节保留原先的纸面归约。Lean 中针对两类实际提升分别实现取壳，活动分支的生成性改用[两次坍塌与临界点消去](DJ_MOUSE_ACTIVE.md)。

1. 若 (C) 失败，给反例取一个序数上界，用 [`dj_first_failure_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/Covering.lean) 选最小 $\tau$ 和 $X\subseteq\tau$。每个真初段中的 $\mu$ 小集合都有覆盖。所以 $X$ 共尾于 $\tau$，$\operatorname{cf}^V\tau\le\mu$。若 $K$ 内有从 $\tau$ 到 $\alpha<\tau$ 的单射，先覆盖 $X$ 的像，在 $K$ 中取逆像，便得矛盾。这给出 `Dj_failure_d.cardinal_l`。由 [`successor_below_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPrior.lean) 有 $\delta<\tau$。
2. [`Dj_failure_d.reduce_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverReduction.lean) 给出传递集合 $B$ 上的逆坍塌 $j$，及其在 $A,E$ 上的限制。$j(A)$ 是 $K$ 的秩切片，在 $V_\tau$ 内恰好读出 $K$，$j(E)=F=H_\tau^K$。$E$ 传递，$E\subseteq A$，且 $E\subseteq H_\eta^K$ 按仓库的遗传大小读法。尚无 $E=H_\eta^K$。$j\!\upharpoonright E$ 到 $F$ 的初等性由 [`Dj_chart_d.elementary_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverElementary.lean) 给出。
3. [`Dj_lift_d`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverEmbedding.lean) 与 [`below_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverBoundaries.lean) 保证 $j(\kappa)=\delta$，$j\!\upharpoonright\kappa=\mathrm{id}$，$\mu<\kappa<\eta<\delta$，$j(\eta)=\tau$，$X\subseteq j[\eta]$。特别地
   $$
   \forall u<\eta\quad j[u]\text{ 有 }K\text{ 覆盖},\qquad
   j[\eta]\text{ 没有 }K\text{ 覆盖}.
   \tag{1}
   $$
   前一半用 $j[u]\subseteq j(u)<\tau$ 和最小性，后一半用 $X\subseteq j[\eta]$。大小界始终是 $\mu$。在 Lean 中分别为 `small` 与 `large`。
4. 记 $Q=\kappa\times\kappa$。完整性 `Dj_agree_d` 说 $K$ 中每个 $\kappa$ 的子集或 $Q$ 的子集都是 $A$ 的成员。[`Dj_failure_d.missing_hull_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMissingExtension.lean) 已能在预留任意 $\mu$ 小参数集之后选取不完整的壳。其证明中真正使用的否定结论是 [`Dj_reduction_d.not_closed_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPointBound.lean)。下节把该结论用于一整族壳。
5. 由 [`dj_local_structure_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreLocalStructure.lean)，在 $K$ 中正则的 $\delta$ 处，有下列至少一个见证。一种是 $K$ 中大小严格小于 $\delta$ 的传递底集，生成 $H_\delta^K$。另一种是以 $\delta$ 为临界点并含有 $H_\delta^K$ 全部成员的可迭代层。前一个见证由 [`Dj_local_seed_d.predicate_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateSeed.lean) 编为 $K$ 中某个 $i<\delta$ 上的关系 $R$。第二个见证中的测度只对所给的层起作用。
6. 对上述第一种见证及不可数正则 $\mu$，[固定谓词篇](DJ_PREDICATE_LIFT.md) 已在 Lean 中完成。由 [`Dj_failure_d.no_seed_l` 与 `stage_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicate.lean)，任何实际的最小反例都排除了第一种见证，并且有第二种见证。

## 3　把遗漏要求改写为预先指定的参数

**引理 3.1（纸面）。** 固定 $\mu,\delta,\tau,X$ 和上述反例。存在一个大小至多 $\mu$ 的参数集 $D$，使每个满足第 2 节归约、且 $D\subseteq{\rm ran}(j)$ 的壳都不完整。

**证明。** 若有完整壳，[`full_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverDescentFloor.lean) 给出 $\tau=(\delta^+)^K$。若此等式不成立可取 $D=\varnothing$。否则固定 $F=H_\tau^K$ 和 $P$ 为所有生成界在 $\tau$ 以下的短鼠的集合。两者均由定义唯一确定，和选择的壳无关。[`region_size_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverRegionSize.lean) 给出 $V$ 中的单射 $m:F\longrightarrow\delta$。把 $m$ 放入 $D$，不要求 $m\in K$。

对 $\xi<\delta$ 写 $P_0(\xi,b)$ 表示 [`Dj_point_above_d`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPoint.lean)，未列出的参数固定为 $\omega,\delta,F,P,m$。令 $q(\xi)$ 为满足它的最小 $b<\delta$，无解时取 $0$。把 $q$ 也放入 $D$。若仍有完整壳，则对每个 $\xi<\kappa$，同一个壳的 [`point_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPointBound.lean) 已给出一个解。所以 $P_0(\xi,q(\xi))$ 成立。又 $\xi$ 被固定且 $q$ 在值域中，由函数取值的初等性，$q(\xi)\in{\rm ran}(j)\cap\delta=\kappa$。这就违背 `not_closed_l`。$\square$

这个论证只需把 $m,q$ 作为两个对象放进壳。若先选了带良基性性质的壳，再调用 `missing_hull_l` 另取一个壳，先前的良基性并不会自动继承。引理 3.1 使两次选取可以合并。

## 4　同时安排坍塌与可数反证

这里用 [Claverie，Lemma 2.12，页 10–12](https://www.uni-muenster.de/imperia/md/content/logik/b.claverie.covering_for_the_dodd-jensen_core_model_below_zero_dagger.pdf#page=10) 的双向搬运思想。下面特意写出在本项目需要的版本。原文的“广义坍塌鼠唯一”不随这个组合论步骤一同获得。固定谓词情形改用首个遗漏层的唯一性。

### 4.1　第一条链

一次备齐第 2 节所用反射公式以及参数。取足够高的传递反射集合 $W$，其中有 $\tau,\delta,X,F,P$、秩切片、图表和引理 3.1 的参数。令 $D_*$ 为所有必须逐点进入壳的对象，含 $\mu+1$ 的所有成员及 $X$ 的所有成员，$|D_*|\le\mu$。$X$ 自身另作为一个参数加入。将 $D_*$ 按长 $\mu$ 的表分配。不能要求第一步就装下 $D_*$。

从 $W$ 的一组固定 Skolem 函数出发，构造连续递增链

$$
 Y_\xi\prec W,\quad |Y_\xi|<\mu\quad(\xi<\mu),\qquad
 Y=\bigcup_{\xi<\mu}Y_\xi,\qquad
 j_\xi:B_\xi\simeq Y_\xi,\quad j:B\simeq Y.
$$

$Y_0$ 含有限个公共参数和 $\omega$，并逐点含 $\omega$。极限取并，后继把下一批指定对象、下述两类附加对象并入后再取壳。每步添入少于 $\mu$ 个对象。可用 $W$ 的良序选最小见证，把递归写成集合函数。外层反射只针对固定的有限公式表。$Y_\xi\prec W$ 的全初等性通过对集合结构的内部满足关系实现，并不要求 $W\prec V$。

* 对每个 $b\in Y_\xi$，若 $\operatorname{cf}^V b>\mu$，加进一个严格大于 $Y_\xi\cap b$ 全部成员且小于 $b$ 的序数。存在性由共尾度给出。$Y\cap b$ 的任一可数子集已包含在某个 $Y_\xi$，故在 $Y\cap b$ 中有严格上界。特别是临界点有不可数共尾度。对应 [`Lr_trace_d`](../YesMetaZFC/Model/SetTheory/LevyReflection/High.lean)。
* 对 $j_\xi$ 的每个指定构造，若提升关系不良基，选一条可数下降链，把该链用到的**目标坐标逐点**加入 $Y_{\xi+1}$。构造未定义就跳过。本步不要求下降列本身或其源模型属于 $Y_\xi$。构造可以有少于 $\mu$ 个，由当前壳中的参数索引。下文固定谓词只需一个构造。

由于 $Y$ 含 $\mu+1$ 的所有成员，对 $\alpha\in Y\cap\delta$，在 $Y$ 中取 $\mu$ 到非空 $\alpha$ 的满射，得 $\alpha\subseteq Y$。故 $Y\cap\delta=\kappa$ 是序数。$\delta$ 正则且 $|Y|=\mu$，所以 $\kappa<\delta$，$j(\kappa)=\delta$，$j$ 在 $\kappa$ 下逐点固定。加入 $\mu$、取后继保证 $\mu<\kappa$。

**如何得到原有归约。** 把 [`dj_pull_hull_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePullback.lean) 最后调用的小壳存在证明换成这条链。保留其描述、基族、核心大小及核心成员的四条反射式。其余读回证明只用所得的反射图。接着按 [`dj_cover_hull_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverHull.lean)、[`hull_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverEmbedding.lean)、[`window_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverWindow.lean)、[`reduce_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverReduction.lean) 的倒序收集预留集合与公式表，正序读取结论。各次预留都在实际取壳前完成，合并有限多个大小至多 $\mu$ 的表仍至多 $\mu$。必要时在 $W$ 中增加小层、有限程序和图表的实际满足关系，使这些集合运算在 $B$ 中有同样的读法。引理 3.1 在这个**同一个** $j$ 上排除完整性。

### 4.2　第二条链与精确交集

设顶层的某个提升不良基。把反证用到的源对象、各行的参数、读值所需的表分别列出。取一个足够大的正则 $\Lambda$，在 $H_\Lambda^V$ 中同时容纳这些集合、$B$、所用结构及其满足关系。以这些源对象为种子取大小小于 $\mu$ 的 $Z_0\prec H_\Lambda$。只需逐点含可数多个参数。写 $B^\xi=j^{-1}[Y_\xi]$，则 $B^\xi$ 连续递增，且并为 $B$。

在第 $n$ 步，由 $|Z_n|<\mu$ 和 $\mu$ 正则选 $\xi_n<\mu$ 严格递增，使 $Z_n\cap B\subseteq B^{\xi_n}$。取 $Z_{n+1}\prec H_\Lambda$ 包含 $Z_n\cup B^{\xi_n}$ 的全部成员，仍有大小小于 $\mu$。令 $Z=\bigcup_nZ_n$，$\xi=\sup_n\xi_n<\mu$。两侧包含分别由交错构造给出，所以

$$
 Z\cap B=B^\xi,\qquad \sigma:\bar Z\simeq Z,\qquad
 \sigma^{-1}(B)=B_\xi,\qquad
 \sigma\!\upharpoonright B_\xi=j^{-1}j_\xi .
 \tag{2}
$$

最后两个等式用传递坍塌唯一性。$B\in Z$ 与 $B\subseteq Z$ 必须分开。这里用的是前者。尤其不能先对顶层全部数据取一个随意的小壳，就声称它的交集是早期的一个 $B^\xi$。

### 4.3　反证如何在两端相接

两条分支均只在实际低表上应用 $j$。

**函数表示。** 源对象给出一族函数 $f$，其定义域 $d_f$ 与相邻比较表
$$
 T_{gf}=\{(v,u)\in d_g\times d_f:g(v)\in f(u)\}
$$
在 $B$ 中。目标元素写作 $[f,s]$，其中 $s\in j(d_f)$。成员读法为 $(t,s)\in j(T_{gf})$。要求等号表也用同一读法。若顶层有反证，在构造 $Z$ 时放入每个源函数及其表。设下标 $-$ 表示取 $\sigma$ 原像。由于式 (2)，

$$
 j_\xi((d_f)_-)=j(d_f),\qquad
 j_\xi((T_{gf})_-)=j(T_{gf}).
$$

若压缩后的源恰好是早期按同一规则选出的源，则**保留原来的目标坐标**就给出早期下降链。此时可用早期自行选择的另一条下降链 $[f_n,s_n]$。其所有 $s_n$ 均属于 $Y$，故 $v_n=j^{-1}(s_n)$ 有定义。因为 $j_\xi=j\sigma$ 在早期表上成立，读回得

$$
 v_n\in\sigma(d_{f_n}),\qquad
 (\sigma f_{n+1})(v_{n+1})\in(\sigma f_n)(v_n).
 \tag{3}
$$

这是顶层未提升的传递集合中的下降链，矛盾。前后两条链没有理由相同，论证也没有使用这种相同性。

**使用边界。** 两条分支都要核实三件事。压缩后的源与早期的规范选择相同。每一张被 $j$ 读取的表确在 $B$。早期选择的**任一**反证都能沿 $\sigma$ 返回。上述计算不能仅由“顶层有某个可迭代鼠”推出。涉及迭代时还要把失败迭代的坐标一并处理。

## 5　从生成到覆盖

**引理 5.1（纸面）。** 设 $u<\eta$，$p\in K$，$\mathcal F\in K$ 是一个由 $\omega$ 编号的有限元偏函数族，函数作用在 $K$ 的某个集合上。若
$$
 j[\eta]\subseteq {\rm cl}_{\mathcal F}(j[u]\cup\{p\}),
 \tag{4}
$$
则矛盾。

**证明。** 由式 (1) 取 $y\in K$ 覆盖 $j[u]$，$|y|^V\le\mu$。必要时在 $K$ 中与函数载体相交。把 $y$ 的**全部成员**和单个 $p$ 放进初始集合，在 $K$ 中逐步加进所有定义了的有限元函数值，最后取 $\omega$ 并。每条函数图在两端相同，$K$ 与 $V$ 有相同的 $\omega$，并对已有元素的有限列封闭。故所得集合包含式 (4) 的右端。在 $V$ 中计数，单步至多 $\sum_{n<\omega}\mu^n=\mu$，最终仍至多 $\mu$。这和 `large` 矛盾。$\square$

若给的是由 $K$ 中的集合结构和固定有限参数统一计算的可数函数族，先在 $K$ 中分离出图，再用引理。只知道对每个 $n$ 有一个 $f_n\in K$ 不够，必须保证整族或统一求值图在 $K$ 中。此区别也适用于可数个不可辨元。

**推论 5.2。** 在固定谓词分支，[固定谓词篇](DJ_PREDICATE_LIFT.md)给出单份覆盖。若没有小底集生成 $H_\delta^K$，由 `dj_local_structure_l` 得到共同可迭代层。[活动提升 §6](DJ_MOUSE_ACTIVE.md)在一个实际生成鼠中取小壳，沿逆坍塌把它送入提升目标，完成同一个反例的排除。

**应用。** 覆盖小于 $\lambda$ 的正则大小已经足够证明 $K$ 正确计算奇异 $\lambda$ 的后继。将这个较短的推论与局部结构放在一起，可尝试[直接构造奇异前驱的短列表](DJ_SINGULAR_LISTS.md)，消去无可测内模型分支中的重叠扩张子理论。

## 6　从正则大小到任意大小

[CoveringPieces](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringPieces.lean) 和 [CoveringTheorem](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean) 实现了下述归约。

令 $\nu=\operatorname{cf}\mu$，将 $X$ 写成 $\bigcup_{\xi<\nu}X_\xi$，其中 $|X_\xi|\le\mu_\xi<\mu$，每个 $\mu_\xi$ 是不可数后继基数。各取 $K$ 覆盖 $Y_\xi$，在 $K$ 中与某个共同的序数界 $\theta>\sup X$ 相交。因为 $|Y_\xi|^V<\mu$，必有 $|Y_\xi|^K<\mu$，否则 $K$ 内从 $\mu$ 到 $Y_\xi$ 的单射也是 $V$ 中的单射。

在 $K$ 中先形成 $P=\{y\subseteq\theta:|y|^K\le\mu\}$ 并取单射到一个序数。[cover_index_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/Covering.lean) 将对指标集的覆盖拉回原集合。给定 $\nu$ 以上、$\mu$ 以下的不可数正则大小界，对各 $Y_\xi$ 组成的集合用正则大小覆盖，再在 $K$ 中与 $P$ 相交，得 $D\in K$。在背景中 $|\bigcup D|\le |D|\cdot\mu\le\mu$，且 $\bigcup D$ 包含 $X$。无需把序列 $\langle Y_\xi\rangle$ 本身放入 $K$。

## 7　形式化进度

| 数学任务 | Lean 中的结果 |
|---|---|
| 锁定同一反例壳 | [`Dj_failure_d.missing_hull_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMissingExtension.lean) 在放入预留集后取得遗漏 |
| 两条连续链 | [`Dj_prepared_d.sync_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateSync.lean) 给出早期壳与第二次坍塌间的交换图 |
| 固定谓词提升 | [`dj_seed_cover_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicate.lean) 完成不可数正则大小、有局部底集这一支 |
| 迭代与缺失鼠 | [普通提升](DJ_MOUSE_ORDINARY.md)给出首次遗漏，[活动提升](DJ_MOUSE_ACTIVE.md)给出程序保持、单参数生成性与小覆盖 |
| 不可数正则大小 | [dj_regular_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringRegular.lean) 排除最小反例 |
| 任意不可数大小 | [dj_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean) 合并所有块，只输出一份覆盖 |
| 奇异基数的后继 | [dj_singular_successor_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringSuccessor.lean) 用下方的正则大小覆盖证明[后继正确性](DJ_SINGULAR_LISTS.md) |
