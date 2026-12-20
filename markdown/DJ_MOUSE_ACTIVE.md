# 单测度分支的活动提升和有限生成

[正则大小覆盖](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringRegular.lean)的最后两步是 [Dj_mouse_hull_d.generated_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveFinite.lean) 和 [Dj_regular_lift_d.cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveRange.lean)。本篇按已通过 Lean 的证明叙述。沿用[普通提升](DJ_MOUSE_ORDINARY.md)的反例壳 $j:B\to V$，记 $j(\eta)=\tau$。严格说，Lean 的目标是反射得到的传递集合。对每个 $v<\eta$，逐点像 $j[v]$ 可由 $K$ 中一个背景大小至多 $\mu$ 的集合覆盖，$j[\eta]$ 却没有这样的覆盖。

## 1　首个缺口和首个检测等级

第一只遗漏短鼠经有限次移动得到 $(d,X,U)$，其中 $\eta\le d$。将其迭代到足够大的正则点 $\theta>\tau$，记末站为 $(\theta,T,V)$，临界列为 $\langle c_i:i<\theta\rangle$。$V$ 为背景 club 滤子在 $T$ 上的迹。取最早的
$$
 W=J_a[V],\qquad Y=J_{a+1}[V]\subseteq T
$$
使 $Y$ 出现 $B$ 外的低表。低表指某个 $v<\eta$ 上的子集或二元关系。已知 $\theta\subseteq W$，允许 $\theta\notin W$，也允许 $Y=T$。在 $W$ 内部只读 $V\cap W$，在 $Y$ 上则可询问新纤维是否属于 $V$。

[运算表](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateFiniteOperations.lean) $P$ 的一行 $\langle n,F\rangle$ 表示 $F:W\to W$ 是第 $n$ 级无参数程序。该表由最小闭性定义。零级含有规范 $\Sigma_1$ 选值的带标记求值器、恒等和坐标图。各级对配对、复合、测度判定 $Q$ 与低值读回 $R$ 封闭。还可提高等级，或在严格较低级测试有解时取按规范序最小的成功输入。失败统一用空集表示，成功用单点集表示。参数用截面 $F(\langle p,i\rangle)$ 传入。

[后继名字消去](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateMeasuredTable.lean)给出某个最低等级 $n$ 和
$$
 x=\{i\in D:F(\langle p,i\rangle)\ne\varnothing\}\notin B,
 \qquad F\in P_n,\quad p,D\in W,\quad D\subseteq v\ \text{或}\ D\subseteq v^2.
$$
每个较低等级的同类测试截面都在 $B$。比较的是一个给定宏后继里的程序等级。整个构造使用普通短鼠的比较定理，无须给所有高阶测度程序另定义鼠序。

## 2　提升的保持范围

当 $n=0$，取 $W$ 内的函数作代表。当 $n=m+1$，取 $P_m$ 的带参数截面在低序数域上的实际限制。所有代表图均属于 $Y$，因而[同长复制得到的良基性](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseWF.lean)适用。比较表交给 $j$ 读取。[活动提升](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveLift.lean)给出传递层 $W'$ 和常值图 $j^*:W\to W'$，它在 $\eta$ 以下等于 $j$。

**高度。** 对早期临界点 $c_i$，将代表的输出截到 $c_i$ 以下，其余位置填入一个低值。[截断图](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveBound.lean)属于第 $i$ 站。以这张图和原目标坐标为编号，得到 $j^*(c_i)$ 的大小界。第 $i$ 站的内部正则性给出截断输出的一个严格上界，因而 $j^*$ 在该点连续。取闭包点得到[不动点 club](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveFixed.lean)。两层的端点或高度都为 $\theta$，目标谓词也是 club 迹。

**后继。** 若端点属于 $W$，根上的移位固定最早缺口。由[局部运算图定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateLocalOperations.lean)，包含 $W,\theta$ 的相对基本运算闭集分别包含所有程序图，故移位逐张固定程序。移位在代表上作用并传到商，由有限支撑得到目标宏后继的可迭代性。若端点只是高度，取共同末站的相应初段即可。见 [iterable_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveIterable.lean)。

**程序。** 给定 $a\in W$，写 $w=F(\langle a,z\rangle)$。在测度一集合上，$Q(F)(a)$ 是 $w\ne\varnothing$ 时的 $\{a\}$，否则为空。$R(F)(a)$ 是 $w\in z$ 时的 $\{w\}$，否则为空。后一读法的失败情形用[正规性](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveReturn.lean)证明。若仍在正集上回归，就会有一条正的常值纤维。两种读法均是有界公式。取共同不动点，在 $m<n$ 时经过逐点代表，在 $m=n$ 时经过常值图，得到
$$
 \forall m\le n\ \forall F\in P_m\ \exists F'\in P'_m
 \quad j^*(F(a))=F'(j^*(a))\quad(a\in W).
$$
普通最小选值只调用严格较低级的逐点保持。[preserve_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActivePreservation.lean) 的归纳覆盖内部有限程序。

## 3　单点扩张和临界点消去

可把 $q=\langle D,p\rangle$ 选在根到末站的箭头值域中。首先，根上的首个缺口前驱映到 $W$。若层号错开，较早一侧的遗漏表就出现在另一侧的旧层。这里用[后继的最小闭性](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateClosedImage.lean)逐元素搬运后继。其次，$D,x$ 为低表，$F$ 属于箭头值域，从而存在合适参数的有界断言可反射。见 [root_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveWitness.lean)。

取 $\omega,v<s<\eta$。记 $A_i$ 为 $W$ 中由 $s$ 的全部成员、$q$ 和 $c_j\ (j<i)$ 生成的最小基本运算及 $P_n$ 闭集。添一个点 $z$ 后，所得元素有标准形
$$
 F(\langle p,z\rangle),\qquad F\in P_n,\quad p\in A_i.
$$
这类值包含旧壳和新点，对配对及同级程序封闭。验证基本运算时，将全部新实参合入默认输入，公式码与有限赋值仍在旧壳中。见[单点扩张](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateMeasuredAdjunction.lean)。

对任意给定测度正集，可把 $c_i$ 移到落在其中的更晚临界点。该图固定以前的临界点和根常数，因而固定 $A_i$ 的每个元素。将上节单点判定反射回来，便能用 $c_i$ 本身计算所有旧壳实参的 $Q,R$。特别地，若 $w=F(\langle p,c_i\rangle)<c_i$，则 $R(F)(p)=\{w\}$。取并得 $w\in A_i$。由[首次出现定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateMeasuredFirst.lean)和临界列的严格递增性，对所有 $i<l\le\theta$，
$$
 A_l\cap c_i=A_i\cap c_i.
$$
这是 [remove_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveRead.lean)。它也适用于非标准有限的 $i$。

## 4　比较两次坍塌

对极限长度 $l$，令 $e_l:R_l\to W$ 是 $A_l$ 的逆坍塌，$R_l=J_{b_l}[D_l]$。定义 $c_i^l=e_l^{-1}(c_i)$，令 $\beta_l$ 是像低于 $\theta$ 的序数段。旧壳中的每个低序数都严格小于下一临界点，这可将下一点移入该序数以上的尾集得出。因此 $c^l$ 连续、严格递增且共尾于 $\beta_l$。若 $\theta\in W$，由一级初等性回拉真实测度阶段。否则 $\beta_l$ 是 $R_l$ 的高度。[坍塌列](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveReduced.lean)给出 $\beta_\theta=\theta$。

每个实参已在严格较早的壳里，故以后各点都给出同一测度判定。由此 $D_l$ 正是 $c^l$ 的尾滤子在 $R_l$ 上的迹。对后继中要用的滤子，只要求正集遇到列的每个尾段，且后继中包含某个尾段的集合为正。长度 $\omega$ 时取尾滤子，长度 $\theta$ 时可取背景 club 滤子。后一种情形只对已经有尾段判定的集合使用二者的一致性。

[沿逆坍塌读程序](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActivePull.lean)时，普通最小成功者属于壳，因为闭壳包含答复及其并。测度操作由上述尾段读法检验。这样每个 $F\in P_n$ 都有同级程序 $G$ 满足 $e_l G=F e_l$。由于 $D$ 的全部成员都固定，原来遗漏的 $x$ 仍在坍塌层的宏后继中。

* $l=\theta$ 时，按同一 club 滤子比较两层。若 $b_\theta<a$，则 $x\in W$，矛盾。因此 [全长壳的坍塌](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveFull.lean)恰为 $W$。这里得到 $R_\theta=W$，尚未断言 $A_\theta=W$。
* $l=\omega$ 时，若 $c^\omega\in B$，则 $\beta_\omega=\bigcup\operatorname{ran}(c^\omega)\in B$。若端点可见，原壳中首个尾滤子失败站截住了层号。否则 $b_\omega\le\beta_\omega$。在壳中再算一个宏后继就有 $x\in B$，矛盾。见 [omitted_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveCapture.lean)。

由 §3，$c_i^\omega$ 和 $c_i^\theta$ 都等于 $A_i\cap c_i$ 的序型。若某个 $i<\omega$ 满足 $\eta\le c_i^\omega$，将 $e_\theta^{-1}(q)$ 与 $c^\theta\upharpoonright i$ 配成一枚参数 $p_0\in W$。任一包含 $s$ 的全部成员与 $p_0$ 的同级闭集，其 $e_\theta$ 像包含 $A_i$，故原闭集包含 $\eta$ 的每个元素。见 [generates_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveGeneration.lean)。

## 5　为何一定有这样的有限位置

若所有 $c_i^\omega<\eta$，由下面的预留机制得到 $c^\omega\in B$，与 §4 矛盾。

1. 把根到高站的迭代箭头分解为经过第 $\omega$ 站的两段。第二段值域包含 $W,q$ 及所有程序图。把一次测度运算的实际纤维在较小站中分离，搬运其图，再比较谓词。由程序的双向归纳和图的唯一性，两边最小程序壳在该站的临界点以下逐点相同。[catalog_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverActiveStation.lean) 在这一站里仅用一个参数打包载体、规范序、解释器、等级、生成界和根参数。
2. 选反例壳的第一条链时，对前缀中的每个目标参数三元组识别早期首只短鼠、有限移动和随后的第 $\omega$ 站。对该站的**所有**参数，保留合法序型列经早期逆坍塌逐项映出的整条序列。每个参数至多给一列，站的大小受前缀的同一无限界控制。见[预留的大小证明](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseProjectedReserve.lean)。
3. 取第二次反射壳时放入 $c^\omega$。借助[内部有限推导秩](../YesMetaZFC/SetTheory/FinitaryRanks.lean)核验[程序与闭壳的最小性](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseCatalogImage.lean)，早期壳提供的计算在背景仍有效。两条链的交换图保证第一条链预留的对象恰为 $\langle j(c_i^\omega):i<\omega\rangle$。用自然数固定性逐行反射，得到 [projected_sequence_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseProjectedLine.lean)。

## 6　在 K 中取一份覆盖

将 $W',\theta,j^*(p_0)$ 打包成目标可迭代后继里的一件对象。由 [mouse_range_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseRange.lean) 先取含它且固定 $\tau$ 以下序数的生成鼠，再在这只鼠中以 $j[s]$ 的小覆盖和该对象的原像为种子，在 $K$ 中取通常的规范 Skolem 壳 $H$。其像 $C$ 包含全部目标程序图并可逐图求值。由 §2，$(j^*)^{-1}[C]$ 是第 $n$ 级闭集。由 §4、§5 的生成性，它包含 $\eta$ 的每个元素。

因此 $j[\eta]\subseteq C\cap\tau\subseteq H$，且 $H\in K$、$|H|^V\le\mu$。这就排除了最小反例。整族程序在 $K$ 中的收集问题由同一普通 Skolem 壳解决。证明没有要求整个提升目标属于 $K$。
