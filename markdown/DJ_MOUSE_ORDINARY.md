# 单测度分支中首只短鼠的普通提升

**Lean 结论。** 在[最小覆盖反例](DJ_COVERING.md)处取不可数正则 $\mu$。由 [mouse_hull_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseHull.lean) 取得共同的壳和首只遗漏短鼠 $s$。将 $s$ 移至临界点首次不低于 $\eta$ 的有限站 $(d,X,U)$。则在 $X$ 中存在 $W=J_a[U]$ 和 $Y=J_{a+1}[U]$，满足

$$
d\subseteq W,\qquad
\forall v<\eta\quad(\mathcal P(v)\cup\mathcal P(v^2))\cap W\subseteq B,
\qquad
\exists v<\eta\quad(\mathcal P(v)\cup\mathcal P(v^2))\cap Y\not\subseteq B .
$$

这里 $W\in X$、$Y\subseteq X$，允许 $Y=X$。见 [active_gap_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseGap.lean)。下面各节均有 Lean 证明。[活动提升](DJ_MOUSE_ACTIVE.md)接着处理新低表，直至得到一份覆盖。

## 1　两次坍塌怎样识别同一只鼠

$S$ 是 $\tau$ 短鼠基族在 $j$ 下的原像。[MouseInternal](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MouseInternal.lean) 用停点历史的向上绝对性和生成记录证明，每只属于 $B$ 的真实 $\eta$ 短鼠都在 $S$ 中。反向由基族初段定理给出。因此 $s$ 可取为实际鼠序下首个不在 $S$ 的 $\eta$ 短鼠。

对第二条链，额外放入当前生成界 $\eta$ 上的**整个**真实基族。它的原像是实际初段，比较记录在该初段上读回真实鼠序。若有比 $s_-=\sigma^{-1}(s)$ 更早的短鼠，它已在这个原像中，故原像中的首次性将其放入 $S_-=\sigma^{-1}(S)$。反向对 $S_-$ 的每个成员也可用同一比较记录。由 [Dj_first_d.pull_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MouseFirst.lean)，早期壳用 $\eta_-,S_-$ 唯一识别 $s_-$。这一步只对普通短鼠使用了全序。

## 2　临界点首次越过生成界

若 $s$ 的前 $\omega$ 个临界点都小于 $\eta$，[整列捕获](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseLine.lean)给出 $c=\langle d_i:i<\omega\rangle\in B$。其上确界 $b\le\eta$ 也属于 $B$。极限站的测度在该站内按 $c$ 的尾段测试。

对任一列和任一端点 $b>\omega$，反射两条事实。每个序数处都能形成按尾段判定的带迹层。某个含 $b$ 的层必不满足测度阶段条件，否则由并类的实际迹和 [Dj_total_d.inner_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureClass.lean) 得到可测基数内模型。两条事实的真值均由 [dj_tail_rules_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseTail.lean) 给出。

壳内给出的失败层与真实极限站比较时，尾段测试只量化已给集合。若失败层不高于真实站，其实际测度迹继承阶段条件，矛盾。故真实站的层号低于壳内失败层的层号，进而整个极限站在 $B$ 中。见 [capture_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseHeight.lean)。由 [root_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseRestore.lean) 在站内以原生成段和参数像恢复 $s$，违反 $s\notin B$。

于是 [finite_move_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseMove.lean) 给出最早的 $n<\omega$。将此前全部临界点和原生成段界在同一个 $u<\eta$ 之下，取 $r=u+1<\eta$。每个目标元素都是某个原函数的像在一份有限临界点列上的值。这些列在闭壳内，函数应用也在其中，所以 [generated_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseGeneration.lean) 给出 $X$ 由 $r$ 的成员和一个有限序数参数 $q$ 生成。

## 3　先证明统一良基性

第一条链对生成界、初段和初始移动位置的三个像预留坐标。在早期壳上识别普通鼠后，允许搜索**任意后续长度**的实际迭代。只要求代表函数的图在所选层内，相邻隶属由早期图可读的正表见证。表可以限制到某个 $v<\eta$ 的三重幂集内，这足以容纳二元关系及其传递闭包。

若顶层有下降列，第二次坍塌把实际历史压到一条可能较短的真实历史，相邻表逐行保留。于是早期壳能找到一条反证。它可以另选长度和下降列。回程使用 [copy_low_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseCopy.lean)，从两端已经对齐的初始站作**同长复制**。每张低表及其像的秩都严格低于对应根的临界点。两边的迭代箭头分别固定它们，所以复制方块在这些表上与 $\sigma$ 一致。预留坐标全被 $j$ 命中时，复制后的函数沿坐标原像给出真实的无限隶属下降列。见 [mouse_wf_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseWF.lean)。

[restrict_wf_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseRestriction.lean) 允许代表来自该站内任意较小的函数族。把 $B$ 中的比较表截到实际输入矩形，再在迭代层中用函数图逐对计算，两种方式得到同一个集合。因此只要另行保证低表可读，便可共用这份良基性证明。

## 4　普通函数足够时的矛盾

假设 $X$ 的低表全部在 $B$。取足够大的正则 $\Theta>\tau$，将 $(d,X,U)$ 迭代到 $(\Theta,M,P)$。前述低表在迭代中没有变化。以全部层内函数取商，[ordinary_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseFamily.lean) 给出常值图 $k:M\to M'$。它在 $\eta$ 下延伸 $j$，且有更强的共尾性

$$
 \forall z\in M'\quad\exists R\in M\quad |R|^V\le\mu\ \land\ z\in k(R).
$$

取代表的值域即可。由[共尾迹定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateCofinalImage.lean)，层内谓词片段的像拼成 $P'$，$k$ 保持带谓词的 $\Sigma_1$ 公式。[MeasureCofinal](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureCofinal.lean) 用共同传递界、纤维族与尾段族把正规测度公理送到目标。

若 $z_i\in P'$，用上式取 $R_i$，再改取 $A_i=R_i\cap P$，仍有 $z_i\in k(A_i)$。$\bigcup_{i<\omega}A_i$ 的大小至多 $\mu$，其中每个集合含一个 club。取公共点 $\xi$，则对每个 $i$，有界全称式 $\forall t\in A_i\ (\xi\in t)$ 的像给出 $k(\xi)\in z_i$。故 [countable_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseIntersection.lean) 和原有的可数交判据给出目标的真实可迭代性。此处只用 $k(\Theta)\ge\Theta>\tau$。

最后，在目标层以 $\tau+1$ 和参数像取规范壳，坍塌为一只属于 $K$ 的生成鼠。逆坍塌固定 $\tau$ 以下的序数。在这只鼠中取包含 $j[r]$ 的小覆盖和参数的规范壳，沿逆坍塌送出，再沿复合提升拉回。生成性给出整个 $X$。因 $\eta$ 以下的像都低于 $\tau$，原小壳就覆盖了 $j[\eta]$，与反例矛盾。见 [mouse_cover_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseRange.lean) 和 [not_readable_l](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverMouseOrdinary.lean)。

由此可以取首次出现壳外低表的宏后继。若前驱序数高度小于 $d$，则前驱属于 $V_d$，整个后继包含于 $V_d$。每个测度正集在 $d$ 中无界，故后继上的测度迹为空。由纯层的低编码完备性排除此例，得到开头的结论。
