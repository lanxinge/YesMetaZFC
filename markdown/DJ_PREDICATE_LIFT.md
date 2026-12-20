# 固定有界关系上的提升　从首个遗漏层到覆盖矛盾

**已形式化的命题。** 在[主文](DJ_COVERING.md)的假设下，令 $\mu$ 不可数正则，$\delta=\mu^+$。若 $H_\delta^K$ 有 `Dj_local_seed_d` 所述的小传递底集，则每个大小至多 $\mu$ 的序数集合都被一份同样大小界的 $K$ 中集合覆盖。Lean 入口为 [`dj_seed_cover_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicate.lean)。同文件的 `Dj_failure_d.stage_l` 将剩余反例归到[单测度鼠分支](DJ_MOUSE_LIFT.md)。

**证明次序。** [`predicate_tables_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateLift.lean) 在首个遗漏层上给出第一投影的下界和一个新的一元定义。第一投影只控制正 $\Sigma_1$ 截面。为排除含失败标记的全部一级测试，还要用 [§5 的提升](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateImage.lean) 和[生成定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestGeneration.lean)。高阶情形由 [`high_target_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestLift.lean) 形成实际的商，再用[逐点真值](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestSigma.lean)、[层识别](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestLevel.lean)及[常值保持](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestPreservation.lean)取得矛盾。奇异大小需另用主文 §6。

这里沿用 [Magidor §1](https://www.academia.edu/84292804/Representing_Sets_of_Ordinals_as_Countable_Unions_of_Sets_in_the_Core_Model) 的有限复杂度思想，但改为**最小化新关系的测试等级**，不再对全部壳和过渡图取有向极限。低一级比较表恰好因此可以搬运。它和[单测度分支](DJ_MOUSE_LIFT.md)共用同一种取商方式，均不要求 $\operatorname{cf}\eta>\omega$。

## 1　真正的起点

固定 $R\subseteq i^2$，$i<\delta$，$R\in K$，使 $H_\delta^K\subseteq J[R]=\bigcup_a J_a[R]$。由 [`predicate_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateSeed.lean) 有此关系。在取壳前只需额外放入 $i,R$。由主文引理 3.1 预置遗漏条件，按主文 §4 的链取壳，§7 将说明早期要收集哪些坐标。记

$$
 L=J_\eta[R],\qquad N=J_\tau[R],\qquad
 M=J_a[R],\qquad M^+=J_{a+1}[R].
$$

这里 $M^+$ 只表示再作一次宏后继。[层值的向上绝对性](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateMap.lean)和[首个遗漏层的构造](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateHull.lean)给出下列性质。

* $i<\kappa$，$j(R)=R$，$j(L)=N$，$j\!\upharpoonright L$ 保持有界公式，$\mathrm{Ord}\cap L=\eta$，$\eta$ 是极限序数。
* $\eta\le a$。对 $v<\eta$，$M$ 中的 $v$ 的子集和 $v^2$ 的子集均在 $L$ 中。$M^+$ 中至少有一份这种有界编码 $x\notin L$。
* 对每个 $v<\eta$，$M$ 中没有 $\eta\hookrightarrow v$。更强地，若 $T\in M$ 传递且 $M$ 有 $T\hookrightarrow v$，则 $T\in L$。

第二点是 [`Ra_first_gap_d.old` 与 `new`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateBoundedGap.lean)，第三点是 [`gap_small_l` 与 `gap_cardinal_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateCollapse.lean)。将小单射的值域和被拉回的隶属矩阵送回 $L$，在目标中取真实良基坍塌。其传递像既在 $J[R]$ 中又在 $H_\tau^K$ 中，故由 [`predicate_part_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateRegion.lean) 属于 $N$。经 $j$ 反射回 $L$。这里不需要 $\tau$ 在 $K$ 中正则。

**单测度分支也可用的结论。** [`Dj_lift_d.predicate_complete_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicate.lean) 只用 $i<\kappa$、$R\in K$、$j(R)=R$ 和壳的共同条件。若任何 $v<\eta$ 上的有界编码在 $J[R]$ 中出现而不在 $L$ 中，取超过其出现位置的极限，再取首个缺口。以下证明不使用 $a<\delta$，故排除了这样的编码。底集假设只在选出一份能生成所缺编码的 $R$ 时使用。

**唯一性。** 对固定的 $(\eta,R,L)$，若 $a<a'$ 都满足第二点，则 $J_{a+1}[R]\subseteq J_{a'}[R]$，前者的 `new` 与后者的 `old` 冲突。因此 $a$ 是唯一的。不需要指定某个“最小的新关系”。

**高度约定。** 对 $\gamma<\eta$ 总可找极限 $u$ 满足 $\gamma<u<\eta$。由 [`ja_inner_limit_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateGapGeneration.lean)，取一个包含 $\gamma$ 的较早层，它的序数截面在 $L$ 中，且对后继封闭。后文的支撑界都可这样增大。$R\in L$，因为 $i\in L$，$L$ 能形成 $i^2$ 并按谓词切取它。因而在所有后继层中 $R$ 同时可作为集合参数使用。

## 2　从新关系得到有限级的生成

### 2.1　宏后继上的名字消去

对传递而 rud 闭的 $U=J_b[R]$，若 $R\in U$，则

$$
 J_{b+1}[R]\cap\mathcal P(U)=\operatorname{Def}(U,\in,R).
 \tag{2.1}
$$

右侧允许有限多个 $U$ 参数。先看从右到左。用 $U^k$ 上的真值表做公式归纳。原子表用相等、隶属、坐标置换和谓词切取，合取与否定用交和相对补，存在量词用投影。每张有限元表由以 $U$ 为一个对象的有限次 rud 运算给出。参数切片仍是同样的运算。故所有子集都在宏后继中。

反过来，对构造一个对象的有限 rud 表达式给出名字。常数 $c\in U$ 用基名，整个 $U$ 用族名 $\{z:z\in U\}$。族名由有限多个分支组成，每个分支在 $U$ 的一个有限幂上用公式选参数，返回较低深度的名字。比较两个基名用原子公式。比较其他名字时，把 $s\in t$ 展开为 $s$ 等于 $t$ 的某个成员名，把 $s=t$ 展开为两边成员名互相有相等的代表。若一侧是基名 $c$，枚举其成员就是枚举满足 $z\in c$ 的基名。先按名字深度之和定义等号测试，两个基名直接停止，再用等号定义隶属测试。

逐个运算检查此表示封闭。配对添两个分支，差集在分支上添不属于右侧的测试，并集展开两次枚举，乘积与坐标置换把返回值改为有序对或三元组名。取值域从对名读第二坐标，隶属关系加上述隶属测试。取纤维先固定左坐标，再把右坐标满足配对测试的分支组成一个新的族名。若配对的形状不显式，可枚举二重并中的两坐标，再用配对等式核对。谓词切取测试是否属于基名 $R$。因而对任何后继层对象 $t$，$z\in t$ 在 $z\in U$ 上有一个 $U$ 公式。取 $t\subseteq U$ 得反包含。以上“有限”均为背景中的有限。

**形式化中的名字。** [截面构造](../YesMetaZFC/Model/SetTheory/Internal/DefinableRange.lean) 用满射 $f:U\to B$ 命名传递集 $B$ 中的元素。只要求关系 $Q(s,t)\iff f(s)\in f(t)$ 由 $U$ 上的一条内部程序判定。给定可定义的 $H$，令 $g(p)=\{f(s):H(p,s)\}$。检查 $g(p)\in g(q)$ 时，寻找 $H(q,s)$ 且 $g(p)=f(s)$ 的旧名字 $s$。比较 $g(p)$ 与 $f(s)$ 时用 $Q$ 比较旧名字的前驱集，就能处理同一对象有多个名字的情形。每轮[保留原元素与旧名字，同时加入全部三参数截面](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateNameExtension.lean)。由[截面族定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/RelationRudimentary.lean)，这样的族容纳全部十三种基本运算以及整轮微后继。[可命名性](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateNameRudimentary.lean) 是背景模型内的公式，因此可以沿内部 $\omega$ 作归纳。最后把集合的名字作为一个参数传入，只需判定 $Q(\langle0,z\rangle,p)$。

对 §1 的 $x$，因 $v^2\subseteq M$，式 (2.1) 给出定义 $x$ 的单个公式及参数 $p$。$x$ 自身未必在 $M$。直接把它当作 $M$ 中的 Skolem 参数会使证明失效。

### 2.2　选值的层级

以下用选值操作逐级增加表达力，避免把高阶 Levy 公式的有界收集性质强加给 $M$。在含 $\omega$ 和 $R$ 的各个 Jensen 层 $U$ 上，取其规范良序 $\lhd_U$。

1. 第一级包括 rud 运算、有限列的读写和仓库的规范 $\Sigma_1$ 选值。用公式码、变量位置与实参列作输入，未定义时返回带失败标记的空值，成功时返回带成功标记的值。标记可用 $0,1$。一级测试是有限计算后对等号、隶属、谓词、$\lhd_U$ 和成功标记所作的布尔组合。
2. 已有第 $r$ 级，给每个第 $r$ 级测试 $P(z,\vec x)$ 添一个操作。若有见证，输出 $\lhd_U$ 最小的 $z$ 及成功标记，否则输出失败。保留旧操作，并准许任意有限复合。得到第 $r+1$ 级。操作的下标是无参数的程序码，任意集合参数都从输入提供。
3. 记 $H_r^U(S)$ 为含 $S$ 且对前 $r$ 级操作闭合的最小集合。它恰由有限项求值给出。原子公式已有测试，布尔运算不增加等级，一个无界存在量词可用下一级成功标记判定。因此每个一阶公式都有某个有限等级的测试。

**一致可定义性。** 对每个固定的内部 $r$，在 $U$ 上可用一个一阶公式判定“程序 $c$ 在实参列 $s$ 上返回 $y$”。一级的规范图由 [`pr_skw_read_l` 的使用处](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSkolemImage.lean) 给出，规范序可用 [层内序历史](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMap.lean) 读取。求值有限复合时，量化一张有限逐行结果表，逐行核对操作。所有实际需要的有限列都属于 $U$，由配对、并和内部有限归纳得到。若 $r$ 级已有判定式，则 $r+1$ 级的单步选择可写成“测试成功且无更小成功者”，失败可写成“无成功者”。再用有限结果表处理复合。这个递归在背景中**生成公式码**。它不在 $U$ 中产生一个能判定自身全部真理的单一公式。

**保持性。** 称映射保持 $r$ 级，指它保持原子测试并逐项交换至多 $r$ 级的操作，包括失败标记。一级由带谓词的 $\Sigma_1$ 初等性给出。特别是 [`Spred_s1map_d.sw_graph_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSkolemImage.lean) 同时说明图的正向传输和目标成功值的原像存在。后者使失败标记也被保持。规范序由 [`order_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrderMap.lean) 保持。有限项用结果表归纳。

若 $H=H_r^U(S)$，$r\ge1$，则 $H$ 在 $U$ 中是带谓词的 $\Sigma_1$ 子结构。一级操作给出每个真见证问题的见证，见 [`spred_s1sub_of_witness_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaTarski.lean)。若 $S$ 含 $u+1$ 的全部成员、$i,R,\omega$，其中 $i,\omega<u$，坍塌逐点固定 $u+1$，也固定 $i^2$ 中的每个有序对，故固定 $R$。由 [弱凝聚及层高比较](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaCondensation.lean)，坍塌载体是 $J_c[R]$，$c\le b$。逆坍塌保持 $r$ 级。归纳步中，若大层有成功者，最小成功者本身在 $H$，若小层有更小成功者，则映到大层仍成功，矛盾。若大层无成功者，小层也不会有。这同时证明坍塌后的层由坍塌后的种子生成。


### 2.3　最小化第一次能看见新关系的测试

对每个内部正整数 $r$，考察下述事件 $D_r$。存在 $v<\eta$、$M$ 中的有限参数列和第 $r$ 级的一个测试，它在 $v$ 或 $v^2$ 上截出的集合不属于 $L$。这里截出的集合必属 $M^+$，因为 §2.2 的求值式在给定等级下可定义，再用式 (2.1)。因 §1 的新编码和 §2.1，至少有一个这样的等级。取
$$
 n=\min\{r\ge 1:D_r\}.
 \tag{2.2}
$$
这个选择不涉及任何外部标准自然数假设。$n$ 由 $\eta,R,L,M$ 确定，不要求 $x$ 或参数由 $j$ 固定。

**生成引理。** 有一个极限 $u$ 满足 $\max(i,\omega)<u<\eta$ 和一组有限参数 $p$，使
$$
 M=H_n^M((u+1)\cup\{R\}\cup p).
 \tag{2.3}
$$

**证明。** 取见证 $D_n$ 的新关系 $x$、域界 $v$ 及参数 $p_0$。把 $u$ 选在 $v$ 之上，取式 (2.3) 右侧用 $p_0$ 生成的壳。若它坍塌到 $J_c[R]$，则 $c\le a$，逆坍塌保持第 $n$ 级，所有被测试的低序数和有序对逐点不动。故在坍塌层用同一测试和坍塌参数取出的仍是 $x$。由式 (2.1) 得 $x\in J_{c+1}[R]$。若 $c<a$ 则 $x\in M$，由 `old` 得 $x\in L$，矛盾。因此 $c=a$。原壳未必是全层，但**传递坍塌**正是全层。取 $p$ 为 $p_0$ 的坍塌像，得式 (2.3)。$\square$

## 3　低表引理

若 $n>1$，置 $m=n-1$。允许任意有限个 $M$ 参数。每个 $m$ 级测试在界低于 $\eta$ 的有限乘积上截出的表都属于 $L$。

**证明。** 一元和二元情形由 $\neg D_m$。一般情形在 $L$ 中取一个严格超过所有坐标界的极限 $w<\eta$，再由 [`ja_square_into_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrdinalCompression.lean) 在 $L$ 中取 $w^2\hookrightarrow w$。以固定长度逐次配对。合法性和解码只需在小集合上找见证，函数图可用第一级基本运算读取。把配对图和 $w$ 当作参数，编码后是一元 $m$ 级测试。由 $\neg D_m$ 得编码表在 $L$ 中，再在 $L$ 内解码。$\square$

这一步把“所有低一级壳之间的过渡图都在 $L$ 里”削弱为“每个实际送出的比较表在 $L$ 里”。它避开构造全部有向系，也不用从生成性推回层内的基数性。已有的 `gap_cardinal_l` 与 `recover` 保留为独立结论。

## 4　高一级的提升

设 $n=m+1>1$。允许的代表 $(f,s)$ 由一个带 $M$ 参数的 $m$ 级项 $f$、定义域 $0<v<\eta$、坐标 $s<j(v)$ 给出。用失败标签保证全域。$f$ 表示项在这些输入上的取值，不要求整张函数图属于 $M$。等号、隶属、谓词和其他 $m$ 级测试按低表定义。例如
$$
 [g,t]\mathrel{\hat\in}[f,s]
 \quad\Longleftrightarrow\quad
 (t,s)\in j(\{(y,x):g(y)\in f(x)\}).
 \tag{4.1}
$$
先把各输入界放进共同的有限乘积，也可用 §3 的配对图编码成一个界。各测试表都属于 $L$。逻辑恒等式和函数图在共同域上的逐点关系经 $j$ 仍成立，故等号是同余。用规范选值给不同代表的对称差取一个见证，得商外延。先假设良基，§7 消除此假设。记传递坍塌为 $M'$，常值映射为 $j^*$。

**逐点真值。** 任意带代表参数的有界问题，以及有界矩阵前添存在量词的问题，在商中为真当且仅当对应低表接受目标坐标。原子式和布尔运算由定义。对存在式，在正点上给出见证的规范选值项仍是允许的代表，负点采用失败标签。反向将候选见证的额外输入加入共同域再投影。这也给出 $\Sigma_1$ 选值图在两端的一致性。因而商 rud 闭，每个点从对应的代表取得[实际层生成证书](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaWitness.lean)，由 [`ra_covered_level_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaCondensation.lean) 成为一个真实 Jensen 层。

**低序数。** $s\mapsto[\mathrm{id}_v,s]$ 是 $j(v)$ 到 $j^*(v)$ 的保序同构，满射性见 §5 末段的等值表计算。对每个 $\alpha<\eta$ 得 $j^*(\alpha)=j(\alpha)$。谓词等于属于常值对象 $j^*(R)$，而 $R$ 是 $i$ 上的关系，$i<\kappa$，故 $j^*(R)=R$。于是 $M'=J_{a'}[R]$。

**直到第 $m$ 级。** 规范良序比较可用 §2.2 的局部序证书读出。对任意代表参数，所需的有界部分与存在见证表已经传输。其后每一次最小选值均按项复合给出代表。若商中有更小的成功者，将其与原代表放入共同域，表上逐点的最小性给出矛盾。失败标记同理。对等级和程序作归纳，得到所有 $m$ 级测试的逐点读法。

**再升一级。** 现在只需常值参数。若商中有 $[f,s]$ 满足 $m$ 级测试 $D([f,s],j^*(\vec p))$，则
$$
 s\in j(\{x:D(f(x),\vec p)\}).
$$
源表不空，故 $M$ 中有成功者。正向取常值像。把“存在一个严格更小的成功者”也作为存在问题反射，即得新选值的最小性和失败的保持。因而 $j^*$ 保持 $n$ 级。这一论证没有要求 $j$ 定义在 $M$ 上，也没有对商中所有参数宣称 $n$ 级逐点读法。

## 5　一级的提升

若 $n=1$，没有可供 §3 使用的低一级 Skolem 壳。此时直接使用 $M$ 内的函数。允许任意非空序数 $u<\eta$ 作定义域。代表为
$$
 (f,s),\qquad f\in M,\quad {\rm dom}(f)=u,\quad s<j(u).
$$
对两个代表 $(g,t),(f,s)$，用
$$
 [g,t]\in^*[f,s]\iff
 (t,s)\in j(\{(y,z)\in v\times u:g(y)\in f(z)\})
 \tag{5.1}
$$
定义隶属，其中 $v={\rm dom}(g)$。等号把右侧隶属换成相等。

**比较表在何处。** 函数的值域属于 $M$。用 [`ja_separation_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSeparation.lean) 在 $M$ 内作有界分离，得表在 $M$。它是 $\max(u,v)^2$ 的子集，故由 `old` 已在 $L$。对多元表，先在 $L$ 中把有限多个定义域并入共同极限界 $w<\eta$，用 $L$ 的 $w^2\hookrightarrow w$ 逐次配对。编码后的子集由 `old` 返回 $L$，用同一张配对图解码。每一次合并的配对图都在 $L$，所以 $j$ 同时搬运坐标和表。逻辑恒等式都在共同坐标域上逐点成立，应用 $j$ 得等号为同余并且式 (5.1) 良定义。不能用 $j(f)$ 作定义，因为 $f$ 未必属于 $L$。

**有界真值。** 对有界公式 $\varphi$，它在商上的真值等价于目标坐标落在相应真值表的 $j$ 像中。原子式和布尔联结词已经处理。考虑 $\exists z\in f(x)\ \psi$。给定其他有限个函数，在编码后的共同域上真值为正的那些点，候选见证均在 $\bigcup{\rm ran}(f)\in M$ 中。以此作有界池，用 [`ja_uniform_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateChoice.lean) 取统一见证。可先给池添 $\varnothing$，在阴性点上规定只取 $\varnothing$。得到一张在 $M$ 中的函数图，扩充到整个编码界时对非法码也给默认值。把见证行对应的表送到目标即得所求见证。反向把给定代表与原参数取共同域，投影该表即可。涉及内部公式码时，在背景中按内部语法树对每个子式构造表，逐步在 $M$ 中用 rud 运算和有界选择。此处只需每张表属于 $M$。

**常值图与共尾性。** 用定义域 $1$ 的常值函数得到 $j^*:M\to M^*$。上一段给出有界初等性，外延性也可对两个不同代表逐点选取对称差见证得到。每个 $[f,s]$ 属于 $j^*({\rm ran}(f))$，故常值图在成员意义下共尾。若目标满足一个有界矩阵的存在式，取包含其见证的常值界，把存在式改写为有界存在式反射。于是 $j^*$ 是 $\Sigma_1$ 初等的。

**恢复层和序数。** §7 将给出良基性。取传递坍塌后，有限个输入都可放在一个常值界内。在原层取共同的传递容器 $T$ 和它的一步 rud 闭包 $E$。每个基本运算对 $T$ 上输入的输出都在 $E$，这是有界断言，可搬到两份常值像上。对谓词，先取 $R\cap T$，在 $T$ 的像内用这个截面的像判定，再与实际输入求交。故坍塌层对 rud 和谓词切取均闭合。可按 [`dj_real_rud_closed_l` 和 `dj_real_ra_closed_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureAmenability.lean) 的公共界证明移植。由 [`spred_cofinal_level_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSigmaCondensation.lean) 得到 Jensen 层。

对 $0<u<\eta$，$s\mapsto[\mathrm{id}_u,s]$ 按式 (5.1) 是 $j(u)$ 到 $j^*(u)$ 的保序映射，且满。事实上若 $[g,t]\in^*j^*(u)$，表
$$
 \{(v,z):v\in{\rm dom}(g),\ z<u,\ g(v)=z\}
$$
在 $L$ 中，$t$ 属于其定义域的像，故目标有 $s<j(u)$ 使 $[g,t]=[\mathrm{id}_u,s]$。序数保序同构只能是恒等，$u=0$ 的结论由空集直接得出。以相同理由，因 $i<\kappa$，$j^*(R)$ 恰为 $R$。故坍塌后 $M^*=J_{a'}[R]$，$j^*$ 在 $\eta$ 下延伸 $j$，并且保持一级选值。

## 6　统一取覆盖

在两种情形中都得到 $M'=J_{a'}[R]$ 及保持第 $n$ 级的 $j^*:M\to M'$，且 $j^*\!\upharpoonright\eta=j\!\upharpoonright\eta$。由式 (2.3) 取 $u,p$，得
$$
 j[\eta]\subseteq j^*[M]\subseteq
 H_n^{M'}\bigl(j[u]\cup\{j(u),R\}\cup j^*[p]\bigr).
 \tag{6.1}
$$
种子只含 $j[u]$ 和**单个端点** $j(u)$。若改成 $j(u)$ 的所有成员，最终的大小估计可能失效。

**形式化中对 §6 的简化。** 每一固定等级的操作图在 $M'$ 上可定义，且每个有序对都是 $M'$ 的元素。由式 (2.1)，[整张图](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestGraphs.lean)属于 $M'^+$。据 [`Dj_core_d.jensen_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreIterates.lean)，$M'^+\in K$。把这张图作为一个元素加入种子，在 $K$ 中对宏后继取普通规范壳，再与 $M'$ 相交。所得小集对本级操作闭合，其逆像包含全部源种子。由生成性得式 (6.1)，应用 [`Dj_hit_d.test_generated_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestRange.lean) 即与 `large` 矛盾。这一步不要求在 $K$ 中重算整个等级递归。

## 7　良基性从何而来

本节落实 §1 的选壳约定。只调用[主文 §4](DJ_COVERING.md)的两条链，不先假定提升良基。需先固定构造顺序，避免把最后的 $M$ 当成初始参数。

### 7.1　每个早期壳的唯一候选

把 $\delta,\tau,N,i,R$ 作为对象列入所有 $Y_\xi$。后四者在 $j_\xi$ 下的唯一原像记为 $\eta_\xi,L_\xi,i_\xi,R_\xi$。所有后续运算在背景中进行。

1. 核对 $L_\xi=J_{\eta_\xi}[R_\xi]$，在**外部的** $\eta_\xi\le a_\xi<\mu$ 中寻找 §1 的 `old` 与 `new` 同时成立的首个后继。这里 $\mu$ 是两条链共同使用的背景正则基数。因 $|B_\xi|<\mu$，有 $\eta_\xi<\mu$。有解时唯一。$R_\xi$ 不必等于 $R$。不能用 $j_\xi^{-1}(\delta)$ 截断搜索，因为 $\delta<\tau$，这个原像严格小于 $\eta_\xi=j_\xi^{-1}(\tau)$。
2. 在 $M_\xi^+$ 中允许**所有**低序数到 $M_\xi^+$ 的层内函数图。边只要求有一张能由 $j_\xi$ 读取、在目标坐标上命中且逐行见证隶属的正表。存在下降链时取一条，将其全部目标坐标加入 $Y_{\xi+1}$。否则跳过。
3. 这个更大的原始关系无须先有等号表或外延商。普通代表的图属于 $M_\xi$，高阶项的[限制图](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestStock.lean)属于 $M_\xi^+$，故同一次预留适用于两者。早期壳不需要计算最小测试等级。

### 7.2　为何第二条链会命中这份候选

反设顶层宏后继上的原始关系不良基。把下降函数图、代表域和低层限制图作为对象加入第二条链的初始参数。再加入 $B,\eta,R,L,a,N$。层值随初等图搬运，第二次坍塌的额外反射表可取空。具体参数见 [`Dj_prepared_d.successor_wf_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateSync.lean)。

按主文式 (2) 取 $\xi,\sigma$。$\sigma$ 把早期四个原像送到顶层相应对象。例如 $j\sigma(L_\xi)=j_\xi(L_\xi)=N=j(L)$，故 $\sigma(L_\xi)=L$。先将早期搜索的上界算清楚。$a\in Z$ 是序数，故
$$
 \bar a=\sigma^{-1}(a)=\operatorname{otp}(Z\cap a),\quad
 |\bar a|\le |Z|<\mu,\quad
 \eta_\xi=\sigma^{-1}(\eta)\le\bar a<\mu .
 \tag{7.1}
$$
最后一个严格不等式使用 $\mu$ 是背景中的初始序数。这里完全无需 $a\in B$，也无需 $\sigma$ 固定 $\mu$ 或 $\delta$。再逐项核对其余对象。

* 在 $\bar Z$ 中，$\bar M,\bar M^+$ 是按 $\bar a,\bar a+1$ 构造的层。层的递归历史有界读回，故在 $V$ 中仍是真实的层。`old` 与 `new` 只量化给定集合的成员，故在外部仍成立。由式 (7.1) 和 §1 的唯一性，$\bar a=a_\xi$，$\bar M=M_\xi$。不需要把 $\bar Z$ 的极小判断直接上推到 $V$。
* 由层值和后继的唯一性，$\bar M^+=M_\xi^+$。代表的函数性、下降链的各行和低表的见证都能在给定集合界内检查。[有界行证书](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateRows.lean)沿 $\sigma$ 回拉后，通过交换图把目标坐标放回早期图使用的坐标。早期搜索必有合法候选。

因此顶层反证压到早期时其**目标坐标保持不变**。早期必已自行选择一个反证。按主文式 (3)把这第二份反证送回 $M$，得到真实的无限隶属下降链，矛盾。至此 §4、§5 所用的良基性均已消去。结合 §6，固定谓词分支结束。

## 8　Lean 中的证明入口

| 数学内容 | 模块与定理 |
|---|---|
| 宏后继和可定义子集 | [`ja_step_def_iff_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateDefinability.lean) |
| 每个内部等级的两张图 | [`ra_grade_exists_l`、`Ra_grade_d.unique_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestHierarchy.lean) |
| 定义和测试互换 | [`Ra_def_subset_d.test_l`、`Ra_test_d.def_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestDefinition.lean) |
| 最小性与生成性 | [`ra_degree_exists_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestMinimum.lean)、[`Ra_degree_d.generated_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestGeneration.lean) |
| 低表 | [`Ra_degree_d.table_l`、`power_l`、`product_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateTestLow.lean) |
| 普通与高阶代表共用的商 | [坐标与函数族](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateSupport.lean)、[高阶矩阵](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestMatrix.lean)、[外延商](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateQuotient.lean) |
| 双链和良基性 | [早期预留](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateReserve.lean)、[连续链](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateChain.lean)、[同步](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateSync.lean) |
| 动态项码与高一级保持 | [`Dj_tracks_d.run_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestExecution.lean)、[`Dj_target_m.preserve_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverTestPreservation.lean) |
| 单份覆盖及另一分支的入口 | [`dj_seed_cover_l`、`Dj_failure_d.stage_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicate.lean) |

Lean 以 $0$ 表示纸面第一级，后续下标数的是额外选值次数。成功返回 $\{x\}$，失败返回 $\varnothing$。程序稍作展开后只用常量、配对、复合、取并与本级操作，实际的 rud 运算和赋值更新都有相应的项。这个记法区分了“成功返回空集”与“没有见证”。
