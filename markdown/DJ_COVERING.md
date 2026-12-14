# K 的覆盖引理：原句、已付义务与共用接口

**当前尚未导出覆盖句。** 本表把“已证充要条件”与“已证条件右端”分开。这里的结构、函数图、递归、内模型、有限性和集合大小均为 YesMetaZFC 原有解释。背景模型不要求外部传递、良基或具有标准自然数。

## 文献与公式

* A. J. Dodd, R. B. Jensen, [The covering lemma for K](https://doi.org/10.1016/0003-4843(82)90013-4), Annals of Mathematical Logic 22 (1982), 1–30, 定理 5.17。假设没有含可测基数的内模型。每个不可数序数集 X 都有一个 Y∈K 满足 X⊆Y 且 X、Y 在背景等势。不是只对特殊高度或正则基数的覆盖。
* [The covering lemma for L[U]](https://doi.org/10.1016/0003-4843(82)90018-3) 的有测度情形及 Prikry 备选不同。参见 Mitchell [The covering lemma](https://people.clas.ufl.edu/wjm/files/covering.pdf) 定理 1.2–1.3。这里没有把“无 0†”换入 K 版本，也没有形式化后一版本。
* 基准 `cce4b9748698ad67a1250d1e823a7f2bcf89574d`，以下数学标识符属于 `YesMetaZFC.SetTheory.InnerModel`。K 取库内 `Dj_core_d`，不引入新类参数。

## 原始命题的无条件归约

1. `CoverMeasurable`：`dj_measurable_iff_l` 在任意 ZF 模型中将 `Im_measurable_d` 化为 **两个集合** κ,F 的见证。向前由内模型测度取像，反向使用 J[F] 上的实际迹构造内模型测度。并未令 F 本身成为 J[F] 的成员，也未假设 K 上的迹可数完备。
2. `CoverStatement`：`dj_minimal_counterexample_l` 从任意违反等势覆盖的序数集选出它的基数 μ、δ=μ⁺ 和 `Dj_failure_d`。固定 μ 后最小化的是支撑序数 τ，得到的 T 只需大小 ≤μ；反向 `Dj_failure_d.not_covers_l` 用 T∪μ 补足大小。由此 `dj_covers_iff_l` 含双向证明。
3. `CoverSentence`：`dj_covering_sentence_l : Sentence` 和 `dj_covering_read_l` 固定上面的原语言读法。`dj_covering_derives_iff_l` 通过原核的可靠性与完备性给出准确的验收目标：
   `Derives ZFC dj_covering_sentence_l`
   当且仅当对每个 `M : Structure.{0}`、`C : M.Models ZFC`、内部 ω、无可测内模型、不可数基数 μ 和 δ=μ⁺，**不存在任何** τ,T 满足 `Dj_failure_d k ω μ τ T`。右端的普遍排除仍待证明。这里只在完备性接口使用宇宙 0。

## 逆向依赖账

| 已有入口（文件） | 实际输入与已得输出 | 不能从中读出的结论 |
|---|---|---|
| `dj_first_failure_l`, `Dj_failure_d.no_short_l`, `.cardinal_l` (Covering) | 给定有界坏例极小化高度；含 T 的 K 集合在 K 内不能单射入 τ 以下，τ 是 K 基数 | 不是对原始任意 X 自动提供反例；该步已由 CoverStatement 补接 |
| `Dj_failure_d.reduce_l` (CoverReduction) | 最小坏例、上列基数参数及无可测内模型，允许同时预留 ≤μ 个参数和任意有限反射表。给同一个取壳图 j，μ<κ<δ，κ 映 δ，H(τ) 原像、秩段 A、派生滤子 U、`Lr_wide_d ω κ`、首缺情形 | H(τ) 的原像不自动等于 H(η)，κ 不自动为背景正则基数 |
| `Dj_lift_d.prior_l`, `.predecessor_l`, `.limit_case_l` (CoverFirstGap) | 区分 v<κ 为 δ 的 K 前驱且遗漏 v 子集，和 δ、κ 为 K 强极限时在 κ 上遗漏或全齐 | κ 上的子集全齐不能代替 κ 和 κ² 的共同要求 |
| `Dj_lift_d.amen_l`, `.early_l` (CoverAmenability, CoverStationary) | 完整低码相合才给 K 小族的迹；后者还需目标幂集编号及其同一 j 上原像 | 非相合壳上无全域迹；不自动给内外可数交 |
| `Dj_normal_d.break_l` (CoverObstruction) | 有正规性、低码相合和 amenability，且无可测内模型时产生首个破裂前驱层和新关系 | 不是每个迭代层都具有这些性质 |
| `Dj_break_d.no_cc_l`, `Dj_normal_d.measurable_l` (CoverExclusion) | 有 K 基数、界、amenability 等实参，破裂层的迹必无可数交；全齐且覆盖全部 K 正集的一个可数完备族则给出有可测内模型 | 仅一段的可数交不能充当后一族 |
| `Dj_iterable_d.cutoff_l` (CoverCutoff), `Dj_cutoff_d.club_measurable_l` (ClubMissing) | 迹逃离所有 K 内小集合才可截出最小极限层；若临界点在背景正则且迹确为 club 迹，则此截断推出可测内模型 | 不得把 K 正则性往外传，也不得跳过逃逸 |
| `Dj_outer_d.stage_l`, `.small_cof_l`, `.universe_l`, `.read_l` (CoverEvery, CoverUniverse) | 带真实 cutoff 的外部分支，对每次真迭代得到目标层、K 的后继与秩读取，低部等于 K | 不是任意 U∉K 就有 cutoff；这些结论本身没有排除反例 |
| `Dj_failure_d.missing_hull_l` (CoverMissingExtension) | 保留参数与反射式，若壳全齐则另取延伸，最后有一张真正遗漏的壳 | 新旧 j 不可互换；没有排除最后一张壳 |

## 剩余两支与协作界面

令 t 是 δ 的 K 内代表。`dj_local_structure_l` 在 K 正则点给出：

* **谓词种子**：某个 i∈δ 和 T 满足 `Dj_local_seed_d k ω i δ T`。精细结构分支负责取 R，在最后一张壳上同时获得 i<κ、R 固定、`Ja_value_d R η L`、`Ja_value_d R τ N`、`Rd_entry_d L N j`，由 v 处的真实遗漏推出 J[R] 的第一个有界新码层。须将普通的 `ja_value_m` 放入反射表，不能沿用 `Relative.ja_value_m` 代替。后续仍要在同一临界点上延伸图或排除该壳。
* **共同层**：某个 Y,V 满足 `Dj_local_stage_d k ω δ Y V`，包括 K 内部的 H(δ) 全域。主线负责先选此层再预留其参数，反拉真实测度迹，比较源层的 δ 次正规迭代与目标层；需要排除首次遗漏或从中恢复反例的 K 小覆盖。不得把源的迭代图等同于取壳 j。两支皆须保留所有额外参数、短码和同一实际见证。

只有两支都排除，才能把上述验收目标右端送回完备性。覆盖数、基数和共尾数保持、K 内 GCH 应用、可数子集覆盖都不列作已完成。

## 共同层的可验证进展

入口 `Dj_failure_d.stage_alternative_l`（`CoverStageAlternative`）从上述最小反例出发，取任意大小不超过 μ 的额外参数集和任意有限反射表，**不再要求调用者提供共同层、迹或其可数完备性**。输出是种子支或下面同一次选择的整套对象。这里 δ 是背景中的 μ⁺。

1. `CoverStageTop` 在 K 内取 δ 上最大的可迭代 club 层 Y 和迹 V。利用 H(δ) 的每个成员本来已在一个共同层中，由 K 内的低部读取与最大性推出它仍在 Y 中。若 K 内直接产生可测内模型，则由可定义内模型的合成，与背景假设矛盾。K 内部可迭代性的双向转移单独证明。
2. `CoverStageClub` 在 δ 背景正则的本次调用中，证明 Y 的层计算和 V 的 club 迹也是背景计算。未声称 Y 在背景仍为最大层。
3. `CoverStagePullback`、`CoverStageReserve` 把 Y 和 V 的真原像 X 和 W 放在最后的遗漏壳上，反射可迭代性。对首个遗漏 K 基数 i 和 d=(i⁺)ᴷ，有 μ≤i≤κ<d≤δ；若 i<κ 则 d=δ。H(i)ᴷ 的对象全部属于 X，但某个属于 K 和 Y 的 i 或 i² 上的码不在 X 也不在 A，若 i<κ 则甚至不在 B。
4. `CoverWideClub` 直接在对象模型证明：当 ω<κ 且 `Lr_wide_d ω κ` 时，κ 上仅含包住 club 的集合的族可数完备。无需假设 κ 在背景是正则基数。`CoverStageTrace` 把 club 见证沿同一 j 送上去，得 W 恰为导出测度 U 在 X 的截迹。本次结论是 **W 及 V** 可数完备，绝不等同于全 U 可数完备。
5. `CoverStageComparison` 将 X 用 W 正规迭代到 δ。若先前遗漏的码进入所得 N，则子集/关系回读把它送回 X，矛盾。因此这个 N 是 Y 的真初段，N∈Y；取壳图却满足 j(X)=Y。不能将两张图直接等同。

还必须处理：种子支的真实延拓，以及共同层支的这个**严格不等式**。例如要调 `no_cc_l` 排除后一支，须给完整 U 而非其在 X 的截迹；若调 `club_measurable_l`，还须给相应的截断及背景正则性。后续目标仍为原闭句，不额外假设其中任何一项。

## 同一壳上的图和迭代同步

`stage_alternative_l` 的共同层支还同时具有以下结论（来自同一张 j，无额外假设）：

1. `CoverStageGraph`：Y 含 A、E；X、W 都在 E，K 中都有向 κ 的单射，且限制图 j↾X、j↾W 都是真正的 K 集合。这里使用 K 内的 club 最大层以及其编号；**没有**把这件事推到 j↾η 或整个 j。抽取壳时同时预留图表，从而取得 X 到 Y 的对象初等性。
2. `CoverStageSynchronize`：先在 K 内构造 Y 的 τ 次迭代载体并预留它。其真原像正是 X 的 η 次迭代载体，后者的临界点不低于 η。由迭代间的低秩读回，δ 次迭代 N 内凡有界于某个 u<η 的集合码或关系码都在 E。这里 E 是目标 F=H(τ)ᴷ 的原像，并不把 E 当作 H(η)ᴷ。
3. `CoverStageFloor`：N=Jₐ[Club(δ)] 的索引满足 δ<a<b，E 的序数高度恰为 η。对定义域是整个 η 的可能压缩图，另行读回并用 K 中目标基数性排除，得 `Dj_no_collapse_d k η N`。
4. 后续消费：若相对于 E 确定首个 η 以下有界码的新层，`floor_small_l`、`floor_cardinal_l` 分别给其前驱内部小传递集的回收及 η 不塌（后者要求 η 已进入前驱）。这两条的首缺口参数目前是显式前提，不是已生成的对象。旁线接口需要 `ra_first_gap_through_l`：在 N 到 Y 的同一个谓词区间上，以外部片段 E 为参照，容许起点 N 的索引 a 大于 η。不能直接套要求谓词有界于 η 的生成定理。

仍未消除：首缺口上 E 的反向包含和延拓，或能跳过它们的完整排除论证；另一支需要旁线的有界谓词层与长扩张。原覆盖闭句仍未推出。

## 在任意相对首缺口上重放

`stage_replay_l` 从原最小反例出发，在选壳前把三项高层参数和固定公式列一并纳入。保留 `stage_alternative_l` 接口。共同层支中：

1. `CoverStagePool` 把**同一壳**里每只短鼠的 η 次迭代和 δ 次迭代同步；相对 E 的任一首缺口前驱 H 都包含这些 δ 次迭代，并且它们不压缩 η。
2. `CoverStageRank`、`CoverStageHigh` 通过秩表反射在 E 上给出秩界 η。在 K 内预取临界点高于 τ 的真鼠，反射它并读回低秩成员。因此 E 中凡 j 像在 K 的内部低部的成员，都属于 H。
3. `CoverStageIdentity` 直接从 H(τ)ᴷ 反射传递包和内部单射，证明 E 每个成员都具有 E 内见证。因而一旦 E⊆H，E 恰是以 H 内见证计算的 H(η)；这里没有假设 H 满足 ZF。
4. `CoverStageEscape`、`CoverStageReplay`：若 E 不包含于 H，得到具体的 x∈E\\H，j(x)∈H(τ)ᴷ 却不在 K 内部低部；同时 K 的 V(τ) 的一张 K 枚举不在背景低部。这与任一所有对角迹均在 K 外的截断不相容。没有从“某一张迹在 K 内”直接断言可测性。

本节的首缺口仍是全称测试。侧线 #9（`6b28807deb604c449fb1e272ceba0e687a287056`）提供的 `ra_first_gap_through_l` 可用于生成对象；本提交不含也不导入该增补。待排除：内部迹逃逸、首缺口或其替代延拓、种子支；本节不证明覆盖闭句。

## 首缺口的临界生成与新旧鼠的分离

本批仍是原分支上的加强，不以任何旁线未合并的模块为编译前提。

1. `CoverBudget` 中的 `dj_least_countable_l`：若覆盖闭句的结论失败，先在背景取最小的预算基数 μ，再取该预算下的最小失败序数 τ。于是 μ 是背景 ω₁，或每个 δ=μ⁺ 中的背景可数子集已有一个 K 包络，其 K 内部的大小严格小于 μ，且属于 H(δ)ᴷ。后一支并不声称有可数的 K 包络。
2. `CoverPoolSeed`、`CoverPoolPart`、`CoverPoolAbsolute`、`CoverPoolRecovery`：原像 E 由传递包及其单射的两份分层构造证书精确判定，证书只用 η 和短鼠段 S。逐个传递到相对构造类，分离后得到 **E 本身**属于 L[S]，从而每只不在 S 中的 η-短鼠均可构造 E。
3. `CoverStageSuccessor`、`CoverStageCritical`：对 δ 和终点之间、相对于 E 的 η-首缺口，其前驱 H 和后继 X 的真实测度截迹都在 K、可迭代且在背景可数完备。每个界 u<η 的新码 x 均离开原秩段 A，且 u 不低于第一遗漏基数。用临界壳的初段定理排除坍塌到真初段，得 X 由 δ 和 x 生成，不必再用 δ+1。H 和 X 均在 K 内注入 δ。
4. `CoverPoolFloor`、`CoverPoolWitness`、`CoverPoolStage`：前驱三元码（δ、H、截迹）可构造 S 和 E。每个新码 x 在某一只由 u+1 和有限参数生成的 η-短鼠中。该鼠不在 S；其 δ 次迭代在同一 club 层序中严格高于 H，仍含 x，且包含 X。这与上一批每只旧鼠的 δ 次迭代至多到 H 形成分离。
5. `Dj_failure_d.stage_object_l` 预留固定公式后，从原始反例和无可测基数内模型假设返回同一个还原壳上的上述共同层证书或小种子支。参数表与用户额外公式没有丢失。首缺口级别仍然是全称测试，不是一个已经并入本 PR 的存在性结论。

边界：可从三元码构造 E 不代表 E 的各元素都在 H。仍需首缺口的存在性提供者（旁线 #9）、对角迹与延拓，以及小种子支的完整排除。旁线长扩张的单种子、整段与投影范围分开核验。本批没有证明原覆盖闭句或其下游推论。

## 在同一次取壳之前选较小载体

这一节的 `B₀` 是 K 内最大 club 层 `Y` 的一个初段（可相等），不是让取壳后随意选择一个方便的像。它和 `Y` 都含 K 的 H(δ)。记 j(X₀)=B₀、j(X)=Y、r₀=j↾X₀。

1. `CoverStagePanel`、`CoverStageSheet`：在实际可迭代层内，任意小于临界点的行高上的矩阵，其全部列型在某一有界段已经出现。先迭代，将观察到的列拉回；再反射存在统一上界。于是，若一列正测试都在同一张层内可编号的表中，该列有共同命中点。此项不假定第一遗漏点本身宽，也不假设每一列都在这样的表中。
2. `CoverStageRelay`、`CoverStageOrbit`：对每个编号初段覆盖它的一张迭代历史，可把相关的有限反射式放入原表。κ 的背景不可数共尾数先界住内部 ω 列的原像编号；反射使其每个像都从 κ 以前读出，再用迭代图的合成律统一到一张 κ→δ 的实际过渡箭头。κ 站的测度由尾段律和 κ 的共尾性质证明可数完备。结论是这张过渡箭头的**值域**包含全部测试像，不是整张箭头等于 r₀。
3. `CoverStageLowRelay`、`CoverStageLowObject`、`CoverStagePick`：若 δ 是 K 中的后继基数，在 K 中选入首个容纳相应低部幂集的层。对每个编号初段，用小层界和康托定理找其外的一份低部子集；携带此子集的鼠作实际迭代后覆盖指定初段。将整条见证送入背景，无需背景中任一点的可数覆盖。δ 没有 K 无限前驱基数时可用最大层本身。
4. `CoverStageFrame`、`CoverStageInner`、`CoverStageSelection`：`Dj_failure_d.stage_selected_l` 对 `pick_l` 的输出同时预留 B₀、截迹及其编号。原壳限制图 r₀ 属于 K，保留临界点以下的固定性与层内的有界公式，满足 `Dj_frame_d`。若 δ 不是 K 的后继，同一次壳的第一遗漏基数等于 κ，故有 `Dj_prior_d k ω κ A`；否则给出上一项每一内部表的实际过渡箭头。完整保留对最大层 Y 和较小层 B₀ 的两份原像，而非更换 j。
5. `CoverStageRelations`、`CoverStageLift`、`CoverStageGate`：X₀ 的规范 δ 迭代 N₀ 是 B₀ 的真初段。不仅 κ 子集，κ² 上关系也与 X₀ 双向一致：向前方向在目标层用实际过渡像与原 κ² 相交。同一遗漏码在 B₀ 而不在 N₀。给定一份从 N₀ 以上开始的首个新 κ 码，前驱 H 在 K 中，容纳 κ，其 κ 和 κ² 码恰是 X₀ 的。这是可供代表函数使用的载体，而非假设 X₀ 含有 K 中的全部 κ 子集；后一断言已被上述遗漏码排除。

严格分界：本批在 #8 内独立编译。真正产生两份首缺口须用 #9 的 `ra_first_gap_through_l`，而 r₀ 对整段 δ 的长良基性在两支分别使用二号的 `dj_internal_stage_l` 和 `Dj_frame_d.history_tests_wf_l`。这些前置变更未并入本分支。尚需从 H 的真实代表层继续提升和比较、排除剩余的测度迹和小种子支。本批不证明覆盖闭句。

## 第七批：代表层上的测度搬运与三层比较

1. `CoverStageMoveTrace`、`CoverStageMoveLevel`：只从传递集合间的有界公式映射 m:H→T 及下面的值域条件出发。用分离定义 V 为各 m(D) 的并（D∈H，D⊆W），证明每个 m(B∩W)=m(B)∩V，并从有限参数的共同传递界及生成池得到 T 是真实的有谓词 Jensen 层。没有假设 W∈H。
2. `CoverStageMoveUltra`、`CoverStageMoveNormal`、`CoverStageMoveBase`、`CoverStageMoveIterable`：`Dj_bounded_map_d.move_iterable_l` 取 κ∈δ、m(δ)=d、H 上的 δ 测度 W⊆H 及其可数完备性。所需值域条件为：每个 t∈T 落在某个 m(S)，其中 S∈H 且 H 内有 κ 到 S 的满射。逐项验证目标层上所有相关集合和函数的超滤、尾段及正规性。对 t∈V，将旧的正集表 S∩W 在 H 内用 κ 枚举，由旧测度完备性得 B∈W 且 m(B)⊆t。于是对任意内部 ω 列可在背景模型内选择这些 B，并把原共同点送至目标。故 d 上的 V 可数完备，T 连同 V 可迭代。
3. `CoverStageMoveCopy`、`CoverStageMoveBound`、`CoverStageMoveChain`：给定 m 在 κ 以下逐点固定且 m(κ)=δ，另有 δ 上可迭代层 J 和 κ 或 κ² 有界的新码 x∈J 而 x∉T。`Dj_shift_d.move_chain_l` 在同一正则 θ>d 比较三条迭代，得到 H*≤T*<J*（第二处为 T*∈J*）及与两条迭代图交换的共尾提升映射；在 δ 及 δ² 有界码上有 H 到 T 再到 J 的逐项包含。第一处未断言严格，也不将 H* 等同于 J 的迭代图作用于 H 的值。

接口和剩余：二号叉库 #8 的 `Dj_frame_d.reservoir_l`、#9 的 `reservoir_range_l`、`reservoir_frame_l`、`reservoir_agree_l` 正供给本批的值域和原像参数；#10 的 `boundary_bounded_l` 用于后继基数支排除 x∈T。这里只提交独立主线证明，不将这些前置 PR 编入本分支。尚需排除比较余支、小种子及对角测度迹分支。原覆盖闭句未证。

## 第八批：同一逆坍塌的逐点短编号和共尾数

1. `CoverStageScaleReserve`：`dj_stage_scale_reserve_l` 在选壳前只再加入一个预留点，且只在 δ 是 K 中某个无限基数 v 的后继时需要它。命中该点后，`Dj_hull_map_d.scale_numbers_l` 从 δ 层含有 Hδ 的条件及 K 中逐点选择的 ξ→v 单射，沿原 j 拉回每个 ξ<κ 的编号，得 v<κ 和编号逐个在 X 中。此处没有引入 κ 是 K 基数的条件。
2. `CoverStageUnbounded`：若移位 m:H→T 在 v 处固定并送 κ 到 δ，H 有相应逐点编号，T 的 κ 和 κ² 码都回到 X，则 `Dj_bounded_map_d.scale_cut_l` 证明每个 D∈H 中这些编号的定义域长度严格有界于 κ。若某 D 对共尾多个 ξ 含有编号，可把有界断言送到 m(D)，在 T 中限制到 κ 而得 κ→v 单射，回到 X 即矛盾。
3. `CoverStageScaleLimit`、`CoverStageScaleHeight`、`CoverStageScaleStage`：从上述无界性，先排除 H 的相对 Jensen 后继高度（内部 ω 个微步），再按层号和首次编号位置双向转移无界函数。`Dj_hull_map_d.scale_stage_l` 将两处计算合并，证明 H 的高度 a 为极限，并对每个背景内部指标集 α 证明 `Lr_wide_d α a ↔ Lr_wide_d α κ`。不假设背景的传递性或 ω 标准性。

依赖账：目标层 κ² 码回到 X 的实际入口是二号叉库 #10 的 `boundary_bounded_l`；#12 的 `numbering_level_eq_l` 和 `no_interval_l` 用于下一步确定原迭代层和共同末站。本批不依赖这些尚未合入的模块，只列实际接口。等号本身并不构成矛盾，极限基数、种子与对角测度迹的其余义务仍在，原覆盖闭句未证。

## 第九批：真实迭代的上界及两处首偏离的区分

1. `CoverStageMoveLevel` 中的值域与层级搬运拆出只用锚点、相对层的版本。`move_host_level_l` 允许没有测度字段的宿主，旧入口保持原签名。
2. `CoverStageScaleIteration`、`CoverStageScaleTop`：比较同一可迭代层和它自身，对实际迭代直接应用短单射界。若 δ 是 K 中某个无限基数的后继，且 δ 上可迭代层 Y 包含 H(δ)ᴷ，则不存在仍以 δ 为测度点、同时把 Y 当作子集和元素的可迭代延长层（谓词须为内迹）。两层同用一个相对 Jensen 谓词并有顺序时，`level_eq_l` 给出层号和层本身均相等。
3. `CoverStageDiagonal`：若 j(X)=Y，Y 在 K 里可注入 δ，K 的 Cantor 定理给 δ 的一枚 K 子集不在 Y 中。沿同一次 j 对 F=H(τ)ᴷ 的有界公式反射，得到 E 中一枚 κ 子集，既不在 X 中，也不在 X 的任何真实迭代中。
4. `CoverStageSeparation`：同一相对层次上分别取相对 X 的 κ+1 首偏离前驱 N 和相对 E 的 η 首偏离前驱 H。若无 K 内部的 δ 子集逃离低部，则 N 的后继已整个落在 H 中。否则给出具体逃逸项及高枚举逃逸。`dj_subset_escape_seed_l` 在后一情形把 K 内 δ 后继处的局部结构化为由 K 大小 **至多 δ** 的传递参数生成；并未把等号换为严格小于。

接口与剩余：两份实际首偏离的前置调用仍需二号上游 #9；有界码同像及边界回读见叉库 #9、#10。此处只编入独立证明。相邻层上大小恰为 δ 的种子未必在临界点以下固定；已同二号区分移动谓词与固定谓词。严格分层本身尚不排除反例；小种子、极限基数及对角测度迹各支仍待闭合，原覆盖闭句未证。

## 第十批：排除首偏离后继上的有界延拓

1. `CoverStagePartFrame`、`CoverStageNoTrace`：在同一次还原中，若 E 在首偏离前驱 H 内为子集，则 j 对 E 的限制给实际有向指标架。若 τ 是 δ 的 K 后继，j 在 η 的每一真初段上的限制都在 K，但在整个 η、整个 E 上的限制均不在 K。没有把小初段的结论对大并取极限。
2. `CoverStagePartCode`、`CoverStagePartEscape`、`CoverPartHit`、`CoverPartAgreement`：从传递容器的内部编号取 κ 及 κ² 上的两项码，并在 E 中构造真实逆图。若 τ 是 δ 的 K 后继，任何在 K 内可注入 δ 的给定表都漏掉 E 内某个低码的 j 像（用原反例的值域覆盖）。此时另一张有界图只要定义域包含 E、且低码同像，就在 E 上逐点同像。另有 `part_hit_l` 直接给任意 s∈E 的小覆盖。
3. `CoverSkolemBound`、`CoverSkolemImage`：证明相对层及 Σ₁ Skolem 壳的 K 侧存在性、大小、转移。若由 s∈η 和单个参数生成相对层，且同一张 Σ₁ 图在 s 上取 j 值、值域收回全部 j″η，就与原还原的大小差矛盾；不要求整张图在 K 中。
4. `CoverCofinalTarget`、`CoverSkolemGap`：将任意传递余域限制到所有取值的并，证明它是共尾的相对 Jensen 层，目标谓词由原谓词的像确定。`no_successor_trace_l` 排除首偏离后继层上送谓词到 K、并在 η 上与 j 同像的任意有界图。`no_successor_low_l` 在 τ 为 K 后继、R∈E、E 包含于该后继时，只需两类低码同像，无需另给余域的层级、共尾性或可迭代性。

接口与剩余：二号叉库 #15 的 `double_reservoir_l` 在指定种子及宽度条件下给出的是**前驱**上的图。对该图，`no_generated_bound_l` 可排除由低参数生成；二号 `CoverSigmaFloor` 可接 Σ₁ 截面回收。这不等于已有后继图，也不等于高复杂度的定义截面已回收。真实前驱到首偏离的论证、非宽情形、低部及对角测度迹尚待进一步处理；本批无未合并的侧线导入，原覆盖闭句仍未证。

## 第十一批：从同一首缺口抽出一张不能回收的合成矩阵

1. `CoverOperationTable`、`CoverOperationImage`：以 K 内任意实际函数表替代固定 Skolem 结构，从模型自己的有限序列逐项转移。只要用这张表、一个参数和已覆盖的小初段就能逐步收回 j″η，便与原壳的大像条件矛盾；不要求解释关系本身在 K。
2. `CoverFirstWindow`、`CoverTraceRank`、`CoverTraceLocal`、`CoverTraceExternal`、`CoverTraceObstruction`：E⊆H 时，前驱 H 内所有集合在任一 D∈E 上的交都在 E。若原谓词也有此性质，以模型的 ω 在实际宏后继序列中取首个失败步。它严格晚于第一步，且只有并集、值域、纤维族或外部索引的单纤维仍可能导致失败；没有从外部假设微步数为标准数。
3. `CoverPatchAlgebra`、`CoverPatchRecovery`：使用 Jensen 关系代数的内部编码归纳。若宏后继 Y 的两张局部可读表的合成总在各测试域内可读，则传递容器的成员图和旧点对应图可以恢复每个遗漏的旧域子集。
4. `CoverPatchWindow`、`CoverPatchMatrix`、`CoverPatchGap`、`CoverPatchIndex`、`CoverPatchCritical`：不设临界点为背景正则。若 R∈H，E⊆H，`first_matrix_l` 给同一对 P,Q∈Y；对任一 D∈E、W∈H 及 f∈H 且 f:D↠W，它们沿 f 的两张矩阵都在 E。然而至少有一张这样的 f 使合成 ∃z∈H (P(f(i),z)∧Q(z,f(j))) 的实际矩阵在 Y 而不在 H。若 τ 是 δ 在 K 中的后继，`critical_matrix_l` 将该见证压到 κ²，前两张表则对每个 H 内 κ→H 的代表逐表留在 E。这里的中间量 z 遍历 H，不能只在 W 中搜索。

接口与剩余：侧线 `CoverSigmaFloor`、`CoverSigmaMatrix` 和 `CoverSigmaExtender` 分别处理第一投影界、内部 Σ₁ 测试和相应代表库。**不能**单由 P,Q 在 H 内每张表可读就把它们当成该 Σ₁ 谓词，或把前驱图当成后继图。仍需将高复杂度测试接到同一壳的实图、排除余下宽度与低部等分支。此次不导入未合并的侧线模块，原覆盖定理未闭合。
