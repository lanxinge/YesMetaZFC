# 全平稳塔与下方可数塔的实际构造

全塔沿[外层塔的构造](../../../markdown/PMAX_OUTER_TOWER.md)展开，点域为地模型内完整的 `P(X)`。
[可数塔](../../../markdown/PMAX_STATIONARY_TOWER.md) 将点限制为内部至多可数的集合，
与全塔共享交迹运算和闭包检验，分别证明条件载体的性质与泛型性。

## 全塔与原始地面函数商

| 模块 | 实际数学内容 |
| --- | --- |
| [FullSyntax](FullSyntax.lean)、[FullNormal](FullNormal.lean)、[FullFine](FullFine.lean)、[FullPartition](FullPartition.lean) | 全平稳性、唯一并支撑、回归平稳纤维、单点细锥、实际二分正性 |
| [ScalarClosure](ScalarClosure.lean) | 内部全部有限规则码；将实际可数有限元规则图压成单一标量闭包函数 |
| [FullProjection](FullProjection.lean) | 任意支撑包含下的全平稳上投影；有限生成壳可数仅用于规则枚举，最终点不限大小 |
| [SupportProjection](SupportProjection.lean) | 地面交迹投影、精确复合和实际拉回集合 |
| [FullTower](FullTower.lean)、[FullTowerRank](FullTowerRank.lean) | 从指定秩层分离实际条件集合、构造加强关系、证明偏序及极限秩层中的非空性 |
| [FullSupportDense](FullSupportDense.lean) | 实际构造支撑包含任意给定低秩集合的加强，证明秩界及泛型命中的稠密性 |
| [FullGenericFine](FullGenericFine.lean)、[FullGenericNormal](FullGenericNormal.lean) | 从实际稠密集与既有泛型性证明细性及回归常值加强 |
| [FullTowerQuotient](FullTowerQuotient.lean) | 所有地面函数图的原始商；等价与成员相容；关系式常值像 `Ft_image_d` |
| [FullTowerTruth](FullTowerTruth.lean)、[FullTowerForcing](FullTowerForcing.lean)、[FullTowerLos](FullTowerLos.lean) | 实际公式二择稠密集与地面见证函数；完整 Łoś、常值初等性及原始 N 的 ZFC 模型性 |
| [FullTowerValue](FullTowerValue.lean)、[FullTowerSetlike](FullTowerSetlike.lean) | 实际求值图；每个商元素的全部前驱由一个实际地面函数图集合覆盖 |
| [FullTowerSeed](FullTowerSeed.lean) | 对每个低秩集合 X 实际构造 z↦z∩X 的种子，证明其成员恰为 $J[X]$ |
| [FullSeedCollapse](FullSeedCollapse.lean) | 在已证明满足 ZFC 的原始 N 内执行真实 Mostowski 坍塌；低秩传递地面集合的副本、精确全部前驱及逐点外部可达性传输 |

## 从固定点到扩张内的传递模型

| 模块 | 实际数学内容 |
| --- | --- |
| [FullFixedDense](FullFixedDense.lean)、[FullOrdinalSeed](FullOrdinalSeed.lean)、[FullHeight](FullHeight.lean) | 原可测性给固定点稠密；J(m) 全部前驱恰为 β<m 的规范序数副本 |
| [FullHeightBound](FullHeightBound.lean)、[FullRankModel](FullRankModel.lean)、[FullGroundCover](FullGroundCover.lean) | J(V_m) 内元素都有图属于地面 V_m 的代表；实际秩模型满足 ZFC；在此模型内坍塌地面种子 |
| [FullExtensionRank](FullExtensionRank.lean)、[FullRankTable](FullRankTable.lean) | 实际地面序数表、逐值秩表及其真实塔取值 |
| [FullExtensionData](FullExtensionData.lean)、[FullExtensionQuotient](FullExtensionQuotient.lean) | 真实泛型扩张内的有界代表集合、等价类商与成员关系 |
| [FullExtensionRank](FullExtensionRank.lean)、[FullRankCollapse](FullRankCollapse.lean) | 实际商上的严格下降秩函数；扩张内部良基性及实际传递坍塌 |
| [FullExtensionCorrespondence](FullExtensionCorrespondence.lean)、[FullPModel](FullPModel.lean)、[FullPCorrespondence](FullPCorrespondence.lean) | 商与 J(V_m) 的满同构；实际 P 的 ZFC 模型性及背景 Δ₀ 对应 |
| [FullExtensionRecursion](FullExtensionRecursion.lean)、[FullPHeight](FullPHeight.lean) | 扩张内部成员递归唯一性；序数坍塌逐点恒等；Ord∩P=check(m) |
| [FullGroundTable](FullGroundTable.lean)、[FullP](FullP.lean) | 地面常值表与种子坍塌图的实际复合；check(V_m)⊆P；完整构造入口 `fe_extension_p_l` |
| [FullSeedGeneric](FullSeedGeneric.lean)、[FullGenericSeparation](FullGenericSeparation.lean) | 种子判据 J``⋃a∈J(a)↔a∈G；原始塔内部以种子坍塌图实际分离泛型迹 |
| [FullBoundedGeneric](FullBoundedGeneric.lean) | 任意地面 D∈V_m 的实际 G∩D 属于 P；特别得到所有 G∩Vθ |
| [FullNamePool](FullNamePool.lean)、[FullPNames](FullPNames.lean) | P 内的实际名字池统一求值图；与扩张名字值精确比较；全部低秩名字值属于 P；统一入口 `fe_extension_bounded_l` |

## 下方可数塔与定向极限

| 模块 | 实际数学内容 |
| --- | --- |
| [CountableMeet](CountableMeet.lean)、[CountableSyntax](CountableSyntax.lean)、[CountableProjection](CountableProjection.lean) | 实际平稳下投影；全部内部可数子集族；保持可数性的精确交迹上投影，包含空支撑 |
| [CountableTower](CountableTower.lean)、[CountableMeet](CountableMeet.lean) | 实际低可数塔载体与加强序；全塔共同加强回收成低塔内可数共同加强 |
| [CountableRestriction](CountableRestriction.lean)、[CountableGeneric](CountableGeneric.lean)、[CountableExtension](CountableExtension.lean) | 实际限制集合与低塔共同加强；SH14 种子回收；完整相对泛型性；同一个 P 中全部地面 Gset 证书 |
| [CountableTowerFactor](CountableTowerFactor.lean)、[CountableTransition](CountableTransition.lean) | 保持原条件、支撑和函数图的可计算初等因子；等式与成员反射；恒等、复合和上方交换律 |
| [CountableRawLimit](CountableRawLimit.lean) | 未截断的原始直极限；每组有限参数的共同真实阶段；余锥唯一性；初等嵌入上商及 ZFC 模型性 |
| [CountableCarrierFamily](CountableCarrierFamily.lean)、[CountableStageImage](CountableStageImage.lean)、[CountableSystem](CountableSystem.lean) | 实际载体图及 E 内精确阶段像；低塔有界商的真实投影和成员关系，逐项等于同一上商的限制 |
| [CountableStageLimit](CountableStageLimit.lean)、[CountableSystem](CountableSystem.lean) | E 内真实标号系统、过渡图、关系及极限商；内部良基性与上商关系嵌入；阶段非空及同一 P 中的实际低泛型实例 |
| [CountableRankCollapse](CountableRankCollapse.lean) | 保留来源低塔条件的有界代表；整个原始 `V_{j∞(m)}` 与关系极限满对应；E 内传递坍塌、ZFC 模型性及全部有界公式对应 |
| [CountableRankHeight](CountableRankHeight.lean)、[CountableRankTrace](CountableRankTrace.lean)、[CountableLimitRelative](CountableLimitRelative.lean) | 序数高度恰为 `check(m)`；原始常值像的实际集合迹；逐条对应的 `check(m)` 长递增双射 |
| [CountableLimitSeed](CountableLimitSeed.lean)、[CountableLimitGround](CountableLimitGround.lean) | 低塔实际种子进入原始极限；在目标秩段内取得传递地面副本和指定地面条件集上的泛型迹 |
| [CountableLimitReals](CountableLimitReals.lean)、[CountableLimitRealBase](CountableLimitRealBase.lean)、[CountableLimitRelative](CountableLimitRelative.lean)、[CountableLimitBlueprint](CountableLimitBlueprint.lean) | 坍塌内全部实数、精确 `check(ω)`、实数基的传递闭包与相对 Jensen 顶层；同一不可分辨枚举的完整源蓝图 `B_N` |
| [CountableRankOmega](CountableRankOmega.lean)、[CountableRealNames](CountableRealNames.lean) | 逐点固定内部自然数；坐标由来源低塔的实际条件逐点决定；构造同一函数图在来源强迫中的真实名字 |
| [CountableRealUnion](CountableRealUnion.lean) | 低塔种子窗在坍塌中逐点成为检查像；实际泛型迹与有界名字接受表给各低塔扩张的实数全覆盖；得到 SH15 的实数并等式 |
| [CountableLimitEM](CountableLimitEM.lean) | 以实际 `B_N` 定义的外部标准项商在相对构造层中唯一取值，保持并反射成员和等号；该实际评价层满足 ZF，并在内部由同一基集相对构造 |

## 捕获、反射与小力迫吸收

| 模块 | 实际数学内容 |
| --- | --- |
| [WoodinClosedStrength](../LargeCardinal/Cardinals/WoodinClosedStrength.lean) | 原 Woodin 谓词强性在同一个实际传递目标上同时给出秩覆盖、谓词一致与背景内部 ω 序列闭性 |
| [CountableCaptureHull](CountableCaptureHull.lean)、[CountableCompatibleInitial](CountableCompatibleInitial.lean) | 可数 Skolem 壳实际留在原大壳内；相容条件的共同加强给同时捕获两条件的真实初始壳 |
| [WoodinCountableRecovery](../LargeCardinal/Cardinals/WoodinCountableRecovery.lean)、[WoodinLowImage](../LargeCardinal/Cardinals/WoodinLowImage.lean) | 同一目标内回收可数集合和计数图；j(Z)=j″Z；低秩固定及精确像迹；由同一临界点测度给实际保护秩界 |
| [CountableCaptureHull](CountableCaptureHull.lean)、[CountableTargetEnd](CountableTargetEnd.lean) | ST8：实际目标壳、全部内部公式的初等性、捕获迹、旧低秩保护层；初等性、捕获与端延伸等式在同一目标内成立 |
| [CountableEndExtensionOps](CountableEndExtensionOps.lean)、[EndExtension](EndExtension.lean) | 实际坐标图与复合使评价壳族定向。其并保持共同无限基数界与完整初等性，精确满足 X′∩Vκ=W∩Vκ，并保留捕获交迹 |
| [CountableWindow](CountableWindow.lean)、[BadShell](BadShell.lean)、[BadShellAbsolute](BadShellAbsolute.lean) | 真实坏壳集合及秩界；完整 club 检验、计数图、保护层和“不存在捕获端延伸”的双向绝对性 |
| [CountableCompatibility](CountableCompatibility.lean)、[BadShellWindow](BadShellWindow.lean) | 原低塔预稠密判据及实际实例；共同加强的绝对性；同一强目标内字面相同的坏壳集合和平稳检验 |
| [WoodinBudget](../LargeCardinal/Cardinals/WoodinBudget.lean)、[BadShellCommonBudget](BadShellCommonBudget.lean)、[BadShellBudgetTransfer](BadShellBudgetTransfer.lean) | 从单个真实预稠密族实际选择 f；双标签谓词及 f″κ⊆κ；同一强目标读回 f(κ)、相容条件 b∈D∩i(E) 和共同加强 |
| [WoodinImageCover](../LargeCardinal/Cardinals/WoodinImageCover.lean)、[BadShellContradiction](BadShellContradiction.lean)、[BadShellReflection](BadShellReflection.lean) | 窗口包含于 i(Vκ)；内部构造全部初始参数及壳并完成反证；生产真实 club 图与任意单任务的可数初等捕获端延伸 |
| [FullAntichains](FullAntichains.lean)、[FullPredense](FullPredense.lean)、[FullOmegaFine](FullOmegaFine.lean)、[FullCapture](FullCapture.lean)、[FullCompatibility](FullCompatibility.lean) | 全塔反链与预稠密判定、ω-细性与可数闭无界表、全塔条件相容性回收 |
| [FullSemiProperReflection](FullSemiProperReflection.lean)、[FullCountableCondition](FullCountableCondition.lean) | Woodin 基数下的全塔半适当反射与可数条件压缩构造 |
| [FullSemiProperReflection](FullSemiProperReflection.lean)、[FullCaptureChain](FullCaptureChain.lean)、[FullCapture](FullCapture.lean)、[FullSmallForcing](FullSmallForcing.lean) | 全平稳塔吸收任意低秩集合偏序泛型（`ft_absorb_l`）并分解为原偏序泛型加商泛型的两步扩张 |
| [FullDecisions](FullDecisions.lean)、[FullInaccessibleCut](FullInaccessibleCut.lean)、[FullWoodin](FullWoodin.lean) | Woodin 高度全塔传递坍塌 `fe_woodin_p_l`（高度 `check(δ)`，含全部低序数的扩张子集与低秩泛型迹）及不可达初段在坍塌下的保持 `fe_inaccessible_cut_l`（支撑 Ω 逻辑集合力迫不变性） |

`Ft_rep_m` 的函数图和值都来自地模型。没有用所有宿主截面代替地面函数，
也没有假设地模型内部存在一个集合容纳整个宇宙的函数族。
商的成员关系在共同泛型加强上按交迹求值；所有商构造均不预设整体良基。
常值像以唯一关系给出，不新增不可计算的代表选择函数。
Łoś 对原语言全部有限参数公式证明，ZFC 模型性逐句运输；没有把它作为商的字段。

集合性使用的实际界是 `P((⋃P) × ⋃ran(f))`：这里只限制固定元素前驱的代表，
没有把整个原始超幂换成一个有界超幂。

`FullP.fe_extension_p_l` 从原始可测性与真实全塔泛型直接产生扩张对象 P，
同时输出传递性、原生诱导结构的 ZFC 模型性、精确序数高度和地面 V_m 覆盖。
内部商使用地面 V_m 中的代表图作实际集合界。其良基性由扩张内部的真实
下降秩函数证明；序数与地面集合的识别用内部递归唯一性，不对地模型作外部良基归纳。
对于任意抽象地模型，传递性与高度均相对于真实扩张的成员关系陈述。

`FullPNames.fe_extension_bounded_l` 在同一个 P 上同时交付 O10、O11 和名字求值。
泛型迹先在原始塔内分离，秩界从地面集合的副本继承，再由实际坍塌送入 P。
名字求值只使用对应条件集上的真实泛型迹；在 P 内对接受的名字条目作统一递归，
并在扩张内部用递归唯一性与实际 `Qval_d` 比较。求值核心仅需 P 的 ZF 模型性，
不另要求该有界初段在 P 内具有完整泛型性。

## 单 Woodin 塔的接口

同一座可数塔的商良基性、坍塌、实数和高度分别见 [`ct_quotient_wf_l`](SingleTowerWellFounded.lean)、[`ct_collapse_l`](SingleTowerConstants.lean)、[`ct_reals_l`](SingleTowerReals.lean) 和 [`ct_height_l`](SingleTowerHeight.lean)。商良基性在实际扩张内部读取。

## AD⁺ 证明中的单塔比较

[带谓词的决定性证明](../LargeCardinal/Determinacy/README.md) 还需要将半尺度的比较关系编码成可逐坐标检验的实数集。这里沿用可数塔的泛型嵌入和商坍缩。

1. [`ct_measure_trace_l`](SingleTowerMeasure.lean) 利用测度的完备度高于塔高，识别像超滤在地面集合上的迹。
2. [`ct_match_label_l`](SingleTowerQuotient.lean) 在共同不可达序型上比较商标签。[`ct_label_step_l`](SingleTowerProjection.lean) 保持相邻层之间的投影条件。[`ct_scale_fixed_l`](SingleTowerWords.lean) 因此识别整棵 Martin–Solovay 树。
3. [`mq_good_club_l`](ComparisonClub.lean) 和 [`mq_signed_l`](ComparisonBranches.lean) 把最小分支的比较表示成正负查询树。[`Tc_low_d.coded_scales_l`](../LargeCardinal/Determinacy/StableComparisons.lean) 用这些树编码反例和补集的两张比较表。

## 上方塔、下方塔比较与实数 Sharp 构造结论

[`cr_sharp_finish_l`](CountableSharpFinish.lean) 使用 `Acc M.mem W`。应用到[实数 sharp 测度树](CountableSharpMeasuredTrees.lean)和[相对 HC 模板](CountableSharpTemplateTrees.lean)时，两个入口都显式要求 `Acc M.mem m`，其中 $m$ 是 Woodin 序列上方的可测基数。这些外部可达性条件各自属于具体的比较或表示步骤。

这里的原始全塔商对应 OUT 的 `N`。SH 中由下方可数塔构成的原始定向极限
是另一个对象，必须经实际因子映射与它比较。

- 测度共同大集、实际评价壳及低片段保持已见 `Cardinals/MeasureHullRank`。
  完整内部初等性、增长后继、κ 长连续链及测度一完全 Jónsson 反射已接到
  [Cardinals/FullyJonsson](../LargeCardinal/Cardinals/FullyJonsson.lean)。
- 固定点稠密、整个 `J(m)` 前驱段及目标 `P` 的 O10 四项性质已完成。
- O11 的全部有界泛型初段、低秩名字池的内部统一求值及单个低秩名字的值覆盖已完成。
- 下方可数塔的实际条件、投影与相容性回收已完成；`fe_countable_trace_l`
  在同一个 P 内给出真实限制迹及其滤子运算。任意限制迹未必非空或泛型。
- ST8 的目标内见证与 ST9 的实际端延伸已构造。ST9 对 κ 只要求极限序数；
  ST8 的保护秩界使用同一临界点的实际测度，不另加正则性前提。
- `bh_woodin_reflect_l` 已完成任意单个预稠密任务的坏壳反证；指定 a∈Vδ 时，
  反射点满足 a∈Vκ，并实际给出避免 club 和每个合格闭壳的捕获端延伸。
- `bh_common_budget_l`、`bh_woodin_common_reflect_l` 已为内部可数任务构造共同预算
  与同一个可测反射点；`bh_woodin_club_table_l` 给出实际 ω 索引避免 club 表。
- `CaptureCondition.sh14_condition_l` 已构造双层内部公平调度及同一个实际平稳捕获条件，
  对第一低塔的每个条件均给出实际共同加强。内层处理全部新增任务，外层冻结整个
  P(Vηᵢ) 迹；上方 m 在这一步只需为高于 ρ 的极限序数。
- 种子判据已回收真实低塔泛型成员，相对稠密集补全后得到完整 `Generic_d`。
  `fe_countable_generic_l` 对 O11 的同一个 H∈P 给出全部地面泛型证书。
- 原始低塔间的完整纯／项目公式初等因子及未截断原始直极限已构造；原始极限满足 ZFC。
  两层极限在整个 `V_{j∞(m)}` 上已有满对应，得到真实传递 ZFC 秩段，序数高度恰为 `check(m)`。
- `cr_rank_blueprint_l` 同时输出真实秩段的全部实数、相对 Jensen 顶层、长不可分辨枚举和实际 `B_N`，
  逐项读取全部内部公式及有限实参数的源蓝图真值。
- `cr_rank_real_union_l` 证明 SH15。反向在下一座低塔回收当前塔的实际泛型迹及有界名字接受表；逐步增长就是 SH14 调度使用的原条件。
- 给定真实 ω 副本的外部可达性，`cr_limit_em_image_l` 给出全内部项值的标准代表、实际商的传递坍塌及全长相对层满像。
  `cr_limit_em_sh31_layer_l` 给出短层的外层满像，并逐点识别原 club 枚举的坍塌值。
- `ct_old_ordinal_count_l` 给出 ST18 的可数性方向。`cc_union_generic_l` 证明实际并 H 对原全乘积泛型，
  且每个有限长度都有一个已接受的前缀。`cc_capture_generic_l` 用较高低塔内的实际商吸收和有界接受表完成 SH17 的实数捕获。
  `cr_common_real_union_l` 在同一个 H 上解释原实数并名字，并以同一组地面自然数检查坐标给出 SH18 的 `A_N = A_H`。
- `cr_sharp_left_model_l` 把原低塔短层证书的 club 和枚举经实际秩坍塌送入同一 `T`，
  并在 `T` 内用这两个值重建原 `B_N` 的证书。`cr_symmetric_sharp_l` 使用原 `V[H]` 的提升测度构造右侧证书。
- `cr_sharp_finish_l` 在 `T` 内选择满足两侧预算的共同正则高度，证明 SH32 的实际集合等式。
  `cr_rank_ground_trace_l` 逐点固定地面全部任务码。`cr_rank_sharp_l` 从原低塔输出 SH32、
  SH33 的四段成员关系及原全乘积顶条件分离出的地面集合，证明该集合等于地面 sharp 蓝图。
- `cr_long_outer_l` 把同一个 SH32 蓝图接到任意实际外部序数长度上的原 EM 商及良基性。
  只使用地面序数的外部可达性，外强迫的完整序数检查坐标由无新序数定理提供。
- `cr_small_common_l` 构造同一首块图下的全扩张同构，并逐名前缀识别两个实数并。
  `cr_small_decision_l` 给出 SH10–SH11 的精确旧任务域限制，并逐一比较包括无效码在内的全部旧码。
- `ck_bound_small_l` 保持规范实数名字的遗传小性。`cr_initial_tree_core_l` 构造指定小偏序的实际名字树，
  在该偏序的扩张中覆盖所有实数。`Nr_link_d.hereditary_cover_l` 同时保留分支坍塌中的被接受条件和精确求值。
  `cr_shell_sharp_l` 在实际小扩张和塔扩张分别构造完整 sharp。两侧交付实际对称实数名，
  对每个码证明 sharp 成员关系与顶条件接受等价，由顶条件接受推出任务资格。
  SH11 逐码给出任务资格和实际短层公式的真值等价，以及小扩张决定集的像等于塔侧决定集与旧任务域像的交。
  `cr_shell_sharp_l` 利用 Q∈V_χ⊆X 收回地面稠密集，直接从塔扩张中的滤子对象取得小偏序的地面泛型，
  再由第一枚 Woodin 的秩段界住原小偏序和原塔偏序。坏壳反证使用这个入口构造的同一小泛型。
  `cr_small_shell_read_l` 对原塌缩壳的任意名字比较同一小滤子下的实际值，任一侧有任务资格便可选取共用的低秩代表。
  `cr_good_club_exists_l` 由坏壳反证构造地面好壳俱乐部，并给出俱乐部、闭包函数及完整决定集的单塔秩界。
  `cr_collapse_trees_l` 交付同一个俱乐部及决定集、地面的正负投影和指定坍缩中的互补性。

同一个可测源蓝图经低塔常值嵌入和实际秩坍塌成为这里的 `B_N`。

```mermaid
flowchart TD
  S[全平稳性与实际可数规则编码] --> L[全上投影与支撑稠密性]
  S --> R[回归正规性与细锥]
  S --> D[实际二分与公式二择]
  O[实际条件与加强序] --> N[全部地面函数图的原始商]
  D --> T[完整 Łoś 与 N⊨ZFC]
  N --> T
  R --> G[泛型细性与正规性]
  L --> E[每个低秩 X 的种子等于 J″X]
  G --> E
  N --> B[实际有界前驱代表集]
  E --> C[低秩传递集合的内部坍塌副本]
  T --> C
  C --> F["已证：密集固定点与 J(m) 前驱段识别"]
  M[已证：完整内部评价壳初等性及 fully Jónsson 长链与反射] --> F
  F --> P[已构造：扩张内传递 ZFC 模型 P，高度 m，覆盖地面 Vm]
  P --> H[已构造：P 内的全部低秩泛型迹]
  H --> V[已构造：低秩名字池统一求值图及实际值覆盖]
  V --> Q[已构造：低可数塔与 P 内限制迹，向上封闭及有向性]
  W[已证：同一 Woodin 强目标的秩覆盖、谓词一致与可数闭性] --> W0[已构造：ST8 目标内端延伸及捕获见证]
  W0 --> C0[已证：共同预算、坏壳反证及同一 κ 的 club 表]
  E0[已构造：ST9 实际评价端延伸与捕获转移] --> S0[已证：SH14 双层公平调度与实际平稳条件]
  C0 --> S0
  Q --> G0[已证：同一个 P 中的真实低塔泛型]
  S0 --> G0
  G0 --> K0[已证：原代表初等因子与交换律]
  K0 --> N0[已构造：原始直极限及 ZFC 模型性]
  K0 --> I0[已构造：内部有界关系极限及良基性]
  P --> I0
  N0 --> B0[已证：全秩对应及精确高度]
  I0 --> B0
  B0 --> B1[已构造：坍塌实数、相对 J 层及实际 B_N]
  B1 --> B2[已证：真实低塔强迫扩张的实数并]
  B1 --> B3[已构造：实际 B_N 的外部 EM 取值像]
  B3 --> B4[已证：项像凝聚与共同塌缩中的 sharp 识别]
  B2 --> B4
```

## 捕获、可数塔与 sharp 的分步构造

### 捕获任务和公平调度

| 模块 | 数学内容 |
| --- | --- |
| [BadShellClubTable](BadShellClubTable.lean) | 同一秩窗中的可数避免函数表 |
| [CaptureClosure](CaptureClosure.lean) | 捕获状态的内部依赖选择序列 |
| [CaptureCompatibility](CaptureCompatibility.lean) | 捕获条件的平稳常值纤维 |
| [CaptureCondition](CaptureCondition.lean) | SH14 的实际有界塔条件 |
| [CaptureFairness](CaptureFairness.lean) | 实际内部运行中的公平性和保护 |
| [CaptureOuterLimit](CaptureOuterLimit.lean) | SH14 外层的内部 ω 序列 |
| [CaptureOuterStep](CaptureOuterStep.lean) | 外层低塔序列的实际反射资料表 |
| [CaptureQueue](CaptureQueue.lean) | 捕获调度的实际祖先任务表 |
| [CaptureState](CaptureState.lean) | SH14 内层调度的真实状态与后继 |
| [CaptureStationary](CaptureStationary.lean) | SH14 的真实双层公平捕获 |
| [CaptureStep](CaptureStep.lean) | 捕获后继的实际可数参数包 |
| [CaptureUnion](CaptureUnion.lean) | 实际可数初等链的并 |

### 单 Woodin 可数塔

| 模块 | 数学内容 |
| --- | --- |
| [SingleTowerCandidates](SingleTowerCandidates.lean) | 塔像中的自然数、实数前缀和候选编号 |
| [SingleTowerCapture](SingleTowerCapture.lean) | 单一 Woodin 塔的同时有界捕获 |
| [SingleTowerChecks](SingleTowerChecks.lean) | 有限节点中全部商标签检验的双向绝对性 |
| [SingleTowerCoherence](SingleTowerCoherence.lean) | 单 Woodin 塔的完整秩片段及其实际传递坍塌 |
| [SingleTowerComparison](SingleTowerComparison.lean) | 低塔的代表匹配保持序数商的严格次序 |
| [SingleTowerFixed](SingleTowerFixed.lean) | 可数平稳塔固定其上方的不可达基数 |
| [SingleTowerNames](SingleTowerNames.lean) | 实际捕获选择图与逐坐标常值加强 |
| [SingleTowerOrdinals](SingleTowerOrdinals.lean) | 单塔的传递像含有原扩张中的全部序数 |
| [SingleTowerRepresentatives](SingleTowerRepresentatives.lean) | 由地面序数函数回到塔商中的函数 |
| [SingleTowerSchedule](SingleTowerSchedule.lean) | 同一秩界上的实际可数捕获链 |
| [SingleTowerSeedCollapse](SingleTowerSeedCollapse.lean) | R1a 所需的地面壳在整体坍塌中逐点取回检查值 |
| [SingleTowerSharp](SingleTowerSharp.lean) | 好壳反证中短层 sharp 的初等运输 |
| [SingleTowerTrace](SingleTowerTrace.lean) | 塔商的常值表与高完备测度下的地面代表 |

### 比较与共用扩张

| 模块 | 数学内容 |
| --- | --- |
| [ComparisonEvaluation](ComparisonEvaluation.lean) | 从实际壳内见证读回背景的比较真值 |
| [ComparisonLift](ComparisonLift.lean) | 由原壳向较高秩层提升逐位见证 |
| [ComparisonSeed](ComparisonSeed.lean) | 低塔种子排除坏比较壳 |
| [ComparisonSource](ComparisonSource.lean) | 比较查询使用的传递壳和反坍塌图 |
| [ComparisonWitness](ComparisonWitness.lean) | 比较查询的带符号名字见证 |
| [CountableBoundedCollapse](CountableBoundedCollapse.lean) | 有界低塔商的坍塌固定原秩坍塌值 |
| [CountableBoundedQuotient](CountableBoundedQuotient.lean) | 同一 P 中重建低塔的有界代表商 |
| [CountableCollapseAbsorption](CountableCollapseAbsorption.lean) | 将真实低塔扩张吸收到原前缀之上的坍缩 |
| [CountableCommonCollapse](CountableCommonCollapse.lean) | 共同塌缩的实际有限前缀条件与加强关系 |
| [CountableCommonGeneric](CountableCommonGeneric.lean) | 共同偏序的有限延长与原全乘积稠密性 |
| [CountableCommonReals](CountableCommonReals.lean) | 有限前缀实数沿实际低塔滤子副本解释 |
| [CountableOldOrdinals](CountableOldOrdinals.lean) | 可数塔坍缩其下的旧序数 |

### 实数 sharp 的好壳与比较

| 模块 | 数学内容 |
| --- | --- |
| [CountableSharpBadShell](CountableSharpBadShell.lean) | R1a 的原小滤子坏壳见证 |
| [CountableSharpBoundedPullback](CountableSharpBoundedPullback.lean) | 相对可构造实数集的地面拉回树在小强迫后仍互补 |
| [CountableSharpCommon](CountableSharpCommon.lean) | 共同泛型在原传递模型上的实际扩张 |
| [CountableSharpCompare](CountableSharpCompare.lean) | SH12 在实际小扩张中的秩、基数及名字预算 |
| [CountableSharpGenericHull](CountableSharpGenericHull.lean) | 每个正条件的覆盖公式及其传递源检验 |
| [CountableSharpGoodClub](CountableSharpGoodClub.lean) | R1a 的地面有限元好壳函数 |
| [CountableSharpGoodClubInstance](CountableSharpGoodClubInstance.lean) | 从原有 Woodin 与可测预算选定好壳实例 |
| [CountableSharpGoodClubPoints](CountableSharpGoodClubPoints.lean) | 好壳俱乐部从可数反例背景反射到原地面 |
| [CountableSharpGoodClubWire](CountableSharpGoodClubWire.lean) | 初始 sharp 树的实际实数查询 |
| [CountableSharpHeight](CountableSharpHeight.lean) | 共同模型的短正则高度向两份实际模型反射 |
| [CountableSharpPullback](CountableSharpPullback.lean) | 任意相对可构造实数集的同池正负树 |
| [CountableSharpSH12](CountableSharpSH12.lean) | 从上方塔和共同坍缩构造原地面 SH12 |
| [CountableSharpShellContradiction](CountableSharpShellContradiction.lean) | 原小滤子与原塔滤子的完整实数 sharp 比较 |
| [CountableSharpShellQuotient](CountableSharpShellQuotient.lean) | 好壳反例中实际小泛型的中间商 |
| [CountableSharpShellRead](CountableSharpShellRead.lean) | 完整实数 sharp 在实际秩层上的逐码读取 |
| [CountableSharpTower](CountableSharpTower.lean) | 低塔短层蓝图进入实际外层坍塌 |
| [CountableSharpWoodin](CountableSharpWoodin.lean) | 实际小泛型扩张保持 Woodin 高度 |

### 实数 sharp 的名字、表示树和力迫

| 模块 | 数学内容 |
| --- | --- |
| [CountableSharp](CountableSharp.lean) | 共同相对层上的 sharp 读取与地面分离名字 |
| [CountableSharpAbsoluteness](CountableSharpAbsoluteness.lean) | SH11 读取实际商的稠密度，而非整个商的基数 |
| [CountableSharpAbsorption](CountableSharpAbsorption.lean) | 从原吸收枝读取同一对互补树的实际投影 |
| [CountableSharpComplement](CountableSharpComplement.lean) | 实数 sharp 的原测度表示及其地面序数互补树 |
| [CountableSharpForce](CountableSharpForce.lean) | 消去比较用全乘积泛型的存在前提 |
| [CountableSharpGround](CountableSharpGround.lean) | 原全乘积的实际地面真值与 SH33 |
| [CountableSharpInitialTrees](CountableSharpInitialTrees.lean) | 每条带符号分支的同一好壳及地面投影 |
| [CountableSharpMeasured](CountableSharpMeasured.lean) | 对称实数并的测度源与实际短层 sharp |
| [CountableSharpNamePool](CountableSharpNamePool.lean) | sharp 全任务的实际低秩名称池 |
| [CountableSharpPredicate](CountableSharpPredicate.lean) | 扩张谓词的地面编码与同一临界点 |
| [CountableSharpPrefix](CountableSharpPrefix.lean) | 各实际有限前缀的共同扩张给出对称实数合并等式 |
| [CountableSharpShortSyntax](CountableSharpShortSyntax.lean) | 短层 sharp 证书的统一原公式 |
| [CountableSharpSmall](CountableSharpSmall.lean) | 对称实数并与原乘积顶条件的共同扩张比较 |
| [CountableSharpTargetPredicate](CountableSharpTargetPredicate.lean) | 同一实际小泛型下强目标的秩与谓词 |
| [CountableSharpTreeCover](CountableSharpTreeCover.lean) | 初始树的小传递源覆盖扩张中的全部实数名 |
| [CountableSharpTreeCoverageSyntax](CountableSharpTreeCoverageSyntax.lean) | 截面秩把实际小扩张中的投影覆盖收回地面 |
| [CountableSharpTreeDisjoint](CountableSharpTreeDisjoint.lean) | 同步乘积树的地面秩与投影的持久不交 |
| [CountableSharpTreeRank](CountableSharpTreeRank.lean) | 互补覆盖沿同一泛型限制进入传递源 |
| [CountableSharpTreeRoot](CountableSharpTreeRoot.lean) | 初始树根在同一好壳泛型中判定实际实码 |
| [CountableSharpValue](CountableSharpValue.lean) | 同一个实际泛型在任意满成员背景中的规范名字取值 |

### 行表、种子和秩码

| 模块 | 数学内容 |
| --- | --- |
| [CountableRankConstants](CountableRankConstants.lean) | 地面常值像在低塔坍塌中的实际图 |
| [CountableRankTaskCodes](CountableRankTaskCodes.lean) | 地面完整任务码在低塔坍塌中逐点固定 |
| [CountableRealCapture](CountableRealCapture.lean) | 实际低塔实数的前缀捕获 |
| [CountableStageCollapse](CountableStageCollapse.lean) | 在较高实际低塔中命中较低扩张的全部稠密集 |
| [CountableStagePool](CountableStagePool.lean) | 上方扩张中的低塔子集统一值域 |
| [CountableStageSubsets](CountableStageSubsets.lean) | 低塔扩张中旧集合的新子集 |
| [CountableTowerSeed](CountableTowerSeed.lean) | 独立可数塔的支撑、像种子与传递副本 |
| [FullOrdinalSeedSyntax](FullOrdinalSeedSyntax.lean) | 序数交迹的实际序型 |
| [FullPowerGeneric](FullPowerGeneric.lean) | 完整幂集条件必属原全塔泛型 |
| [QueryShell](QueryShell.lean) | 由任意带符号根的投影分支解出同一个可数壳 |
| [TraceEnumeration](TraceEnumeration.lean) | 有限生成壳的实际迹枚举 |
