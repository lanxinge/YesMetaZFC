# 全平稳塔与下方可数塔的实际构造

全塔模块沿 `markdown/PMAX_OUTER_TOWER.md` 实现，点域为地模型内完整 `P(X)`。
`Countable*` 模块另行限制每个点内部至多可数，沿 `PMAX_STATIONARY_TOWER.md`
构造下方塔。两者共享交迹运算与闭包检验，但条件载体和泛型性分别证明。

| 模块 | 实际数学内容 |
| --- | --- |
| `FullSyntax`、`FullNormal`、`FullFine`、`FullPartition` | 全平稳性、唯一并支撑、回归平稳纤维、单点细锥、实际二分正性 |
| `ScalarCoding`、`ScalarClosure` | 内部全部有限规则码；将实际可数有限元规则图压成单一标量闭包函数 |
| `FullProjection` | 任意支撑包含下的全平稳上投影；有限生成壳可数仅用于规则枚举，最终点不限大小 |
| `SupportProjection` | 地面交迹投影、精确复合和实际拉回集合 |
| `FullTower`、`FullTowerRank` | 从指定秩层分离实际条件集合、构造加强关系、证明偏序及极限秩层中的非空性 |
| `FullSupportDense` | 实际构造支撑包含任意给定低秩集合的加强，证明秩界及泛型命中的稠密性 |
| `FullGenericFine`、`FullGenericNormal` | 从实际稠密集与既有泛型性证明细性及回归常值加强 |
| `FullTowerQuotient` | 所有地面函数图的原始商；等价与成员相容；关系式常值像 `Ft_image_d` |
| `FullTowerTruth`、`FullTowerFormula`、`FullTowerForcing`、`FullTowerLos` | 实际公式二择稠密集与地面见证函数；完整 Łoś、常值初等性及原始 N 的 ZFC 模型性 |
| `FullTowerValue`、`FullTowerSetlike` | 实际求值图；每个商元素的全部前驱由一个实际地面函数图集合覆盖 |
| `FullTowerSeed` | 对每个低秩集合 X 实际构造 z↦z∩X 的种子，证明其成员恰为 $J[X]$ |
| `FullSeedCollapse` | 在已证明满足 ZFC 的原始 N 内执行真实 Mostowski 坍塌；低秩传递地面集合的副本、精确全部前驱及逐点外部可达性传输 |
| `FullFixedDense`、`FullOrdinalSeed`、`FullOrdinalFixed`、`FullHeight` | 原可测性给固定点稠密；J(m) 全部前驱恰为 β<m 的规范序数副本 |
| `FullHeightBound`、`FullRankModel`、`FullGroundCover` | J(V_m) 内元素都有图属于地面 V_m 的代表；实际秩模型满足 ZFC；在此模型内坍塌地面种子 |
| `FullOrdinalTable`、`FullOrdinalCanonical`、`FullRankTable`、`FullRankTableHeight` | 实际地面序数表、逐值秩表及其真实塔取值 |
| `FullExtensionSyntax`、`FullExtensionData`、`FullExtensionQuotient` | 真实泛型扩张内的有界代表集合、等价类商与成员关系 |
| `FullExtensionRank`、`FullRankCollapse` | 实际商上的严格下降秩函数；扩张内部良基性及实际传递坍塌 |
| `FullExtensionCorrespondence`、`FullPModel`、`FullPCorrespondence` | 商与 J(V_m) 的满同构；实际 P 的 ZFC 模型性及背景 Δ₀ 对应 |
| `FullExtensionRecursion`、`FullExtensionOrdinal`、`FullPHeight` | 扩张内部成员递归唯一性；序数坍塌逐点恒等；Ord∩P=check(m) |
| `FullGroundTable`、`FullExtensionGround`、`FullP` | 地面常值表与种子坍塌图的实际复合；check(V_m)⊆P；完整构造入口 `fe_extension_p_l` |
| `FullSeedGeneric`、`FullGenericSeparation` | 种子判据 J``⋃a∈J(a)↔a∈G；原始塔内部以种子坍塌图实际分离泛型迹 |
| `FullBoundedGeneric` | 任意地面 D∈V_m 的实际 G∩D 属于 P；特别得到所有 G∩Vθ |
| `FullNamePool`、`FullPNames` | P 内的实际名字池统一求值图；与扩张名字值精确比较；全部低秩名字值属于 P；统一入口 `fe_extension_bounded_l` |
| `FullTrace`、`CountableSyntax`、`CountableProjection` | 实际平稳下投影；全部内部可数子集族；保持可数性的精确交迹上投影，包含空支撑 |
| `CountableTower`、`CountableMeet` | 实际低可数塔载体与加强序；全塔共同加强回收成低塔内可数共同加强 |
| `CountableRestriction`、`CaptureSeed`、`CountableGeneric`、`CountableExtension` | 实际限制集合与低塔共同加强；SH14 种子回收；完整相对泛型性；同一个 P 中全部地面 Gset 证书 |
| `CountableTowerFactor`、`CountableTransition` | 保持原条件、支撑和函数图的可计算初等因子；等式与成员反射；恒等、复合和上方交换律 |
| `CountableRawLimit` | 未截断的原始直极限；每组有限参数的共同真实阶段；余锥唯一性；初等嵌入上商及 ZFC 模型性 |
| `CountableCarrierFamily`、`CountableStageImage`、`CountableStageQuotient` | 实际载体图及 E 内精确阶段像；低塔有界商的真实投影和成员关系，逐项等于同一上商的限制 |
| `CountableStageLimit`、`CountableSystem` | E 内真实标号系统、过渡图、关系及极限商；内部良基性与上商关系嵌入；阶段非空及同一 P 中的实际低泛型实例 |
| `CountableRankRepresentative`、`CountableRankCorrespondence`、`CountableRankCollapse` | 保留来源低塔条件的有界代表；整个原始 `V_{j∞(m)}` 与关系极限满对应；E 内传递坍塌、ZFC 模型性及全部有界公式对应 |
| `CountableRankHeight`、`CountableRankTrace`、`CountableLimitIndiscernibles` | 序数高度恰为 `check(m)`；原始常值像的实际集合迹；逐条对应的 `check(m)` 长递增双射 |
| `CountableLimitSeed`、`CountableLimitGround` | 低塔实际种子进入原始极限；在目标秩段内取得传递地面副本和指定地面条件集上的泛型迹 |
| `CountableLimitReals`、`CountableLimitRealBase`、`CountableLimitRelative`、`CountableLimitBlueprint` | 坍塌内全部实数、精确 `check(ω)`、实数基的传递闭包与相对 Jensen 顶层；同一不可分辨枚举的完整源蓝图 `B_N` |
| `CountableRankOmega`、`CountableRealDecisions`、`CountableRealNames` | 逐点固定内部自然数；坐标由来源低塔的实际条件逐点决定；构造同一函数图在来源强迫中的真实名字 |
| `CountableGroundIdentity`、`CountableRealUnion` | 低塔种子窗在坍塌中逐点成为检查像；实际泛型迹与有界名字接受表给各低塔扩张的实数全覆盖；得到 SH15 的实数并等式 |
| `CountableLimitEM` | 以实际 `B_N` 定义的外部标准项商在相对构造层中唯一取值，保持并反射成员和等号；该实际评价层满足 ZF，并在内部由同一基集相对构造 |
| `Cardinals/WoodinClosedStrength` | 原 Woodin 谓词强性在同一个实际传递目标上同时给出秩覆盖、谓词一致与背景内部 ω 序列闭性 |
| `CountableHullSandwich`、`CountableCompatibleInitial` | 可数 Skolem 壳实际留在原大壳内；相容条件的共同加强给同时捕获两条件的真实初始壳 |
| `Cardinals/WoodinCountableRecovery`、`Cardinals/WoodinLowImage` | 同一目标内回收可数集合和计数图；j(Z)=j″Z；低秩固定及精确像迹；由同一临界点测度给实际保护秩界 |
| `CountableTargetHull`、`CountableCaptureHull`、`CountableTargetEnd` | ST8：实际目标壳、全部内部公式的初等性、捕获迹、旧低秩保护层；初等性、捕获与端延伸等式在同一目标内成立 |
| `CountableEndExtensionOps`、`EndExtension` | 实际坐标图与复合使评价壳族定向。其并保持共同无限基数界与完整初等性，精确满足 X′∩Vκ=W∩Vκ，并保留捕获交迹 |
| `CountableWindow`、`BadShell`、`BadShellAbsolute` | 真实坏壳集合及秩界；完整 club 检验、计数图、保护层和“不存在捕获端延伸”的双向绝对性 |
| `CountableCompatibility`、`CountableCompatibilityAbsolute`、`BadShellWindow` | 原低塔预稠密判据及实际实例；共同加强的绝对性；同一强目标内字面相同的坏壳集合和平稳检验 |
| `Cardinals/WoodinBudget`、`BadShellBudget`、`BadShellBudgetTransfer` | 从单个真实预稠密族实际选择 f；双标签谓词及 f″κ⊆κ；同一强目标读回 f(κ)、相容条件 b∈D∩i(E) 和共同加强 |
| `Cardinals/WoodinImageCover`、`BadShellContradiction`、`BadShellReflection` | 窗口包含于 i(Vκ)；内部构造全部初始参数及壳并完成反证；生产真实 club 图与任意单任务的可数初等捕获端延伸 |
| `FullAntichains`、`FullPredense`、`FullOmegaFine`、`FullClubTable`、`FullCompatibility` | 全塔反链与预稠密判定、ω-细性与可数闭无界表、全塔条件相容性回收 |
| `FullSemiProper`、`FullSemiProperReflection`、`FullCountableCondition` | Woodin 基数下的全塔半适当反射与可数条件压缩构造 |
| `FullCaptureTarget`、`FullCaptureStep`、`FullCaptureChain`、`FullCapture`、`FullSmallForcing` | 全平稳塔吸收任意低秩集合偏序泛型（`ft_absorb_l`）并分解为原偏序泛型加商泛型的两步扩张 |
| `FullDecisions`、`FullInaccessibleCut`、`FullWoodin` | Woodin 高度全塔传递坍塌 `fe_woodin_p_l`（高度 `check(δ)`，含全部低序数的扩张子集与低秩泛型迹）及不可达初段在坍塌下的保持 `fe_inaccessible_cut_l`（支撑 Ω 逻辑集合力迫不变性） |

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

## AD⁺ 证明中的单塔比较

[带谓词的决定性证明](../LargeCardinal/Determinacy/README.md) 还需要将半尺度的比较关系编码成可逐坐标检验的实数集。这里沿用可数塔的泛型嵌入和商坍缩。

1. [`ct_measure_trace_l`](SingleTowerMeasure.lean) 利用测度的完备度高于塔高，识别像超滤在地面集合上的迹。
2. [`ct_match_label_l`](SingleTowerQuotient.lean) 在共同不可达序型上比较商标签。[`ct_label_step_l`](SingleTowerProjection.lean) 保持相邻层之间的投影条件。[`ct_scale_fixed_l`](SingleTowerWords.lean) 因此识别整棵 Martin–Solovay 树。
3. [`mq_good_club_l`](ComparisonClub.lean) 和 [`mq_signed_l`](ComparisonBranches.lean) 把最小分支的比较表示成正负查询树。[`Tc_low_d.coded_scales_l`](../LargeCardinal/Determinacy/StableComparisons.lean) 用这些树编码反例和补集的两张比较表。

## 上方塔、下方塔比较与实数 Sharp 构造结论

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
