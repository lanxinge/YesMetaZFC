import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.SetTheory.InnerModel.Computation.Readback
import YesMetaZFC.SetTheory.InnerModel.Computation.Library
import YesMetaZFC.SetTheory.InnerModel.ProofCode
import YesMetaZFC.SetTheory.InnerModel.Order.Statement
import YesMetaZFC.SetTheory.InnerModel.Condensation
import YesMetaZFC.SetTheory.InnerModel.GCH
import YesMetaZFC.SetTheory.InnerModel.Jensen.Definable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWeakPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLink
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinitePreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemClosure
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessChain
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRowApproximation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryInterpretation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAppendReading
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQuotientSubsets
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorTest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenableImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLayerReading
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePrefixType
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptableProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreSoundness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameRecovery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportUniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.FirstParameter
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerCode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterableCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSeedChoice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftBasis
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringSuccessor
import YesMetaZFC.SetTheory.InnerModel.OD
import YesMetaZFC.SetTheory.InnerModel.HOD
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound
import YesMetaZFC.SetTheory.InnerModel.Relative.BasisQuery
import YesMetaZFC.SetTheory.InnerModel.Relative.LarDCExact
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAgreementPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockDegreeLifting
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChangeTheory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutDegree
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteLetters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteRecord
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFunctionValues
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedRigidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageNumbering
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCountable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCover
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimitModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLowValues
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterLeast
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReflectMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSingularLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStationaryHulls
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTopCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessReflection

/-! # 内模型技术的共同基础

提供 KP 的 rudimentary 有限基、KPi 的内部 Σ₁ 成员递归、最小闭包及 J 层级。
J 自身满足 KPi，内部层级与背景层级一致，并满足原演绎核的 KP + V=L。
在 ZF 背景中，同一 J 结构满足 ZF + V=L；全分离、全收集和内部幂集均已验证。
独立集合程序具有 KP 总性、Δ₁ 图、Δ₀ 判定与 Σ₁ 见证验证编译，并提供 C 风格前端。
J 搜索在 KPi + V=L 中实现互补 Σ₁ 正规形与总布尔计算的双向等价。
J 构造推导码具有内部语法检查、Σ₁ 求值及覆盖性；精确码初段和唯一最小代表
产生 L 上无参数 Σ₁ 全局良序及初段函数。良序在 L 上为 Δ₁，与 J 内部解释绝对。
Jensen 逐层良序由同一无参数 Σ₁ 公式在每个非空 J 层内定义；各层均为其初段。
完整递归历史的局部存在性已证明，不要求单层满足 KP 或可容许性。
比较在每层内具有统一 Δ₁ 定义；完整初段属于该层，其函数图也统一局部 Σ₁。
微层状态、比较及初段在 J 内外一致；每个非空 J 层满足同一原语言全局良序句子。
内部 Σ₁ 初等子结构的实际坍塌是唯一 J 层，并有凝聚高度界和传递参数子集固定。
任意无限基数的小壳和 J 层基数界已实现；外部仅需 ZF，同一 L 模型满足 ZFC+GCH。
内部 OD 通过 V 层满足关系定义，允许非标准公式及有限参数列，等价于原公式的序数
参数唯一可定义性。单序数解码单值且覆盖 OD，公开谓词支持分离与内部传递结构相对化。
OD 与 HOD 均具有实际 Σ₂ 证书；OD 的唯一最小序数代表导出全局良序和集合初段。
背景仅需 ZF，实际 HOD 隶属结构满足原选择集公理，选择集自身属于 HOD。
两种集合参数版本已给出原公式陈述：HOD[A] 为实际 ZFC 模型，HOD(A) 为实际 ZF 模型；
全收集使用秩切片作内部见证池，允许非标准有限参数列且不使用背景选择公理。
HOD[A] 的有界序数关系呈现与总坍塌已构造。弱齐性力迫的 HOD/HOD[A] 比较
另由 Model.Forcing.Internal.Homogeneous.HOD 导出；具体边界和待建内容见 InnerModel/README.md。
相对 Jensen 层级在 KPi 上构造；任意传递基集的并类在 ZF 上满足原 ZF。
在 ZF 中，非空旧层可在宏后继内单射到自己的序数高度，进而对任意谓词得到层大小的基数界。
纯 Jensen 层的逐步可接受性、内部后继基数层的 ZFC⁻ 及其遗传大小刻画均在原模型中证明。
相干的共尾有界嵌入保持极限层的可接受性，并把层内基数送到目标的层内基数。
额外的可截取谓词有唯一的可截取像，原图对扩张语言仍为 Σ₁ 初等。
极限层中所有集合的像之并恰是以层号像的上确界为指标的目标层。
首次新增序数子集以前的层具有低子集一致性。可顺从见证给出的共尾部分图可逐段读回，
在旧高度上得到每个真初段都在旧层中的短闭无界集。
集合谓词的 J[A] 层在 KPi 上有实际 Σ₁ 定义；ZF 中任意可定义类谓词的对应层级
由内部超限历史给出，各层可用该层上的谓词截断重建，层并包含全部序数并保存谓词迹。
宏后继是内部有限微后继的并，微后继沿带谓词初等图保持。任意基数界内的种子
都有实际的带谓词初等壳，传递坍塌保持谓词迹、rudimentary 闭性和内部初等性。
保留非空成员和生成证书的相对闭集也满足弱凝聚。层内的无限序数编号界在基本运算扩张下保持。
当谓词是原层的任意子集时，ja_step_def_iff_l 由内部名字消去刻画宏后继新增的可定义子集。
Ra_append_d.def_iff_l 还处理接在载体高度处的整条新行。
ja_first_test_l 在实际宏后继中取首次检出缺失截面的测试图。
纯理论另按完整低阶理论和 Σ₁ 矩阵递推。Ra_def_subset_d.project_l 从载体外的
可定义子集找到首个理论缺失级。Rth_table_d.recoded_l 逐槽翻译全部输入，
Rth_drop_d.previous_l 由旧层的序数编号推出所有较低级投射均不低于旧高度。
当一个可接受极限层以前的宏后继含有载体和解释谓词时，`Rth_drop_d.acceptable_l`
由切点的基数性确定首个低投射及其后所有投射。解释谓词可以不可截取。
有可截取解释谓词时，`Rth_first_d.obstruction_l` 把短 club 的缺失归结为
直接前行的输入命名失败，或本行的单值序数输出有界。`Rth_first_d.reach_l`
只要求共尾多次成功实际用到的见证有名字。
`Rth_drop_d.club_or_cut_l` 从高度处的缺失表得到短 club 或第零级的一份缺失谓词迹。
`Rth_level_d.closed_master_l` 构造带高参数主码的旧层，并在无此 club 时证明其内部分离。
若第零级的 κ 理论完整，`Rnm_diagram_d.subset_l` 可沿单值名字解释搬运整个内部定义。
`Ra_power_cut_d.sigma_l` 给出任意固定旧参数域上的单值 Σ₁ 定义的共同界或短 club。
`Ra_pr1_d.pure_l` 证明第一投射严格高于 ω 时与首行纯投射相等。
在有界关系谓词下，`Ra_first_power_d.reduct_l` 从标准参数构造真实的第一归约。
若尚无短 club，则同一个缺失集合的定义可以搬到带原子图的投射层。
`Ra_power_cut_d.witness_hull_l` 在任一可截取扩张上产生低序数有界的见证壳或短 club。
`Rth_positive_d.recover_l` 提升该壳并反射整张第二行理论。
`Rwc_model_d.reduce_l` 在全部内部有限次数上归纳，将可定义的缺失子集化为一次严格的第一投射。
`Ra_first_power_d.club_l` 对支撑在旧序数上的关系谓词证明首个新子集给出短 club。
`ja_relation_approach_l` 在正则顶层中统一选出闭点，能被 κ 编号的闭点均可逼近。
`ja_relation_number_l` 允许相应的满射来自整个 J[A] 中任意一层。
无带可测基数的真类内模型时，`dj_cover_l` 给出任意不可数基数大小的 Dodd–Jensen 单份覆盖。
`Dj_core_d.cover_l` 允许输入为任一 K 集合的外部子集，大小界在背景宇宙中计算。
正则情形从同一最小反例出发。固定谓词提升排除小底集，普通短鼠的同长复制给出商的良基性。
活动分支在首次出现壳外低表的后继选取最小检测等级。全长壳与可数壳在有限位置的坍塌
临界点一致，第二次反射读回整列，给出 `Dj_mouse_hull_d.generated_l` 的单参数生成性。
目标的可迭代宏后继保存这一级的运算，由 `Dj_regular_lift_d.cover_l` 取得 K 中的小覆盖。
奇异大小用共尾多个正则界分块，再覆盖所选小集族。
`dj_core_singular_l` 和 `dj_singular_successor_l` 进一步证明 K 识别背景奇异基数并正确计算其后继。
宏层的有界历史在包含该层的传递 rudimentary 闭包内构造。有限生成的见证可统一
界在同一个微层，逐元素的 Σ₁ 查询由此把坍塌识别为拉回谓词的 Jensen 层。
`Relative.lar_model_l` 以 TC({A, ℝ}) 为种子构造规范 L(A, ℝ)，
`lar_model_zf_l` 证明其满足 ZF。空谓词由 `lar_model_empty_eq_l` 还原到 L(ℝ)。
`lar_ad_sat_l` 将带参数的 AD 公式解释为该模型满足内部 AD。
`lar_counterexample_data_l` 从 AD 的否定提取固定实数参数、最小坏收益和有界证书。
`PayoffQuerySound` 借助传递见证识别同一谓词、同一参数下的正负成员查询。
`lar_assert_sat_l` 对任意闭句给出带参数的相对化，`lr_assert_sat_l` 给出无参形式。
`lar_dc_internal_d` 在 ZF 中证明，对于任意实数集 A，L(A, ℝ) 内的实数依赖选择
等价于完整 DC。`dcr_iff_lar_dc_d` 则将背景的实数依赖选择刻画为对所有 A 都有
L(A, ℝ) 满足完整 DC。`lar_dc_d` 给出 ZFC 中的直接推论。
大基数层的 `LargeCardinal.wd_ub_lar_ad_plus_dc_d` 由 ZFC、ω 个 Woodin 和上方一个
可测基数推导所有泛 Baire 谓词的 L(A, ℝ) 满足 AD⁺ + DC。
-/
