import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Union
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CertifiedAppend
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Pullback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Local
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutSigma
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.LargestCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CommonGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PassiveHull
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CoherentRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShortIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RestrictedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedReflection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.OneSmall
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableLookup
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableInternalComposition
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Truncation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Product
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyApplication
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RelativeRankSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyBounded
import YesMetaZFC.SetTheory.LargeCardinal.Extender.EmbeddingCountable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SkolemStep
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Branch
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LocalRead
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompatibleCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SourceSuccessors
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCopy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankLift
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFirstCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFullDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedActiveDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedHereditary
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedAlternative
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedStations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftLevel
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftCoordinates
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableSection

/-! # 扩展器理论的公共入口

`Eu_quot_d.los_l` 给出带谓词 Σ₁ 真值，`Eu_quot_d.compare_l` 构造逐点固定低层商的有界初等因子。
`Eu_factor_d.projection_l` 确定逐点像上确界以下的共同子集和第二行查询，源由低序数和单参数生成时认回目标投射。
`Eg_degree_d.evaluate_l` 从最大测试一致段的实际正缺表级构造一级商，非良基时给出下降列和外部坏测试。

ZF 中的有限支撑预扩展器、短扩展器、原公式与语义、实际幂集算子及其布尔、
乘积、坐标和有界投影运算、长度截断，以及武丁强嵌入的标准短扩展器识别。
现有源超幂系统与良基极限直接消费 Ex_short_d；源装配的 ZFC 边界单独保留。
woodin_rank_strength_l 按 ν 选择实际不可达 L>ν，恢复整个 V_L 覆盖、谓词一致性及完整谓词初等嵌入。
不可达选择消费原武丁测度的正则性和强极限性证明；同一目标缺少某个 L 的子集，最大强度恰为 L。
`It_ultra_d.hull_l` 与 `It_ultra_d.trace_l` 从实际超幂恢复支撑表示与测度测试。
`Eg_edge_d.support_l` 取生成元的向下闭包，`Eg_support_d.least_l` 证明它是最小序数支撑。
`Eg_factor_d.compatible_l` 从一张图的两份分解恢复较小支撑上的全部共同测试。
`Eg_edge_d.ordinal_image_l` 只用低测度表和低函数名字在另一模型内还原临界点像。
`Eg_compatible_d.number_l` 用后供体的一张表压小先前行号。
`Eg_compatible_d.gap_l` 把不能压小的情形限制为临界点的内部后继，并排除中间的生成元。
`Eg_hull_d.index_l` 计算生成元无界时的目标后继及其遗传大小截面。
`Eg_hull_d.squash_l` 在相干的后继索引层上给出带活动谓词的低名字解释，
`Iq_read_d.truth_l` 把原一阶公式翻译为压扁层中等价的公式。
`Eg_hull_d.indexed_club_l` 从片段的出现高度直接构造短 club 和它的全部旧截面，
并证明行号与临界点的内部后继具有相同的外部共尾度。
`Eg_hull_d.indexed_domain_l` 识别共尾像的测试域，完整应答等价于在该内部后继处连续。
`Eg_hull_d.indexed_total_l` 证明使用源内代表且输入基数不高于临界点时的完整应答。
`eg_derived_quotient_l` 从低层的有界嵌入构造零次长商的名字及关系，良基时得到共尾嵌入、
全部支撑测试和逐点低段等式。`Ew_raw_d.los_l` 对任意代表给出有界 Łoś 定理。
`eg_derived_low_l` 直接构造共同低层上的良基坍塌，`Eg_hull_d.derived_section_l` 计算共同后继的像。
`Ew_raw_d.wf_l` 用可数闭壳的一次反射排除原始商的下降链。`eg_h_derived_l` 在正则遗传层中
取壳，并从可接受层的局部后继构造同一测度表在所有幂集一致作用段上的良基零次商。
`Ew_raw_d.indexed_wf_l` 证明固定小表中的全部代表构成良基子关系。单参数生成时，任何下降列
给出共同后继上的可数共尾列。`eg_approach_quotient_l` 对内部可逼近壳返回传递商，或两站间的连续回拉。
`Ew_raw_d.reduce_l` 从共尾性恢复下方整个作用段，上方两商同时良基且良基时坍塌相同，或同时不良基。
`Ew_raw_d.descend_l` 将给定下降列逐项拉到早站。`Ew_reduction_d.cut_l` 识别早站低段与共同后继。
`eg_h_second_l` 先取壳链，再对平稳子族选站。`eg_second_l` 在所有单参数生成作用段上给出同一张测度表。
非可数共尾度时，`Ew_section_d.bounded_l` 从两根的有界图表恢复任一指定内部性质的可数见证。
`Ew_raw_d.shift_level_l` 从名字移位恢复良基性、常值方块和基数保持。`Ew_raw_d.copy_l`
在可数闭壳导出的零次长商中同步实现可数子模型的有限基、谓词截面及基数测试。
`Ew_raw_d.pair_l` 同时反射两根并固定共同点。`Ew_section_d.countable_l` 取同一个可数壳，
使两根的下图在共同低层的整个原像上相同。
`Eg_hull_d.first_collapse_l` 应用于接行后继中的首次满射，另一支在压扁层上给出首个纯理论缺失级。
若两高度相等且没有短 club，则缺失发生在第零级，并且充分长的完整限制片
均属于接行后继而不属于原载体。两份结构的较低级整表均可截回旧层。
原活动结构还给出真实的 Σ₁ 投射及全部旧参数域上的单值定义界或短 club。

`Ex_strength_d` 保留源内实际有界超幂及求值图；原强度公式随完整初等图搬运，
`realize_l` 在指定超幂中读出相对最大强度，未把像支撑当作背景不可达基数。
同一入口还构造所属模型中的原始不可达性与短扩展器判断；不可达性沿完整初等图及严格极限秩截断保持。
`woodin_type_stretch_l` 对实际 Vη 中任意内部有限元组构造无界多个临界点；
同时构造 V(η+1) 中的完整 κ 型及其 Vη 前驱，定义域由实际查询核验。
该前驱由不可达强度的实际扩展器伸展后，投影恰为同一元组的 τ 型。
类型量化全部内部公式码，像查询域覆盖目标中的新名字列。
`ee_one_step_l` 完成原定义的子类型查询的一步伸展；`woodin_elastic_step_l` 自动给出
同一元组在相差两层的秩段中的弹性类型、超过关系及实际扩展器实例。
`Ep_strong_limit_d.rank_l` 用实际秩层枚举自动构造严格正则截断的源，并保留原扩展器的最大强度、
秩层枚举、内部不可达性及短扩展器判断；有界超幂保留同一节点、传递像和求值图。
相对测度族可跨模型施加；双映射复制自动构造两侧超幂、唯一初等复制及常值交换方块。
相同扩展器的两次施加保持完整 L 上的有限幂子集一致性，且 L 本身属于两侧后继；
坍塌后的复制在 L 上等于 σ。支撑秩段带实际枚举时，复制在 L 本身及整个 j(κ)+1 上也等于 σ。
复制入口固定原树的实际超幂，并保留目标实际超幂和两张常值箭头的交换方块；所属判断沿原初等图搬运。
源证书包含小外延关系的实际塌缩闭包；`Ea_subset_d.transitive_l` 从源内的小枚举图自动编码关系，
再由有限幂一致性和目标内塌缩证明同一个传递集合属于另一源。
`ep_copy_countable_restriction_l` 从源内可数旧嵌入、内部不可数共尾性及支撑以下一致性，
实际构造复制在已枚举传递域上的限制图。不可达 Vκ 的 κ 枚举及 Hχ 中的成员资格已有实际构造。
`Er_level_d` 将相对秩历史与实际枚举一同传输，并直接供秩段限制恢复使用。
`Ep_source_d.tree_branch_l` 另消费独立枝反射，在任意字母表的源内前缀树上构造源内分支。
`Ep_source_d.at_tree_l` 实际构造检验全部内部公式的嵌入尝试树；
`Ep_source_d.countable_membership_l` 从源内可数域及外部完整初等图，返回保留规定限制的
源内完整初等嵌入及其图的源内可数性见证。
`sh_source_iff_l` 保持模型内小 Skolem 壳及实际枚举；`ep_skolem_step_l` 构造源内壳、
传递塌缩与小枚举，再由两源的有限幂一致性证明塌缩属于另一源。
弱源接口已直接适用于正则 Vβ，无强极限前提；源内小性、统一化、塌缩与后继调用均已迁移。
`ep_skolem_rank_step_l` 已将源内尝试树回收、严格秩界及 Vκ∪{κ,σ} 的指定种子调整接通；
返回属于两源的新传递模型，嵌入与可数性见证属于新模型自身，指定低秩值保持不变；
同一输出自动保留完整源、枝反射、层级、相对幂集及小壳闭包。
`Ex_short_d.node_l` 自动构造携带上述不变量的实际短扩展器后继；枝反射经同一共同纤维证明。
`Ep_source_d.rank_l` 与 `skolem_rank_l` 保持内部正则秩段的源证书及小壳性质。
主测度覆盖每个非空的旧子集，补入空集就得到有限幂的相对幂集。
`It_local_d.finite_power_l` 和 `It_local_d.apply_l` 因而只需内部所属判断及相应子集一致性。
`bounded_model_l` 自动构造留在所属源中的有界分量商。
`Ea_subset_d.word_index_l` 只用有限幂子集单向包含搬运整张有限列编号，
`words_l` 和 `rows_l` 随之搬运混合长度的列集和整列测试。`levels_l` 是逐元数的实例。
`Ek_reflect_d` 记录带两个参数截面的有限元表。它在内部有限复合下封闭。
`Ex_derived_d.inside_l` 由无重复支撑的测度片段恢复整张表，`Ek_table_d.transport_l`
利用内部基数层的枚举将整张表送到另一源。`Ek_check_d` 允许一处临界点对应共尾多张表。
`Ek_tower_d.rank_l` 由后继层塔及所有有限元反射检验恢复不可达秩层。
`Ek_reflect_d.ultrapower_l` 从表构造实际超幂，`Ek_lift_d.recover_l` 逐项认回原表，
`Ek_lift_d.predicate_l` 给同一张图赋予完整的带谓词初等性。
`Ek_match_d.collapse_l` 用成员关系及编号覆盖界还原任意被覆盖的传递集。
`Ek_tower_d.woodin_l` 给出一项失败关系，或高度满足带谓词强性定义的 Woodin 性。
`Ek_check_d.preimage_l` 沿传递包含映射回拉检验，内部取得的失败关系因而在外部仍然失败。
`Ek_tower_d.enumeration_l` 给共同载体按其高度编号。序数关系码与直接给出的被动谓词
都可用于在相对 Jensen 内模型中寻找反例。`ek_hull_l` 用一条闭句保留所有内部基数的反例界。
`Ek_hull_d.predicate_l` 回到背景中给出对应的关系及出现高度。
`Eg_index_d.recover_l` 从一阶判据重建有限支撑壳，`Eg_index_d.row_l` 由索引图构造整行测度。
`Eg_edge_d.restrict_l` 将一条作用边限制到共同低层，`agreement_l` 比较同一行在不同源上的作用。
`It_local_d.common_l` 从供体的有限幂幂集及对角论证构造真实的临界点后继层。
`Eg_hull_d.indexed_models_l` 从后继索引和一致性证明临界点层及其像满足 ZFC。
`Ek_total_d.extend_l` 与 `reflect_l` 先上移全部检验，再把完整性闭句反射到临界点层。
`Ek_check_d.image_l` 与 `ek_high_l` 将传递模型中的检验送到外部，用一次序数编码取得真类结论。
`Eg_record_d.unique_l` 从被动谓词读回临界点和整张测度图，`internal_l` 把图收进含行号的层。
`Eg_record_d.local_iff_l` 给出供体认可该行的充要条件，即它不能将行号压入临界点。
`eg_segment_l` 在前驱中取最大的测试一致段，并找出下一层中把这一段压到临界点的单射。
`Ep_system_d.project_l` 将原始名字满射到直极限，保持并反射相等和隶属，二者良基性等价。
`Ew_source_d.realize_l` 只用互异可数坐标上的共同分支实现全部大条件。
`Eg_floor_d.apply_l` 从共同低层构造作用，非良基时给出无法共同编号的代表族与双方缺失的测试并集。
`It_local_d.bounded_wf_l` 证明同一源内传递集中的代表给出良基子关系，无需源的幂集公理。
`It_local_d.unbounded_l` 从最大基数上的下降情形提取在每个正集上都无界的函数。
`Eb_unbounded_d.cofinality_l` 用小值域分色确定层内共尾度。
`Es_family_d.fiber_l` 在合并测试属于源时回收外部共同赋值。
`Eg_trace_d.projection_l` 从唯一坐标 d 处读出单种子测度，`Ed_filter_d.inner_l` 只需该测度外部可数完备，
用一次任意长的有限支撑超幂把高度推到真实基数以上并逐点固定低序数。
`source_fiber_l` 再用所属模型的
枝反射和原可数共同纤维公式得到实际源内 κ 值纤维。
`It_local_d.source_wf_l` 已从任意下降链构造统一源内代表界、实际源内约束列与共同纤维，
证明相对后继良基性。无枝标签关系复用同一回收与求值，给出后继枝反射保持。
`It_local_d.node_l` 只需施加源含有测度图，无需包含其整个所属模型。支撑长度从图本身读出。
`It_local_d.closed_limit_l` 从所属源对有界值域的背景 ω 序列闭性构造跨模型良基超幂；
逐步选择的测度一集合均由原所属测度回收，不要求所属源包含于施加源。
`It_ultra_d.closed_l` 从共同强度秩段和所属源内部的 ω 正则界证明 nice 后继保持
背景 ω 闭性；`ep_value_apply_l` 在同一实际超幂中读取 j(f)(a)=[a,f]。
`ep_set_value_l` 搬运整张有限真值表，在 j(A) 中读取任意代表赋值的全部内部
公式；不要求 A 的高度正则，也不要求目标赋值属于常值嵌入的像。
`ep_set_copy_l` 将 π:M→A 复制为原实际后继到 j(A) 的完整初等图，保持常值
交换方块、长度端点及全部有限 L 幂子集上的 σ；包含因子通过有限代表矩阵
直接证明全部内部公式的保持，代表求值的外层目标与复制图的小目标分别保留。
`atoms_l` 和 `normal_l` 直接读取内部原子条件与源内正规性；`successors_l` 构造两侧
后继并证明支撑端点上的子集一致性。`subsets_l` 通过源内有界迹将自身超幂的子集
送回所属模型，复合后直接给出小模型编码所需的 `Ea_subset_d`；全部单向搬运接口已迁移。
`it_ultra_rank_l` 证明内部正则秩段的超幂恰为 j(Vα)，并保留实际限制 j↾Vα 作为同一超幂边。
`it_ultra_unique_l` 识别同源同扩展器的实际超幂及嵌入；`it_ultra_rank_agree_l` 将共同
正则秩段送到同一秩段，保留同一限制嵌入，并给出该像高度以下的有限幂子集一致性。
`it_ultra_owned_image_l` 用支撑秩段的实际枚举控制全部有界代表节点，在所属源中
还原同一个超幂像及求值图；`Eb_collapse_d` 保留实际节点关系与有界塌缩证书。
`eb_owned_value_l` 双向搬运 κ 值代表，直接把施加超幂的实际 j(κ) 及求值图放回所属源；
`Eb_collapse_d.map_l` 传输全部节点及原求值图，`realize_l` 辨认为目标施加超幂的同一值。
`Ea_maps_d.function_l` 从有限幂编码推出两图在 κ 值函数上一致；`ep_copy_bounded_l`
由此证明复制与 σ 在 j(κ) 以下相同，常值方块处理端点；普通后继复制和集合像复制均使用同一接口。
`Ea_maps_d.set_function_l` 进一步搬运集合值代表的完整成员编码；`Eb_trace_d` 保留所属源
实际分离出的完整支撑迹。其传输和跨源读取证明 `ep_copy_subsets_l`，得到有限 L 幂子集上的映射一致性。
`Ea_maps_d.transitive_l` 再以源内实际枚举的关系码和塌缩唯一性，证明整个被枚举传递集合上逐点一致；
同一后继复制入口已返回这一结论及原来的限制图恢复。
`ep_countable_ultra_l` 在包含源内构造全部原代表及测度一关系，借满射呈示回收同一个
原超幂及其可数编号。复制入口从旧嵌入图的源内可数性自动产生这些输入；
原超幂的成员资格、定义域和编号均由实际构造给出。
`ep_set_restriction_l` 以有限真值表证明集合限制的完整内部初等性。
`It_local_d.rank_l` 保持严格极限秩段中的原短扩展器公式，包括内部极大性及可数共同纤维。
`It_local_d.of_rank_l` 将同一原公式向上读取；`Ex_strength_d.of_rank_l` 保留同一个
有界坍塌和最大强度证书，均只要求拥有的极限秩段。
`It_local_d.subsets_l` 将指定实际后继的支撑子集送回原所属模型。
`It_local_d.return_l` 还构造所属模型自己的实际后继及两后继在支撑上的一致性。
迭代层复用这些构造完成整树复制、移位秩及 nice 返回。
ω 个 Woodin 及其上一个可测基数推出 L(ℝ) AD，主定理为 `wd_lr_ad_l`。
-/
