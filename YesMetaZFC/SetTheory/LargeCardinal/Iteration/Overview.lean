import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Fork
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BoundedRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HighUniqueness
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LocalAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Descent
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.InitialPull
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptRegular
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.NiceReturn
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Weak
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 迭代树、后继扩张与极限添枝的公共入口

任意内部序数长度的树序、模型列、完整初等嵌入列和操作列；单根、pad、
任意树前驱上的实际超幂扩张、后继一致性及三结点分叉均有自动构造。
`it_local_apply_l` 由所属模型内部的短扩展器、施加源中的同一测度图和有限幂一致性构造活动步，
返回加入原树的同一实际节点以及枝反射、层级、相对幂集、传递包络和小壳不变量。
`it_local_apply_agree_l` 同时构造所属模型的实际超幂，保留两侧后继的一致性，并把
支撑范围内的新子集送回原所属模型。
共尾枝的实际直接极限、完整规范初等嵌入、传递坍塌及整树极限扩张均已构造。
`it_rows_l` 和 `It_links_d.system_l` 只用 KP 从带标号节点与可用的箭头构造定向系统。
`itb_search_l` 在可数坍塌中找出所有外部候选枝的并。指定传递初段时只检验
商中向下封闭的部分，另可规定谓词、代表值及覆盖范围。唯一候选枝由 `Itb_match_d.return_l` 收回。
`itp_root_l`、`Itp_tree_d.apply_l`、`pad_l` 和 `limit_l` 构造按生成元和后继界选前驱的树。
实际作用失败时给出不一致的有限幂子集或商的下降列。
`It_tree_d.acceptable_l` 把可接受极限根的层级沿整棵树传递。
`itp_predicate_l` 和 `Itp_predicate_d.maps_l` 从根的截面像构造各站谓词及带谓词初等图。
`It_wf_branch_d.recover_l` 对这种树的良基共尾枝取实际传递末模型。起点为临界点和
单个参数生成的层，且带谓词末模型属于可数坍塌时，可收回原枝和实际起点图。
这里使用各节点的传递隶属呈示、所属模型中的短扩张子和同临界点的行号条件。
`It_branch_d.two_cf_l` 由不同的两条共尾枝构造树长的可数共尾序列。
`Itb_match_d.reflect_l` 从两个候选商的良基部分读出公共参数，给出具体行长违例，
或给出共尾于支撑总界的一列临界点及其相邻截面。无需两商整体良基。
`Itv_link_d.sources_l` 定位连续两次施加的源，证明第一次后继和第二个源在下一临界点的测试一致。
`Itb_match_d.common_reflection_l` 将各个参数的表放入由稳定测试确定的同一个传递载体。
每张表保持布尔运算、坐标代入、序、低常量、有界投影和载体内的可数共同赋值。
`Itv_stable_d.successor_l` 在载体中构造实际的内部后继基数层，并给出遗传大小刻画。
`Itb_match_d.high_return_l` 收回指定候选枝，或给出行长违例或被可见段遗漏的反射反例。
`Itb_match_d.high_unique_l` 与 `high_recover_l` 用壳内基数截断，例外为行长违例或含 Woodin 的内模型。
`Itv_common_d.terminal_l` 将共同载体识别为实际末模型按被动谓词计算的 Jδ。
`It_end_d.shared_l` 对每个壳和末模型共有的参数分别搜索传递闭包。
`Itp_length_d.limit_card_l` 排除极限站的首次行长基数性违例。
`Itp_length_fault_d.local_l` 把全树行长违例化为具体的行长逆序、重复或一个供体的低层反例。
`Itc_loss_d.defect_l` 用最早的相邻谓词分歧取得供体自身的低层超幂反例。
`It_end_d.passive_l` 在回收失败且没有这些反例时认回被动截面，取出早于低反例的首次新增。
`Itv_first_d.root_l` 反射首个新增点，把反例还原到根上，包括一元测度的外部可数交失败。
`Itq_history_d.persistent_l` 证明按实际记录递增选行时，各后续节点保留旧行号层的谓词。
`Itq_tree_d.apply_l` 从记录构造后继。前驱若有额外测试，则在最大一致段还原顶行、
验证每段的截面并取唯一的首次缺表级。除零次商外，正次数时还计算一级商、同名因子和两次商的共同投射截点。
整层与真初段的非良基情形都给出共同赋值的具体反例。
`Itq_tree_d.obstruction_l` 把含图前驱上的整层下降限制到可数共尾的根高度，其最大基数在根中奇异。
这时新临界点只能是根中该最大基数的内部共尾度沿树图的像。
`Itq_tree_d.recovery_l` 对逐行认证的根和经过生成段的给定良基枝，在无含 Woodin 内模型时回收原枝。
`It_wf_branch_d.small_recovery_l` 和 `bounded_recovery_l` 对生成边源内的遗传小谓词
及有界序数谓词回收原枝。无需给定末模型在壳中，仍保留具体行违例和含 Woodin 内模型两种例外。
各阶段有实际良基证据且共尾度大于 ω 时，用 ZF＋DC 证明枝极限良基；可数共尾长度的可延伸树由最小
后继递归选枝，实际相容的良基实现保证所得枝良基，只需 ZF。
任意内部极限长度的 padding 树提供直接实例，其良基结论使用实际根良基证据。
`pn_copy_step_l` 从指定实际超幂中的严格正则秩段构造下降模型，旧图在整个
支撑秩段及端点上保持相同，原缺失子集见证和新旧目标的共同秩段一并保留。
下降模型、嵌入行和全部内部有限历史均有一阶编码；`pn_initial_row_l` 从可数
传递域的给定初等图自动回收模型内图和可数编号。`pn_history_extend_l` 从原树
及实际正则秩段列延伸每段历史，保持所有前驱的一致性及缺失子集。
`it_pnice_no_drop_l` 在恒等段保持同一秩段，对全部有限历史先取末模型、再取原高度的隶属极小值，排除连续下降。
`ja_failure_l` 从返回嵌入的失败实际构造联合尝试关系及正则基数值下降秩。
尝试链解码得到共尾枝、完整初等腿和实际传递直接极限，根复合式精确保留。
`Ic_model_d` 编码可数闭工作模型，正规秩层提供实际初值；`rank_apply_l` 将拥有
秩段中的 nice 扩展器向上读取，构造完整工作源上的同一超幂、可数闭后继及共同强度秩段。
`Ic_row_d.copy_l` 用实际类依赖选择及相容图列取并构造长度 ω 的整棵 nice 复制树；
保持同一树序、全部前驱一致性、常值方块、原根嵌入及每个可数闭工作模型中的拥有目标秩段。
联合节点的完整初等性已迁移到实际有限真值证书；`Ja_space_d.full_image_l` 用源内
绝对性及有限部分图闭性证明像树包含全部背景联合节点，并保持原严格扩展关系。
`it_countable_image_l` 保持原树序并搬运模型列、嵌入列及枚举列；有限尝试值经实际坐标逆图保持。`Ic_history_d.rank_l`
构造定义域恰为内部 ω 的移位高度列，在每条严格树边上证明新高度小于旧高度的像。
高度在所属模型内正则；`rank_cut_l` 构造包含同一扩展器与支撑的实际秩段列。
`it_copyable_failure_l` 从可复制原关系树的返回失败自动装配正规根上的完整下降反例。
`it_ultra_read_l` 从传递有限闭源中的相对超幂证书恢复原指定超幂边；有限幂、商类、
直接极限、常值图、坍塌和复合图全部保留，完整初等性由原 Łoś 定理重新证明。
`rank_read_source_l` 为任意包含 ω 的拥有极限秩段提供读取闭性，不要求高度正则。
`it_copyable_return_l` 对整棵反例取有限反射层与可数壳，恢复工作 nice 树和实际下降秩段，
由原正则根构造 Pₙ 初始行，最后调用下降反证。因而以实际可数传递模型为根的 nice ω 树，
其给定根嵌入沿某条共尾良基枝返回原 Vθ，根复合式精确保留，无需额外高度假设。
`it_nice_weakly_iterable_l` 自动构造实际 ω₁ 及公开枝策略。后继应答使用原 nice 树返回定理，
可数极限先取全部相容旧图的并，再构造同一商投影的传递极限与规范腿。
内部选择函数产生唯一超限运行，合法历史的原公式归纳排除失败；唯一重放把内部
返回列消去，得到只读公开走法历史的集合函数。获胜证书覆盖直到 ω₁ 的所有初始对局。
-/
