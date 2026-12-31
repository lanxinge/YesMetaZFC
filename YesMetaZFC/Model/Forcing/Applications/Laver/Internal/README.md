# 理想 Laver 力迫的内部模型证明

入口为 [Internal.lean](../Internal.lean)。统一命名空间是 `YesMetaZFC.Model.Forcing.Internal.Laver`。数学陈述和用法见[新鲜函数谱](../../../../../../markdown/FRESH_FUNCTIONS.md)。

建议从 [Answer](Answer.lean) 看最终声明，再按需求查看以下三个层次。

| 需要的对象 | 声明 |
|---|---|
| 地模型中全部前缀树的实际集合及序 | `full_presentation_l`、`Lv_site_d` |
| 地面可定义的函数矩阵 | `Lv_rows_d`、`Lv_fresh_d`、`Lv_spectrum_d` |
| 商扩张里对函数本身的判断 | `Fresh_l`、`InGeneric_l`、`Lv_site_d.extension_spectrum_l` |
| 所有地面序数上的长度判据 | `Lv_site_d.generic_length_l`、`Lv_site_d.forces_length_iff_l`、`Lv_site_d.name_length_l` |
| 从泛型读出新函数 | `World.stem_union_l`、`World.omega_l`、`no_fresh_successor_l` |
| 原力迫关系 | `lf_body_m`、`Lf_params_d`、`Lv_site_d.forces_iff_l`、`Lv_site_d.forces_not_l` |
| 可数近似性质 | `la_body_m`、`La_params_d`、`Lv_site_d.forces_approximation_l` |
| 原语言闭句 | `fresh_sentence_m`、`question_7_18_m` |
| 原 ZFC 推导 | `fresh_d`、`question_7_18_d` |

## 1. 树和内部选择

| 模块 | 数学内容 |
|---|---|
| [Tree](Tree.lean) | 从模型的有限列全集分离条件集。给出全树、树干、截树和直接后继。 |
| [Prefix](Prefix.lean) | 用定义域和函数图比较前缀，找出首次延长的数字。 |
| [Choice](Choice.lean) | 对模型中实际存在的关系表选取见证。`Lc_batches_d` 表示任意内部可数多批测试都有共同上界。 |
| [Graft](Graft.lean) | 在正后继集上拼合部分树，反向追回见证子树。沿坏节点删去小集。 |
| [Full](Full.lean) | 补回树干的前缀及取锥，证明包含关系的双向传递。 |
| [Transport](Transport.lean) | 构造内部序同构的正反向表，沿表搬运所有坐标的决定值。 |
| [Presentation](Presentation.lean) | 由完整树或锥的实际呈现给出统一的 `View`，不假设谱结论。 |

## 2. 分歧与融合

| 模块 | 数学内容 |
|---|---|
| [Labels](Labels.lean) | `Lc_val_d` 读取一个标签，`Lc_dec_d`、`Lc_diff_d` 表示同时决定和分歧。`SplitCase` 是局部反证分支。 |
| [Fork](Fork.lean) | 模型中分离好节点集并取共同测试上界，证明两种不同答案都可由纯加强取得。 |
| [Avoid](Avoid.lean) | 在内部自然数上归纳，取得先于禁用表选出的统一测试集。 |
| [Greedy](Greedy.lean) | 内部依赖选择逐项增加有限表，取并得到一个完整函数图。 |
| [Block](Block.lean) | 避让使能纯决定同一批次的后继至多一个，违反正分裂。 |
| [Layer](Layer.lean) | 同时修剪指定绝对长度的一整层，只约束该层以上的节点。 |
| [Fusion](Fusion.lean) | 内部递减树列、稳定性和交树。以最后所取加强的实际树干反驳统一决定。 |
| [Matrix](Matrix.lean) | 用矩阵正则性构造 `SplitCase`，排除在整域新、在各测试集上都旧的情况。 |
| [Branch](Branch.lean) | 以树干坐标构造合法地面矩阵，证明它在每个条件上给出新鲜的 $\omega$ 序列。 |

## 3. 泛型商与原力迫公式

| 模块 | 数学内容 |
|---|---|
| [Order](Order.lean) | 内部包含序及其域外排除值。泛型只需命中来自地模型的集合。 |
| [Name](Name.lean) | 规范地嵌入、函数名标签的正则性、三元关系表。 |
| [Read](Read.lean) | `World.read_l` 从给定函数读出矩阵，`World.realize_l` 从矩阵构造名字和值。 |
| [Restriction](Restriction.lean) | 一段图是旧限制当且仅当同一泛型内有条件同时决定这段。 |
| [Truth](Truth.lean) | 以一次地面稠密测试判定所有指定限制和整体的新旧。 |
| [Extension](Extension.lean) | 由扩张序数值域取得旧界。把实际新鲜函数和被接受的矩阵证书相互转换。 |
| [Spectrum](Spectrum.lean) | 对每个给定泛型建立地面正则基数上的谱等式。 |
| [Reindex](Reindex.lean) | 从内部严格共尾列取逆，在像外填零。沿所得满射拉回矩阵。 |
| [Lengths](Lengths.lean) | 新鲜长度是非零极限序数。对每个地面序数，存在新鲜函数当且仅当地面共尾度为 $\omega$。 |
| [Pool](Pool.lean) | 在扩张中用旧图幂集的规范像识别旧限制。 |
| [Approximation](Approximation.lean) | 在地面构造全部可数子集组成的测试族，证明函数版本的可数近似。 |
| [Subsets](Subsets.lean) | 用模型里的二值特征函数恢复旧子集。 |
| [ApproxFormula](ApproxFormula.lean) | 旧幂集和旧可数子集族的参数、可数近似扩张公式。 |
| [Trace](Trace.lean) | 在泛型商中分离有限交解码集，找出携带新信息的有界前缀。 |
| [Formula](Formula.lean) | 两种谱判据、参数存在、正反力迫及全称闭句的语法。 |
| [Forces](Forces.lean) | `World.native_iff_l` 和 `Lv_site_d.generic_forcing_iff_l` 对接实际函数与同一泛型中的原力迫判断。在中间可数模型中构造经过给定条件的泛型。 |
| [Theorem](Theorem.lean) | 初等反射消去可数性，强完备性给出原 ZFC 推导。 |
| [Answer](Answer.lean) | 汇总一般理想及密度零实例的地面、力迫、商扩张和闭句结论。 |
| [Comparison](Comparison.lean) | 与原文的后继集、无原子性、扩张保持 ZFC 与序数、某个泛型的存在量词逐项比较。 |
| [Stems](Stems.lean) | 在商扩张中证明完整树的树干之并是所需见证，并对所有包含序排除后继长度。 |

## 4. 密度零实例

| 模块 | 数学内容 |
|---|---|
| [Ideal](Ideal.lean) | 对内部有限集作归纳，证明含单点等价于包含所有有限子集。 |
| [Density](Density.lean) | 以内部有限基数比较表达渐近密度零，验证单调性和真性。 |
| [Union](Union.lean) | 借助两个不同标签和内部有限集比较证明有限并封闭。 |
| [Strict](Strict.lean) | 删除一个末列点，将非严格判据转为严格判据，并证明反向。 |

## 5. 历史、预测与标准截面

[中文证明与范围](../../../../../../markdown/LAVER_NOVELTY.md)给出各层参数和量词。以下结论在模型语义层陈述。固定一个旧预测器时允许任意 ZFC 地模型。关于标准截面的构造使用外部可数、可计算饱和的地模型。

| 模块 | 数学内容 |
|---|---|
| [Prediction](Prediction.lean) | `escape_l` 对按历史给出的理想小集同干剪枝。`World.step_iff_l` 识别商扩张里的真实历史和下一位。 |
| [Agreement](Agreement.lean) | `agreement_l` 与 `sparse_iff_l` 分开精确命中和只要求覆盖。 |
| [Definable](Definable.lean) | `named_tail_l` 给固定有限参数下全部可定义预测器一个共同截止点。 |
| [Control](Control.lean) | `switch_l` 执行指定内部长度的历史规则，再改为超过指定上界。`named_start_l` 安排任意内部起点。 |
| [Levels](Levels.lean) | `standard_cut_l` 把分界放在没有最小外侧元素的标准截口。 |
| [Named](Named.lean) 与 [NamedLevels](NamedLevels.lean) | `named_levels_l` 用[可定义单项索引](../../../../SetTheory/Multiverse/IndexedTests.lean)和逐点后继形成标准级与非标准级的严格分离。`named_standard_cut_l` 同时处置任意标准公式。 |
| [Visibility](Visibility.lean) | `observable_iff_l` 刻画全部可预测位置集。`comparisons_l` 给出准确相等和允许高估两份实际接受表。 |
| [Observation](Observation.lean) | `standard_boundary_l` 与 `density_standard_cut_l` 在真实泛型商中给出分界、旧前缀及标准系统保持。`density_example_l` 另给出可计算饱和扩张中的完整型标准码。 |
