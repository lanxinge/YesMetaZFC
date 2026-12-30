# Woodin 可数平稳塔的实际入口

本稿补上 [LR 表示稿第 5.4 节](PMAX_LR_REPRESENTATION.md) 使用的单一 Woodin 塔入口。
在 ZFC 中，设 ζ 为 Woodin，G⊆Q_{<ζ} 为 V-泛型。下文从实际平稳集合及短 extender 出发证明：
原始泛型超幂良基，其传递塌缩 M 含 V[G] 的全部实数；对每个 X∈Vζ，$J[X]$ 是 M 的元素。
不把预饱和、半适当反射或目标闭合性列为额外假设。

**当前形式化边界。** `Stationary/CountableProjection.lean` 已构造全部内部可数子集族
及保持可数性的精确交迹上投影；[CountableMeet](../YesMetaZFC/SetTheory/Stationary/CountableMeet.lean) 的 `fs_trace_stationary_l` 已证明平稳下投影。
`CountableTower.lean`、`CountableMeet.lean` 已构造真实可数塔及其与全塔之间的共同加强回收。
`CountableRestriction.fe_countable_trace_l` 在 O10 的同一个 P 内构造真实限制集合，
证明向上封闭与任意两成员的低塔共同加强。完整地面泛型性还要用下文的种子判据与稠密集补全。
`Cardinals/WoodinClosedStrength.woodin_closed_strength_l` 已从原 Woodin 定义得到
同一实际强目标的秩覆盖、谓词一致与背景内部 ω 序列闭性；其源为实际 Vδ，
不是另行假设的全宇宙类嵌入。`CountableTargetEnd.ch_target_end_l` 已构造第 3 节
ST8 的目标内初等壳、实际保护层与捕获见证；[`ce_captured_extension_l`](../YesMetaZFC/SetTheory/Stationary/EndExtension.lean)
已构造第 4 节 ST9 的可数完整初等端延伸、精确低迹及捕获转移。
`BadShellReflection.bh_woodin_reflect_l` 已完成任意单个预稠密族的坏壳反证：
实际选择预算、编码预算和预稠密族的两个标签，沿同一强目标读回相容条件，
构造初始壳并用 ST8 矛盾，最终生产避开全部坏壳的真实 club 函数和捕获端延伸。
`BadShellCommonBudget.bh_common_budget_l`、`bh_woodin_common_reflect_l` 已把内部可数任务
统一到一张预算图及同一个可测 κ；`BadShellClubTable` 给出实际 ω 索引避免 club 表。
`SingleTowerCapture.ct_woodin_antichains_l` 完成 ST10。一个共同加强使整列极大反链中
与它相容的成员同时落入同一个 $V_\kappa$。实际泛型命中这种加强后，
[SingleTowerNames](../YesMetaZFC/SetTheory/Stationary/SingleTowerNames.lean) 给出同时读取及检查值序列的可数界。
`SingleTowerWellFounded` 把任意地面图界上的实际下降列经一个像种子重建到原始商，
由 Foundation 排除。正规秩片段包含完整前驱，实际坍塌在重叠处相等。
[`ct_collapse_l`](../YesMetaZFC/SetTheory/Stationary/SingleTowerConstants.lean) 由此完成 ST13。
`SingleTowerReals.ct_reals_l` 完成 ST14，逐点固定全部内部自然数并识别两侧实际 Baire 空间。
`SingleTowerOrdinals` 给同一传递像的全部序数及向上秩界，
`SingleTowerSeedCollapse` 恢复好壳反证中地面支撑的检查值。
`SingleTowerSharp.ct_sharp_compare_l` 在指定检查高度运输地面 sharp 的短层证书。
同一坍塌中的实数集已由 ST14 识别，故可直接与塔侧 SH12 的完整实数 sharp 比较。
`CaptureCondition.sh14_condition_l` 已完成 SH14 双层内部公平调度及最终平稳捕获条件，
并给出与第一低塔每个条件的实际共同加强。[CountableGeneric](../YesMetaZFC/SetTheory/Stationary/CountableGeneric.lean)
已把种子判据接到真实限制的完整地面泛型性；`CountableExtension` 将它落实到同一个 P
中的实际限制集合。原始初等因子及直极限、扩张内部的有界代表系统与关系极限也已构造。
两个极限在整个目标秩段上已满对应，真实坍塌给出精确序数高度、原始极限的实际实数集及源蓝图 B_N。
`CountableRealUnion.cr_rank_real_union_l` 已识别原始极限的实际实数集为各低塔强迫扩张实数的并。
反向通过下一座低塔读取实际泛型迹与低秩名字接受表。单 Woodin 塔高度等式 (ST18) 已在 R1a 使用的同一传递坍塌中成立。
现有构造直接在任意指定界以上选取不可达强度 L，并在同一目标证明 ω 闭性，
因此无需另造一条 ω₁ 长的 ℶ 不动点序列。`CountableWindow`、`BadShellAbsolute`
已证明坏壳集合、完整 club 检验及计数图在同一极限秩窗口的秩界与双向绝对性。

这些接口没有把半适当性或稠密捕获当作输入来宣布目标完成。ST8 输入真实相容条件的
捕获点、实际限制嵌入与 Skolem 图，输出同一强目标内部的见证；相容初始壳由
`CountableCompatibleInitial.ch_compatible_initial_l` 构造。ST9 输入小壳 W 后实际构造 X′，
κ 只需极限；单任务小壳 W 的存在现在由 `bh_woodin_reflect_l` 对合格的闭壳实际给出。
`CumulativeFunction.v_small_range_l` 已把小函数值域的秩界与函数图入秩段分开，
前者不要求定义域先属于该秩段，避免在可数低迹的保护界上循环。

**已实现的单任务出口。** 输入 Woodin δ、实际 Vδ、预稠密 D 与任意 a∈Vδ，输出
κ<δ、K=Vκ、U=P(K)、E=D∩K、完整坏壳集合 C、T=U^{<ω} 及实际 F:T→U。
κ 的可测性由同一嵌入导出，且 a∈K。每个 Z∈C 都不对 F 闭合；因此每个包含 κ、E、
对 F 闭合的可数 Z≺U，都有可数 Y≺U，满足 Z⊆Y、Y 捕获 E，并存在真实 β<κ，
使 Y∩Vβ=Z∩K。保护层使用实际 Vβ 的存在式，无需额外构造最小秩界。
这条出口不把 f、相容条件、大环境、Skolem 图或目标正确性作为额外输入。

**动态任务与 SH14 出口。** [CaptureStep](../YesMetaZFC/SetTheory/Stationary/CaptureStep.lean) 在背景中构造覆盖所有任务与保护集的
实际反射选择图；`CaptureStep` 由该图生产保持保护交迹的真实捕获后继。
[CaptureClosure](../YesMetaZFC/SetTheory/Stationary/CaptureClosure.lean)、[CaptureFairness](../YesMetaZFC/SetTheory/Stationary/CaptureFairness.lean) 沿内部 ω 公平处理所有出生壳的全部元素，
`CaptureClosure.cs_close_l` 因而捕获最终并壳中全部有效低塔任务。
[CaptureOuterLimit](../YesMetaZFC/SetTheory/Stationary/CaptureOuterLimit.lean) 构造第二条内部 ω 链，每完成一个塔就冻结
整个 P(Vηᵢ)，同时排除后来新增的旧塔任务并保留捕获支撑。
`CaptureStationary` 将任意闭包检验下的真实点分离成平稳集；最后由
`sh14_condition_l` 证明它属于实际 V_m。ρ 只需是塔列的极限上界，m 只需是高于 ρ
的极限序数；这一条件构造不消耗上方可测性。

**SH14 之后的实际出口。** `ft_capture_seed_l` 在未坍塌的上方商中把捕获见证识别为
地面常值像，再用支撑种子判据得到真实 G 成员。相对稠密集通过加入与原条件不相容
的低条件补成预稠密集；低塔共同加强排除不相容分支，所以得到完整 `Generic_d`。
`fe_countable_generic_l` 同时给出 H∈P、精确成员方程及对每个地面稠密族的 `Gset_d`。
`CountableTowerFactor`、`CountableTransition` 保持同一代表图，证明全部纯／项目公式
的初等性、恒等、复合和上方交换律。`CountableRawLimit` 对内部 ω 列的所有低阶段
构造未截断原始商，证明共同阶段判别、余锥唯一性及原始极限的 ZFC 模型性。
`CountableStageLimit` 则在扩张中构造 V_m 有界代表的实际分量、过渡图、关系与极限商，
并给出到上方有界商的单射和成员关系反射；其内部良基性由同一个上方坍塌回拉。
`CountableSystem.sh14_stage_quotient_l` 已证明这些阶段非空，且确为真实低塔有界商。
此处没有把有界关系极限的良基性扩大为整个未截断原始极限的良基性。

证明的难点是第 3 节的 Woodin 反射。它产生的实际输出是：任意可数列 predense 集合，
在任意给定条件以下，都能由一个 ζ 以下的共同支撑同时捕获。
随后分别用这个输出排除原始超幂的下降链、表示新实数；无需先证明目标对全部外部 ω 序列闭合。

主要来源为 [Larson，Six lectures on the stationary tower，§3](https://paulblarson.github.io/toronto_tower.pdf#page=7)
及其配套 [短 extender 讲义，§5.17—5.19](https://paulblarson.github.io/toronto_presat.pdf#page=21)。
以下展开其可数塔实例，并分开处理原始商与良基塌缩。

## 1 实际塔、投影与正规性

记 I_X＝𝒫_{ω₁}(X)，只包含 V 中的至多可数子集。
club 是对一个可数族有限元运算闭合的点集；这与通常的一个有限元闭包函数定义等价。
条件 a 是某个 I_X 的平稳子集，且 a∈Vζ；记 X_a＝⋃a。
平稳性保证 X_a＝X。序为

$$
a\le b\iff X_b\subseteq X_a\ \wedge\
             \forall u\in a\ (u\cap X_b\in b).
\tag{ST1}
$$

可把支撑增大到包含 ω，并与要求 ω⊆u 的 club 取交；这给出稠密的规范条件族。
因此这里使用至多可数点与通常使用可数无限点的 Q_{<ζ} 等价。
下文默认采用这份规范族。

**投影。** 若 X⊆Y，平稳 S⊆I_X 的提升
S↑Y＝{u∈I_Y:u∩X∈S} 平稳；平稳 T⊆I_Y 的迹 {u∩X:u∈T} 也平稳。
为证前者，给定 Y 上的有限元运算 F，对每个有限 v⊆X 枚举 Hull_F(v)∩X，
把所有枚举值作为 X 上的可数族有限元运算。取 S 中对它们闭合的 z，
则 Hull_F(z)∩X＝z，而 Hull_F(z) 是 Y 上所需的可数闭点。
后者把 X 上的运算延长到 Y 即得。

故 a、b 相容当且仅当它们在 X_a∪X_b 上的共同提升交集平稳；
平稳时该交集是实际共同加强。任意给定集合 X∈Vζ 都可加入支撑。

**正规性。** 若 S⊆I_X 平稳，f∶S→X 且 f(u)∈u，则某个纤维 f⁻¹{x} 平稳。
否则为每个 x 选一个避开该纤维的 club 运算族 F_x。
用运算 (x,\bar u)↦F_x(\bar u) 同时封闭；一个这样的 S 中点 u，
以 x＝f(u) 代入，便同时属于被要求避开的纤维和它的避开 club，矛盾。
这里的全部选择由集合 X 索引。

泛型 G 给每个地面支撑 X∈Vζ 一个实际 V-超滤子

$$
U_X=\{S\in\mathcal P(I_X)^V:S\in G\}.
\tag{ST2}
$$

非平稳 S 不算条件，因而不在 U_X 中。
对任意地面 S⊆I_X，把一个条件提升到含 X 的支撑后按 S 分成两半，
至少一半平稳；这证明判定 S 或其补的条件稠密，故 U_X 是超滤子。
所有 club 都属于 U_X；特别地它精细。
若 X⊆Y，提升的定义及同一稠密判定给出

$$
S\in U_X\iff\{u\in I_Y:u\cap X\in S\}\in U_Y.
\tag{ST3}
$$

正规性同样是实际泛型性质：对于任一地面回归函数，在任何相关条件以下，
前述平稳纤维论证给出把它判为一个常值的加强。这些加强构成稠密集，G 会命中它。
不把每个 U_X 误称为对扩张中任意可数列都完备；这一点尚未得到。

## 2 原始泛型商与所需的有界捕获

先不塌缩。代表为地面函数 f∶I_X→V，其中 X∈Vζ。
凡先在一个条件上定义的函数，都在该支撑的其他点补一个默认值，成为这种全域函数。
对两个代表升到 Y＝X∪X′，以 U_Y 判定逐点相等或成员关系；例如

$$
[f]_X\ E_G\ [g]_{X'}\iff
\{u\in I_Y:f(u\cap X)\in g(u\cap X')\}\in U_Y.
\tag{ST4}
$$

(ST3) 保证定义与继续增大支撑无关。按等号取商，必要时以最小秩代表作 Scott 编码。
Łoś 定理对公式归纳证明：布尔步骤用超滤性；存在步骤在地面为每个输入选择
最低秩的非空见证集合，再用集合选择取一个函数。故常值代表给出
J∶V→Ult(V,G)，且原始商满足 ZFC。

该关系集合式。固定 [f]_X，令 B 为 f 的全部值的传递闭包之并再加默认值。
每个属于 [f]_X 的代表都可在一个大集上改成值域落于 B 的函数。
地面全部支撑属于集合 Vζ，所以这些有界值域函数共同组成一个地面集合。
其扩张中的商覆盖 [f]_X 的全部成员。因此良基性一旦证明，就能作传递塌缩。

原始商的 ω 已经标准。任何代表 [f]_X∈J(ω)，可在大集上令 f 值于 ω；
在要求 ω⊆u 的 club 上它是回归函数，正规性使它模 U_X 等于一个常值自然数。
故 J(ω) 的成员恰为 J(n)，n<ω，且这些有限序数由有限归纳固定。

称一个可数 Z **捕获** D⊆Q_{<κ}，如果存在 d∈D∩Z，使 Z∩X_d∈d。
我们将从 ζ 的 Woodin 性证明以下实际输出，而非假设它：

> 给定 a∈Q_{<ζ} 及地面可数列 ⟨D_n:n<ω⟩，各 D_n 在 Q_{<ζ} 中 predense，
> 存在不可达 κ<ζ、a∈Vκ，以及平稳 c⊆I_{Vκ+1}，使 c≤a，
> 且每个 Z∈c 都捕获每个 D_n∩Vκ。

这是下文唯一使用的反链支撑结论，记为 **(捕获)**。
特别地，不能只说每个泛型滤子逐一命中 D_n：还必须给这些命中一个共同的有界支撑。

## 3 从 Woodin 性产生半适当反射

### 实际短 extender 的选择

固定 a 与 ⟨D_n⟩。对不可达 β<ζ，令 A_{βn} 是下节定义的 D_n∩Vβ 的坏壳集合。
若它平稳，则 A_{βn} 是 Q_{<ζ} 的一个条件；D_n 的 predense 性给出与它相容的 d∈D_n。
对全部 (β,n) 选择这样的 d，并选函数 f∶ζ→ζ，使 f(0)>rank(a)+ω，
且 f(β)>β+ω，并把这些所选 d 的秩及有限余量界在 f(β) 以下。
ζ 的正则性保证每个 β 处的可数上确界仍小于 ζ。

把 f 的图及关系 {(n,d):d∈D_n} 用有限标签并为一个谓词 A⊆Vζ。
使用 Woodin 的 A-strong 定义，取一个固定临界点 κ<ζ，具有任意 ζ 以下的 A-强见证。
先说明 $f[\kappa]\subseteq\kappa$。若 α<κ 而 f(α)≥κ，取强度超过 f(α)+ω 的同临界点见证 i。
谓词一致与 α 被固定给 i(f)(α)＝f(α)，而 i(f)(α)＝i(f(α))≥i(κ)>f(α)，矛盾。
此处 i(f) 指 f 的图在扩充语言中的谓词解释；f 的整图不必属于局部源 Vζ。
故 κ>rank(a)。这些真实强见证限制到 κ 的幂集，给出 κ 上的非主 κ-完备正规测度，
所以 κ 不可达。

现在在 f(κ)+ω 以上选 θ<ζ，使 θ 是 ℶ 不动点且 cf(θ)>ω。
具体从 θ₀>f(κ)+ω 出发，取长度 ω₁ 的严格连续链，后继步规定
θ_{ξ+1}＝ℶ_{θξ+1}，极限步取上确界，最后令 θ＝sup_{ξ<ω₁}θξ。
该后继式严格增加；由 ℶ 的连续性，ℶθ＝θ。
任何可数列链中指标都在 ω₁ 中有界，故 cf(θ)＝ω₁。
ζ 的不可达性及正则性保证每步和最终上确界仍小于 ζ。
取超过 θ+ω 的 A-强见证，并按其有限种子导出长度 θ 的短 extender E。
项目的 `Cardinals/WoodinExtender.lean` 中 `woodin_short_l` 正是从同一强见证构造
全部分量并证明其可数纤维完备性；这里不另设一个 E 存在条件。

这个 E 也作用于全 V。若全超幂中有下降链，选择其有限支撑代表；
E 的可数纤维给出同时满足所有相邻成员关系真值集的一条纤维，
在 V 中得到真实的成员下降链，矛盾。记实际传递目标为 N，嵌入为 j∶V→N。

还须核对强度与谓词，而不是仅调用一个良基商。
导出 extender 的局部因子固定每个小于 θ 的序数。
对 β<θ，原强目标中 2^β<θ，故因子也固定其幂集的枚举长度；
把枚举逐项拉回，得到两目标相同的 𝒫(β)。
θ 是 ℶ 不动点，所以 Vθ 中每个传递闭包都能由小于 θ 的序数上的关系编码；
Mostowski 塌缩给 Vθ⊆N。
这些低秩代表的函数可取值于 Vκ，故都已在原 Vζ 源中；
全 V 超幂与局部商的求值相同，谓词成员关系也由同一个真值集计算。
因此全部指定谓词在 V_{f(κ)+ω} 上保留。

N 对外部 ω 序列闭合也有直接构造。
若 z_n＝j(g_n)(s_n)，则有限支撑列 ⟨s_n:n<ω⟩∈Vθ⊆N，因为 cf(θ)>ω。
把地面函数列打包为 g，再由 j(g) 与这条支撑列逐项求值，就得到 ⟨z_n:n<ω⟩∈N。
这里只需 ω 闭性，不需要目标对 κ 序列闭合。

我们已实际得到

$$
\begin{gathered}
\mathop{\mathrm{crit}}\nolimits(j)=\kappa,\quad j(\kappa)>f(\kappa)+\omega,
\quad V_{f(\kappa)+\omega}\subseteq N,\quad{}^\omega N\subseteq N,\\
j(f)(\kappa)=f(\kappa),\quad
j(D_n)\cap V_{f(\kappa)}=D_n\cap V_{f(\kappa)}\quad(n<\omega).
\end{gathered}
\tag{ST5}
$$

这使用 Woodin 定义中的局部 A-强性及实际短 extender；不是超紧致性假设。
下文的大环境取足够大的 Hχ，因此连辅助嵌入的 j(ζ)＝ζ 也不作为所需条件。
也没有误把 `DerivedLimit.lean` 的良基极限证书本身当作已经包含秩覆盖和谓词强性。

### 坏壳反证

对 D⊆Q_{<κ}，令 spκ(D) 为如下可数 Z≺Vκ+1 的集合：κ、D∈Z，
且存在可数 Y≺Vκ+1，使 Z⊆Y、Y 捕获 D，并满足

$$
Y\cap V_{\beta_Z}=Z\cap V_\kappa,
\qquad
\beta_Z=\sup\{\mathop{\mathrm{rank}}\nolimits(z)+1:z\in Z\cap V_\kappa\}<\kappa.
\tag{ST6}
$$

这是对 Z∩Vκ 的端延伸，允许在 β_Z 以上增加对象。
称 D 半适当，如果 spκ(D) 包含 I_{Vκ+1} 的一个 club。
其坏壳 A_{κn} 定义为包含 κ、D_n∩Vκ 的可数初等壳中不属于 spκ(D_n∩Vκ) 的点。
若半适当性失败，这个相对于固定 club 的补集平稳。

反设某个 D_n∩Vκ 失败，置 A₀＝A_{κn}。
sp、坏壳及其平稳性都在 V 与 N 中相同：其全部候选壳、端延伸见证、
有限元 club 函数及结构满足关系都属于 V_{κ+ω}⊆N；D_n 的相关限制也相同。
在 N 中应用 j(f) 的定义，得到 b∈j(D_n)∩V_{f(κ)}，与 A₀ 相容。
由 (ST5)，b∈D_n；这个低秩相容性的全部 club 检验也在 V_{f(κ)+ω} 中，
所以 A₀、b 在 V 中确实相容。

取足够大的 Hχ，并由这个相容性及投影定理选可数 X≺Hχ，满足

$$
Z=X\cap V_{\kappa+1}\in A_0,
\qquad X\cap X_b\in b.
\tag{ST7}
$$

同时使 X 含 A₀、b、j↾Vκ+1、j(Vκ+1) 及一个 N 中对 j(Vκ+1) 的 Skolem 函数族。
这些全是实际集合；完整 D_n 通常不属于 Vζ，所以这里使用足够大的 Hχ，
不未经核对写成 X≺Vζ。

因 |Z|＝ω<κ，$j(Z)=j[Z]$；因 j↾Vκ+1∈X，$j[Z]\subseteq X$。
在 N 中取上述 Skolem 函数族下的壳

$$
Y=\mathop{\mathrm{Hull}}\nolimits^{j(V_{\kappa+1})}
       \bigl(j[Z]\cup(X\cap X_b)\cup\{A_0,b\}\bigr).
\tag{ST8}
$$

生成点都是 N 的元素；其外部可数列由 N 的 ω 闭性成为 N 的元素，
所以 Y∈N 且在 N 中可数。所有生成点都在 X，Skolem 函数族也在 X，故 Y⊆X。
此外 $j[Z]\subseteq Y$，Y≺j(Vκ+1)，且 b∈Y。

由于 κ 是临界点，j(Z)∩V_{j(κ)}^N＝Z∩Vκ。
其秩界仍是 β_Z<κ。由 Y⊆X 及 $j[Z]\subseteq Y$ 得
Y∩V_{β_Z}＝Z∩Vκ，所以 Y 是 N 中要求的端延伸。
而 (ST8) 保留 X∩X_b 的全部点，加上 Y⊆X，给
Y∩X_b＝X∩X_b∈b。
又因 rank(b)<f(κ)<j(κ)，
b∈j(D_n)∩V_{j(κ)}^N＝j(D_n∩Vκ)。
因此 Y 在 N 中见证 j(Z)∈j(spκ(D_n∩Vκ))。
这与 Z∈A₀，即 j(Z)∈j(A₀)，矛盾。

故对所有 n，D_n∩Vκ 都半适当。Woodin 到这一实际结论的步骤已经展开。

## 4 同时捕获，得到一个有界条件

为每个 spκ(D_n∩Vκ) 选一个包含于其中的 club 运算族。
先说明怎样把小壳的端延伸抬到包含这些运算族的大环境。
取正则 χ 足够大，特别有 κ<χ 且 Vκ+1∈Hχ。
设 X≺Hχ 可数，包含 κ 及所有相关参数；Z＝X∩Vκ+1 属于相应 spκ(D)。
取其见证 W≺Vκ+1，显式定义

$$
X'=\{f(w):f\in X,\ \mathop{\mathrm{dom}}\nolimits(f)=V_\kappa,
                         \ w\in W\cap V_\kappa\}.
\tag{ST9}
$$

常值函数给 X⊆X′，恒等函数给 W∩Vκ⊆X′；X′ 仍可数。
为证 X′≺Hχ，把有限多个参数写成 fᵢ(wᵢ)，并用 Vκ 内固定的有限配对把各 wᵢ 编成 w∈W∩Vκ。
给定一个存在公式，对 Vκ 的每个输入逐点选择 Hχ 中的见证，没有见证时填零。
因为 |Vκ|＝κ<χ 且 χ 正则，这个见证函数的遗传大小仍小于 χ，故函数属于 Hχ。
“存在这样一个见证函数”是 Hχ 内带 fᵢ、Vκ 参数的固定一阶断言；
X 的初等性给出一个实际 g∈X。于是 g(w)∈X′ 提供所需见证，Tarski–Vaught 判据完成初等性。

形式化中先构造两张总坐标图 p₀、p₁∈X，它们在 Kuratowski 配对输入上读取对应坐标，
其余输入填一个已有点；再构造 f∘pᵢ∈X。对 w＝⟨u,v⟩∈W∩Vκ，得到
X[u]∪X[v]⊆X[w]。因此 α↦X[α] 的实际集合编码图在 W∩Vκ 上的值域是定向族，
其并就是 (ST9)。每个单点评价壳已有全部内部公式与赋值下的初等性，
`mh_elementary_union_l` 用内部有限支撑证明并的完整初等性；没有把内部公式码
限制成外部标准有限公式。可数性由这个实际可数集合族的可数并得到。
这也表明此抬升构造不消耗 κ 的不可达性：κ 极限以及 Vκ∈X⊆Hχ 已足够。

再证 X′∩Vκ＝W∩Vκ。若 y＝f(w)∈Vκ，把 f 截成
g(u)＝f(u)（值在 Vκ 时），其余输入填零。它从 f、Vκ 唯一定义，故 g∈X；
其图是 Vκ 的子集，所以 g∈Vκ+1，进而 g∈X∩Vκ+1⊆W。
W 对函数求值的初等性给 y＝g(w)∈W∩Vκ。逆包含已由恒等函数证明。
于是 X′ 仍端延伸 X 的旧低秩部分，且捕获 D 的条件及其支撑迹均保留。

现在给定 I_{Vκ+1} 上任意 club 运算 F，取初始可数 X₀≺Hχ，包含 F、a、κ、
⟨D_n⟩ 及全部半适当 club 运算，并使 X₀∩X_a∈a。
投影定理保证这样的 X₀ 存在。
逐 n 应用 spκ(D_n∩Vκ) 和 (ST9)，构造 X_n⊆X_{n+1}，
使 X_{n+1} 捕获 D_n∩Vκ，并端延伸 X_n∩Vκ。
每个捕获条件 d∈X_{n+1}∩Vκ 的支撑秩低于 β_{X_{n+1}}，
故其支撑迹在全部后来阶段保持；a 的支撑迹同样保持。

取 Xω＝⋃_nX_n。则 Z＝Xω∩Vκ+1 可数、初等、对 F 闭合，
且 Z∩X_a∈a，并捕获每个 D_n∩Vκ。
因此全部这样的 Z 组成平稳集合 c⊆I_{Vκ+1}，c≤a。
c 的秩小于 κ+ω<ζ，所以它是实际塔条件。至此 **(捕获)** 已从 Woodin 性证明。

若 D_n 是极大反链 A_n，所得 c 还满足

$$
\{b\in A_n:b\parallel c\}\subseteq A_n\cap V_\kappa.
\tag{ST10}
$$

事实上在一个 c 与 b 的共同加强上，给每个点选择其捕获的 A_n∩Vκ 成员。
这是回归函数；正规性把它压成常值 d，于是 d 与 b 相容。反链性给 d＝b。
所以同一个 κ 界住可数列反链中所有与 c 相容的成员；其数目小于 ζ。
这直接处理了反链的支撑界，没有预设 ζ-链条件或预饱和。

## 5 先证原始泛型超幂良基

给定一个名字 τ，某条件强迫它代表原始超幂的元素，则决定一个地面代表的加强稠密。
可把该代表的支撑加入条件，再通过坐标投影改写为条件自身支撑上的函数。
若只在某条件下定义名字，在一个与该条件相容或不相容的极大反链上用默认常值补全即可。
涉及的名字、条件与代表都由一个地面集合索引，不使用类选择。

现反设 a 强迫原始商中有一条序数严格下降的 ω 链 ⟨τ_n:n<ω⟩。
对每个 n，取 predense D_n，使每个 b∈D_n 决定一个地面函数
f_n^b∶I_{X_b}→Ord 代表 τ_n。名字的秩界及替换使全部所选代表组成实际集合。
用 **(捕获)** 取 c≤a，其每个 Z 都捕获每个 D_n∩Vκ。
在 V 中固定一个选择函数 h_n，使

$$
h_n(Z)\in D_n\cap V_\kappa\cap Z,
\qquad Z\cap X_{h_n(Z)}\in h_n(Z).
\tag{ST11}
$$

定义真实地面函数

$$
g(Z)=\langle f_n^{h_n(Z)}(Z\cap X_{h_n(Z)}):n<\omega\rangle.
\tag{ST12}
$$

c 强迫 [g] 的第 n 项就是 τ_n。验证只需任取 d≤c，把 h_n(Z∩X_c)
作为 d 上的回归函数；正规性给一个平稳加强，使它恒等于 b。
该加强同时在 b 以下，因为相应支撑迹属于 b；故它按 f_n^b 判定 τ_n，
也按同一个函数判定 [g] 的第 n 项。这样的加强在 c 以下稠密，故所述等式被 c 强迫。

原始商的 ω 标准，所以 [g] 在这个 ZFC 模型内部是一条真正长度 ω 的序数下降列，
矛盾。任意成员下降链通过模型的秩函数给序数下降链，因此原始成员关系良基。
结合第 2 节的集合式性质，得到实际传递塌缩

$$
J:V\longrightarrow M\subseteq V[G].
\tag{ST13}
$$

M 包含全部真实序数：J(α)≥α，且 M 传递。
证明中没有先假定 M 良基，再从 M 的闭合性倒推良基性。

## 6 直接表示所有新实数及所有地面小种子

设 \dot r 是实数名。对每个 n，令 D_n 为决定 \dot r(n) 的条件组成的稠密集。
在任意 a 以下取 **(捕获)** 给出的 c，并按 (ST11) 选 h_n。
令 g(Z)(n) 为 h_n(Z) 所强迫的 \dot r(n) 值。
这是一个实际地面函数 c→ω^ω。与第 5 节完全相同的常值加强计算给
c⊩[g]＝\dot r。这样的 c 在塔中稠密，故每个 G 都命中它们。
塌缩固定自然数，所以

$$
\mathbb R^{V[G]}\subseteq M,
\qquad \mathbb R^M=\mathbb R^{V[G]}.
\tag{ST14}
$$

这一段只表示实数名；不用先建立对任意目标元素列的闭合定理。

最后固定 X∈Vζ。对支撑含 X 的点 u，令 id_X(u)＝u∩X。
精细性给每个 J(x)，x∈X，都属于 [id_X]；反过来，若一个代表属于 [id_X]，
它在大集上取值于 u∩X，正规性把它压成某个常值 x∈X。
故

$$
[\mathop{\mathrm{id}}\nolimits_X]=J[X]\in M.
\tag{ST15}
$$

若 a⊆I_X 是任意地面平稳条件，Łoś 与 (ST15) 给

$$
a\in G\iff J[X]\in J(a).
\tag{ST16}
$$

M 还认为 $J[X]$ 可数，因为原函数的每个值 u∩X 都可数。
若需要 X 本身及 J↾X，先对包含 X 的传递地面集合 Y∈Vζ 用 (ST15)；
$J[Y]$ 的真实成员结构与 Y 同构，在 M 中塌缩它，得到 Y 及逆塌缩 J↾Y。
限制后即得 X、J↾X∈M。因此这一种子足以处理树生产中的 $J[M_0]\in J(a)$，
其中 M₀∈Vζ 是实际的小传递模型。

### 塔高成为扩张的 ω₁，名字有界读取

对任意 α<ζ，(ST15) 给 $J[\alpha]$∈M，且 M 认为它可数；
上述限制嵌入 J↾α∈M 是 α 到 $J[\alpha]$ 的双射。
因此 M 及 V[G] 都认为每个 α<ζ 可数。

反设 a 强迫某个 ω 序列 \dot f 共尾于 ζ。
先沿 a 及与 a 不相容的一个极大反链，用零补全条件外的名字。
逐 n 取决定 \dot f(n) 的地面极大反链 A_n，并以 (ST10) 取得 c≤a 和 κ<ζ，
使所有与 c 相容的 A_n 成员都在 Vκ 中。
记 b∈A_n 所决定的值为 β_{n,b}<ζ。集合

$$
B=\{\beta_{n,b}:n<\omega,\ b\in A_n\cap V_\kappa\}
\tag{ST17}
$$

在地面大小至多 κ<ζ，故由 ζ 的地面正则性，sup{β＋1:β∈B}<ζ。
任何含 c 的泛型都命中每个 A_n，其所命中的条件与 c 相容，因而属于 Vκ；
所以 c 强迫整列 \dot f 的值域包含于 B，与共尾性矛盾。
ζ 因此在 V[G] 中不可数，而它以下的每个序数都可数，得到

$$
\zeta=\omega_1^{V[G]}=\omega_1^M=J(\omega_1^V).
\tag{ST18}
$$

其中 M 的等式也直接来自“所有 α<ζ 在 M 中可数”及外部 ζ 不可数，
不需要另外假设 M 对外部 ω 序列闭合。

形式化中，`ct_seed_collapse_l` 将实际支撑种子上的单射沿逆坍塌复合，得到塔目标中的实际可数副本，
并识别其坍塌值为原扩张中的检查序数。若原扩张中有 ζ 到 ω 的单射，其逆图在像外补常值，
得到 ω 到 ζ 的满射。用 `ct_named_bounded_l` 将这张图的全部值压进同一个地面 Vβ，
其中 β<ζ。满射必须取到 β，违反 Vβ 的序数高度。`ct_height_l` 由此识别出两边的
Hartogs(ω)，再用原塔的初等性识别地面 Hartogs(ω) 的像。
实数 sharp 的运输另用 `ct_rank_height_bound_l`。若 $\delta<\theta<\alpha$ 且 $|V_\theta|<\alpha$，
塔像 $J(\mu)$ 对每个 $\mu<\theta$ 都落在正则检查高度 $\check{\alpha}$ 以下。
这让地面 sharp 关于正则高度的短层证书在同一 $\check{\alpha}$ 处读取。

同一论证给实数名的有界反链读取。固定 \dot r，逐位取决定其值的极大反链 A_n。
满足 (ST10) 的条件 c 在塔中稠密，所以给定 G 可取 c∈G 及对应 κ<ζ。
令 D＝⋃_n(A_n∩Vκ)，并在地面记录每个条件所决定的自然数值。
G 在每个 A_n 上命中的成员均在 D，故这张固定表与集合 G∩D 唯一恢复 \dot r_G。
这里 D 是一个有界的实际集合；没有断言 G∩Q_{<κ} 已经命中全部地面稠密集。

## 7 交付范围与现有设施

本稿对单一 Woodin ζ 的实际 Q_{<ζ} 交付 (ST13)—(ST16)：
原始泛型超幂良基、目标包含扩张的全部实数、地面 Vζ 中集合的像种子内部存在，
以及条件被泛型选中与种子成员关系等价。
(ST18) 还给 ζ＝ω₁^{V[G]} 及上述名字的有界反链读取，供相容塌缩直接使用。
总前提中的上方可测基数未在此使用，也未把 δ 本身当作 Woodin。

仓库已有 `CountableClub.lean`、`FinitaryClub.lean`、`Filter/Projection.lean`、
`Filter/SourceUltrafilter.lean` 以及 `Forcing/Stage/AntichainDense.lean` 等基础设施；
本稿并未找到已经实现的完整平稳塔层。
实际 Woodin 局部见证与短 extender 的导出已有 `Cardinals/WoodinInitial.lean`、
`Cardinals/WoodinExtender.lean`；本稿额外展开了所需秩覆盖、谓词保留、坏壳反射及有界捕获。
这不是声称新的塔接口已经形式化或通过编译。

本稿不推出当 ω 个 Woodin 的上确界等于 δ 时，任意更高全塔的整个超幂也良基；
那是 [R♯ 绝对性比较](PMAX_SHARP_ABSOLUTENESS.md) 的另一项实际目标。
本稿也不自行推出不同小泛型扩张之间 R♯ 真值相同。
它仅关闭 [LR 第 5.4 节](PMAX_LR_REPRESENTATION.md) 中明确要求的单塔入口，
不把整个任意 A 的表示或 Pmax 最大性宣布完成。

## 文献

- [Larson，Six lectures on the stationary tower](https://paulblarson.github.io/toronto_tower.pdf)，
  2012，投影与正规性在 §1；反射与捕获的原始路线在 §3.5、3.8、3.10、3.13。
- [Larson，Notes on getting presaturation from collapsing a Woodin cardinal](https://paulblarson.github.io/toronto_presat.pdf)，
  2012，§5.17—5.19 给出短 extender 的低秩比较及所需 Woodin 见证。
- [Fuchs，Generic embeddings associated to an indestructibly weakly compact cardinal](https://www.math.csi.cuny.edu/~fuchs/IndestructibleWeakCompactness.pdf)，
  §4.4、4.6 说明同一捕获计算的用途；本稿未采用该文更强的大基数前提。
