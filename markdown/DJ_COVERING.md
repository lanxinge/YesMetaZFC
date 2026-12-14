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
