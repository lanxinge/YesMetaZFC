# 泛 Baire 谓词与 $L(A,\mathbb R)$ 的决定性

[主定理](LRealPlus.lean) 在仓库的纯隶属语言中证明

$$
 \mathrm{ZFC} + \text{一列严格递增的 }\omega\text{ 个 Woodin 基数及其上一个可测基数}
 \ \vdash\ \forall A\,\bigl(A\in\Gamma^\infty\to L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}\bigr).
$$

证明沿[第二条路线](../../../../markdown/LAR_AD_PLUS_BASIS.md)。对假想的反例集合及其补集各建一张半尺度表，然后在同一个较大的 AD 模型中为该集合取得所需的码和策略。在相对模型中，固定实参数后用最小序数码确定后继。只需把有限的实参数历史编码为实数，就能用实数依赖选择恢复完整 DC。整个推导沿用 [LReal](LReal.lean) 的 `ZFCWoodinMeasurable`。

## 调用入口

| 声明 | 用途 |
| --- | --- |
| `wd_ub_lar_ad_plus_dc_d` | 给出 `Definitional.Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad_plus_dc` |
| [`ub_lar_ad_plus_dc_axiom_sat_l`](LarPlus.lean) | 将结论展开为对全部内部 `Gamma_infty_d` 谓词的断言，分别读出 AD⁺ 与完整 DC |
| `wd_gamma_lar_ad_plus_dc_l` | 由 `Gamma_infty_d hZF A` 得到 `lar_model_l hZF A` 满足 `Axioms.ad_plus_dc`，可用 `ad_plus_dc_axiom_sat_l` 分开读取两项 |
| `wd_ub_lar_ad_plus_dc_l` | 已给出柱拓扑和 `Ub_top_d` 见证时使用 |
| `wd_tc_lar_ad_plus_dc_l`、`wd_tc_lar_ad_plus_dc_d` | 逐坐标双树版本。后一条将大基数、实数域与树条件一并置于前件，在 ZFC 中推导闭句 |
| [`wd_tc_eventual_l`](CollapseMonotonicity.lean) | 对固定递增 Woodin 列，取与实数集无关的下标 $m$。每个 $n\ge m$ 的单项检验等价于整列检验。这里无需上方可测基数 |
| [`wd_bounded_lar_ad_plus_dc_l`、`wd_bounded_lar_ad_plus_dc_d`](BoundedPlus.lean) | 在原大基数前提下，先固定一个 Woodin 坐标 $\delta$，再对所有通过该坐标检验的 $A$ 推出 $L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$ |
| `wd_lr_ad_plus_dc_l`、`wd_lr_ad_plus_dc_d` | 空谓词对应的 $L(\mathbb R)$ 模型真值和对象推导 |
| [`ub_lar_ad_plus_iff_dc_d`](LarPlus.lean) | 在 ZF 中推导原泛 Baire 闭句与联合闭句的等价 |
| `wd_ub_lar_ad_plus_d` | 原 AD⁺ 推导，由联合主定理直接复用 |
| `wd_ub_lar_ad_d` | 给出 `Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad` |
| `ZFCWoodinMeasurable.models_iff_l` | 把理论的模型条件展开为 ZFC 与内部大基数见证 |
| `ub_lar_ad_axiom_sat_l` | 把结论闭句展开为对所有内部泛 Baire 集的模型论断言 |
| `wd_gamma_lar_ad_l` | 已知 `Gamma_infty_d hZF A` 时，得到 `lar_model_l hZF A` 满足 `Axioms.ad_axiom` |
| `wd_ub_lar_ad_l` | 已给实数族、柱拓扑和 `Ub_top_d` 见证时直接调用 |
| `wd_lr_ad_l`、`wd_lr_ad_d` | 取 $A=\varnothing$，分别得到原来 `Axioms.lr_ad` 的模型真值和形式推导 |

模型论定理允许外部非良基的背景模型。$\omega$、实数、有限局面和策略都在模型内部解释。
[泛 Baire 条件](../../Descriptive/UniversallyBaire.lean) 要求对任意内部拓扑空间及其到 $\omega^\omega$ 的连续映射，$A$ 的原像具有 Baire 性质。`ub_open_top_l` 在 ZF 中给出所有开集的实例，连续原像本身就可以用作开集，例外集取空。
[相对种子](../../InnerModel/Relative/LarSeed.lean) 取包含 $A$ 和 $\mathbb R$ 的最小传递集 $S$，再取相对 Jensen 并类 $L(S)$。
[AD 的相对化](../../InnerModel/Relative/PayoffQuerySound.lean) 量化这个并类中的全部收益集与策略。

## AD⁺ 的确切含义

[闭句](../../Descriptive/Game/ADPlus.lean) 使用内部 Baire 空间 $B=\omega^\omega$。[`ad_plus_iff_l`](../../Descriptive/Game/ADPlusCriteria.lean) 在任意 ZF 模型中将闭句等价地展开成以下三项。

- 实数子集上每个处处有后继的关系，从指定点起有一条 $\omega$ 链。
- 每个 $X\subseteq B$ 有一棵以序数有限串为地址的良基布尔树。`Wr_d` 给出序数秩。对每个输入，`Bsem_d` 给出唯一的真值为一的节点集合，其根值刻画 $X$。
- 对每个由 $B$ 满射到的非零序数 $\gamma$ 及连续 $f:\gamma^\omega\to B$，以 $f(x)\in X$ 为先手胜利条件的游戏有获胜策略。策略的定义域是该方全部有限局面。取 $\gamma=\omega$ 和恒等函数即得 `ad_plus_ad_l`。

外层的 `Gamma_infty_d` 留在背景模型中。[`lar_assert_sat_l`](../../InnerModel/Relative/LarAssertion.lean) 把后件解释在相对 Jensen 并类中，故策略、对局、连续函数、满射和码树都在该类内量化。

## 完整 DC 的适用范围

[`Axioms.ad_plus_dc`](../../Descriptive/Game/ADPlus.lean) 是上述 AD⁺ 闭句与 [`Axioms.dc_axiom`](../../Axioms/DependentChoice.lean) 的合取。后者量化任意集合 $X$、起点 $a\in X$ 以及在 $X$ 上处处有后继的关系。它要求模型内有一条从 $a$ 出发的 $\omega$ 链。

| 前提 | 对象语言推导 | 结论 |
| --- | --- | --- |
| ZF | [`lar_dc_internal_d`](../../InnerModel/Relative/LarDC.lean) | 对任意 $A\subseteq\mathbb R$，$L(A,\mathbb R)$ 内的 $\mathrm{DC}_{\mathbb R}$ 与 DC 等价 |
| ZFC | [`lar_dc_d`](../../InnerModel/Relative/LarDC.lean) | 对任意 $A\subseteq\mathbb R$，$L(A,\mathbb R)\models\mathrm{DC}$ |
| ZF | [`dcr_iff_lar_dc_d`](../../InnerModel/Relative/LarDCExact.lean) | 背景的 $\mathrm{DC}_{\mathbb R}$ 等价于对所有实数集 $A$ 同时有 $L(A,\mathbb R)\models\mathrm{DC}$ |

第一行在每个相对模型内比较两条选择原则，第三行则在背景中量化所有参数。证明和逆向所用的关系编码见[专题第 6.2 节](../../../../markdown/LAR_AD_PLUS.md#62-完整-dc-的精确背景条件)。

## 第二条路线的 Lean 证明

| 步骤 | 可复用的定理与作用 |
| --- | --- |
| 下传和有限片段 | [`Adp_set_d.pull_l`](../../../Model/SetTheory/Images/ADPlus.lean) 对给定集合下传码树与胜策。[`bx_finite_l`](../../../Model/SetTheory/Images/FiniteADPlus.lean) 抽出统一的有限 ZF 片段，再在反例模型内作有限反射。 |
| 双向查询 | [`nm_basis_l`](DualTrees.lean) 选取带证书的反例和共同覆盖树，保留上方可测基数以下的支撑界。[`nm_scale_obstruction_l`](ScaleObstruction.lean) 将反证目标化为在合适的上方模型中同时找到正负两张表。 |
| 稳定化 | [`tc_stable_l`](Stabilization.lean) 在已有一项 Woodin 坐标检验时只需再通过一项固定检验。比较博弈给出两种递缩应答，[`Mm_system_d.solve_l`](../../Descriptive/Game/Contraction.lean) 解出递缩方程，[`tc_no_flip_l`](NoFlip.lean) 用同一稠密表下的两个滤子排除逐位翻转集。 |
| 比较表的树 | [`Tc_low_d.absorb_l`](MeasuredTrees.lean) 从查询树取得可数测度池。[`ct_scale_fixed_l`](../../Stationary/SingleTowerWords.lean) 固定共同不可达字母表上的 Martin–Solovay 树。[`mq_signed_l`](../../Stationary/ComparisonBranches.lean) 用任意封闭查询共用的投影分支解码和名字覆盖生成正负树。 |
| 同一上方模型 | [`Tc_low_d.coded_scales_l`](StableComparisons.lean) 把两张表分别编码为通过全部检验的实数集。[`Tc_low_d.upper_l`](RecoverComparisons.lean) 把它们和 $A$ 合并成单个参数 $F$，再在 $L(F,\mathbb R)$ 中恢复原表。普通 AD 由 [`wd_tc_lar_ad_l`](CollapseTest.lean) 给出。 |
| 逐项排除 | [`ss_plus_l`](../../Descriptive/Scale/Semiscale.lean) 从两侧半尺度取得目标集合的无穷 Borel 码和序数游戏胜策。只需对这个集合下传。最后 [`wd_tc_lar_ad_plus_l`](LRealPlus.lean) 消去背景可数性，`wd_ub_lar_ad_plus_d` 由强完备性给出推导。 |
| 恢复 DC | [`lar_choice_l`](../../InnerModel/Relative/LarChoice.lean) 在固定实参数后按最小序数码选后继。由此得到 [ZF 下的闭句等价](LarPlus.lean)。`wd_ub_lar_ad_plus_dc_d` 将等价推导搬到原大基数理论，直接对原 AD⁺ 推导应用双条件消去。 |

`Tc_stage_d` 对给定 $\delta$ 要求正负树在地面给出正确符号且 $\operatorname{Col}(\omega,\delta)$ 迫使覆盖全部实数。`Tc_each_d` 允许每一项有自己的树。该证明直接使用这项条件，未将任意小偏序版本的点类等价或完整派生模型定理作为输入。

[单阶段推论](BoundedPlus.lean) 的量词顺序是
$$
\exists\delta\ \bigl(\operatorname{Woodin}(\delta)\land
  \forall A\subseteq\mathbb R\ [\operatorname{TcStage}(\delta,A)\to L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}]\bigr).
$$
[`Tc_stage_d.down_l`](CollapseMonotonicity.lean) 用积吸收把较小坍缩扩张嵌入大坍缩扩张，再用截面秩反射覆盖。于是较晚的单项检验同时给出 `tc_stable_l` 所需的两项。上方可测基数在从整列检验推出 AD⁺ 时才使用。恢复 DC 沿用同一坐标。

## 原 AD 证明中的谓词返回

1. 对实数名字 $\tau$，记录每个条件迫使成立的有限前缀。在能读出实数的滤子空间上，以 $[p]=\{H\mid p\in H\}$ 为基，读取映射连续。
   [`Ub_top_d.decide_l`](../../Descriptive/FilterReading.lean) 用原像的 Baire 性质把例外集转化为一列稠密要求。每个条件都能加细到一侧，使满足这些要求的滤子读出的实数一致落在 $A$ 中或补集中。
2. 当 $A$ 非空时，[`Ap_name_d`](../../../Model/Forcing/Names/BairePredicate.lean) 收集实数族名字 $r$ 中被加细到正侧的条目。空谓词直接取空名字。固定 $r$ 的自同构也固定这个谓词名字 $\alpha$。
   [乘积上的配对名字](../../../Model/Forcing/Collapse/ProductBaire.lean) 同时记录 $\alpha$ 与 $r$，允许在固定两个参数的情况下应用齐性。
3. 设 $e$ 是返回嵌入，$H$ 是源泛型，$K$ 是 $e[H]$ 的上闭包。对源模型中的稠密集列 $D$ 以及每个内部 $n\in\omega$，取 $p\in H\cap D_n$。由 $e(n)=n$ 得 $e(p)\in K\cap e(D)_n$。同时 $e$ 固定所有内部有限前缀，因此两边读出同一实数。
   [返回滤子的判定](../../../Model/Forcing/Names/BaireReading.lean) 用这些命中性质证明正侧条目只读出 $A$ 中的实数。反向利用源泛型命中两侧判定集，使落在 $A$ 中的实数不可能被判到负侧。
   [`ap_background_image_l`](../../../Model/Forcing/Ground/BaireReturn.lean) 因而得到，若返回后的实数族为 $B^*$，则返回后的谓词恰为 $A\cap B^*$。这里不要求 $K$ 对整个目标模型泛型。

## 原 AD 证明的反证步骤

- [相对收益呈示](../../InnerModel/Relative/PayoffModelMinimum.lean) 固定实数参数后选出最小坏序数码。[单行吸收](../Absorption/LarUpload.lean) 和 [正负查询](QueryTreeTruth.lean) 把传递见证送回同一个谓词和查询点。
- [双树公式](TwinTreeSyntax.lean) 在同一次小坍缩中给出覆盖。[双树胜策秩](TwinTreeRank.lean) 与 [查询的正确性](TwinTreeOutward.lean) 使正树投影与该收益逐点相同，从而排除固定参数的最小坏码。
- [正规测度尾迭代](../Absorption/MeasuredCounterPayoff.lean) 把这个排除句送到高度超过测试壳的末模型。[收益识别](../Absorption/MeasuredPayoffClose.lean) 再用一次谓词返回定理，在同一相对 Jensen 层上恢复原收益。胜策经实数编码传回，和原反例矛盾。
- [强完备性](../../../Model/SetTheory/ProjectCompleteness.lean) 把任意小模型上的结论转为原演绎系统中的推导。此证明直接用滤子空间构造谓词名字，无需假定已有表示 $A$ 的互补树。

## 核验

```powershell
lake --wfail build +YesMetaZFC.SetTheory.LargeCardinal.Determinacy.BoundedPlus
```

```lean
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.BoundedPlus

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.LargeCardinal

#check ZFCWoodinMeasurable.models_iff_l
#check ub_lar_ad_plus_dc_axiom_sat_l
#check ad_plus_dc_axiom_sat_l
#check ad_plus_iff_l
#check wd_gamma_lar_ad_plus_dc_l
#check wd_ub_lar_ad_plus_dc_d
#check lar_dc_internal_d
#check lar_dc_d
#check dcr_iff_lar_dc_d
#check ub_lar_ad_plus_iff_dc_d
#check wd_tc_eventual_l
#check bounded_lar_ad_plus_dc_axiom_sat_l
#print axioms wd_bounded_lar_ad_plus_dc_d
#print axioms wd_ub_lar_ad_plus_dc_d
#print axioms wd_tc_lar_ad_plus_dc_d
#print axioms wd_lr_ad_plus_dc_d
#print axioms dcr_iff_lar_dc_d
```
