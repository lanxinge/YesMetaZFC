# Dodd–Jensen 核心模型与覆盖

[内模型导览](../README.md) · [谓词 Jensen 层](../Jensen/README.md) · [覆盖证明的纸面路线](../../../../markdown/DJ_COVERING.md)

先选结论，再从相应文件回查构造。下列入口使用命名空间 `YesMetaZFC.SetTheory.InnerModel`。只需序数集覆盖时可直接导入

```lean
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringTheorem
```

## 核心模型与假设

[CoreSlice](CoreSlice.lean) 的 `Dj_slice_d` 把有界秩内的鼠模型收成一个参数。`Dj_core_d` 要求对象属于某个这种切片生成的构造类。下文的 $K$ 是 [CoreUniverse](CoreUniverse.lean) 使用的 `dj_core_model_l`。

| 所需结论 | 声明与前提 |
| --- | --- |
| $K\models\mathrm{ZFC}$ | 给定 ZFC 背景及其内部 $\omega$，使用 [`dj_core_zfc_l`](CoreUniverse.lean)。 |
| $K\models\mathrm{ZFC}+\mathrm{GCH}$ | [`dj_core_zfc_gch_l`](CoreGCH.lean) 还使用 `¬ Im_measurable_d Z`。其中 `Z` 是背景的 ZF 证书，见[含可测基数的内模型](../MeasurableClass.lean)。这一条件量化内模型，单说背景没有可测基数不够。 |
| 序数集覆盖 | 在 ZFC 与同一无内模型假设下，给定不可数基数 $\mu$、序数 $a$、$X\subseteq a$ 和背景中的 $X\hookrightarrow\mu$，[`dj_cover_l`](CoveringTheorem.lean) 给出 $Y\in K$、$X\subseteq Y$ 及背景中的 $Y\hookrightarrow\mu$。结论的准确读法见 [`Dj_cover_d`](Covering.lean)。 |
| 单个 $K$ 集合内的子集 | [`Dj_core_d.cover_l`](CoveringTheorem.lean) 对 $X\subseteq Y_0\in K$ 做相同的覆盖，$X$ 本身可以在 $K$ 外。 |
| 奇异基数处的后继 | [`dj_singular_successor_l`](CoveringSuccessor.lean) 把背景中奇异基数 $a$ 的 Hartogs 数 $t$ 识别为 $K$ 中同一个 $a$ 的 Hartogs 数。仍需上述无内模型假设。 |

## 从覆盖结论回查证明

1. [Covering](Covering.lean) 固定覆盖失败的见证和最小反例。正则情形的终点是 [CoveringRegular](CoveringRegular.lean) 中的 `Dj_failure_d.impossible_l` 和 `dj_regular_cover_l`。
2. [CoveringTheorem](CoveringTheorem.lean) 先用 `Dj_core_d.number_l` 在 $K$ 内编号，再调用正则情形。奇异情形沿短共尾列拆开 $X$，用 [CoveringPieces](CoveringPieces.lean) 处理分块，[CoveringFamily](CoveringFamily.lean) 控制小族与各成员的大小。最后只对合格的候选取并，无需把外部选取的覆盖序列当作 $K$ 的元素。
3. 检查反例的提升步骤时，按 [CoverCutoff](CoverCutoff.lean)、[CoverPredicateCollapse](CoverPredicateCollapse.lean)、[CoverMissingExtension](CoverMissingExtension.lean) 和 [CoverLongObstruction](CoverLongObstruction.lean) 分别查截止点、谓词坍塌、遗漏的关系与长扩张障碍。纸面细节见[固定谓词](../../../../markdown/DJ_PREDICATE_LIFT.md)和[向上延拓](../../../../markdown/DJ_UPWARD_MAPPING.md)。

## 从单测度结构向上构造

| 层次 | 如何定位 |
| --- | --- |
| 单测度层与迭代 | [MeasureLevel](MeasureLevel.lean) 的 `Dj_stage_d` 固定结构。[MeasureHistory](MeasureHistory.lean) 给出一段迭代历史，[MeasureHistoryRecursion](MeasureHistoryRecursion.lean) 处理递归或首次不良基商。`Dj_iterable_d` 要求每个内部序数长度都有历史。 |
| 复制与传递 | [MeasureIterableCopy](MeasureIterableCopy.lean) 讨论可迭代性的向下传递。[MeasureRegularity](MeasureRegularity.lean) 处理临界点，[MeasureShiftBasis](MeasureShiftBasis.lean) 和 [LowerCode](LowerCode.lean) 处理移位与低序数原像。参阅[移位表](../../../../markdown/DJ_SHIFT_TABLE.md)。 |
| 鼠模型的比较 | [MouseConstruct](MouseConstruct.lean) 从比较迭代的目标层恢复原结构。[MouseMinimal](MouseMinimal.lean) 和 [MouseWellOrder](MouseWellOrder.lean) 分别给出规范比较值及集合上的良序。普通提升与活动提升见[普通分支](../../../../markdown/DJ_MOUSE_ORDINARY.md)、[活动分支](../../../../markdown/DJ_MOUSE_ACTIVE.md)。 |
| 有限项与扩张 | [TowerRows](TowerRows.lean)、[ExtenderTerms](ExtenderTerms.lean)、[ExtenderLos](ExtenderLos.lean)、[ExtenderShift](ExtenderShift.lean) 依次处理行、代表项、有界 Łoś 和移位。对应[有限项图](../../../../markdown/DJ_EM_DIAGRAM.md)与[首次遗漏](../../../../markdown/DJ_MOUSE_LIFT.md)。 |
| 截止点与蓝图 | [LowerPowersComplete](LowerPowersComplete.lean) 读回完整测度迹，[CriticalBlueprint](CriticalBlueprint.lean) 的 `Dj_cutoff_d.alternative_l` 保留迭代和含可测基数内模型的分支。另见[奇异列表](../../../../markdown/DJ_SINGULAR_LISTS.md)。 |

## 区分几个模型载体

[CoreModel](CoreModel.lean) 与 [CorePower](CorePower.lean) 讨论生成鼠模型的并类 [`dj_model_l`](CoreSeedChoice.lean)。`dj_model_zfc_iff_powers_l` 用无界多个序数处存在内部幂集来刻画其 ZFC 模型性。[LowerModel](LowerModel.lean) 讨论 `dj_lower_model_l`，`dj_lower_zfc_or_tail_l` 保留稳定迭代尾段这一选择。两处结论的载体和前提均须与 `dj_core_model_l` 分开核对。
