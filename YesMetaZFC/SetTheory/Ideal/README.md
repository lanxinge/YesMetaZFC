# 理想、闭无界集和泛型超幂

[主入口](../Ideal.lean) 汇集理想论与平稳性保持的常用结果。下表也列出可独立导入的分支。需要某项结论时，可按文件路径直接导入对应模块，例如 `import YesMetaZFC.SetTheory.Ideal.Nonstationary`。

## 先确定理论前提

- **ZF** 足以处理已给定的闭无界集列。对正则不可数基数 $\kappa$，[ClubIntersection](ClubIntersection.lean) 证明小交与对角交封闭，[Nonstationary](Nonstationary.lean) 的 `ns_is_ideal_l` 证明 $\mathrm{NS}_\kappa$ 是真理想。
- **ZFC** 下，用 `ns_club_choice_l` 为一列非平稳集同时选取避开它们的闭无界集。由此获得 `ns_complete_l`、`ns_normal_l`（Fodor 引理）和 `ns_omega_one_l`。一般陡峭性与泛型超幂内部良基的等价定理也使用 ZFC。
- **外部良基性** 只按各声明读取。例如 [WeakWellFounded](WeakWellFounded.lean) 的 `id_weak_bounded_wf_l` 和 [WeakRank](WeakRank.lean) 的 `id_weak_precipitous_rel_wf_l` 在 KP、分离、幂集和序数枚举条件之外，显式要求 `WellFounded M.mem`。后一个结论给出 Lean 宿主层的良基性。

## 从理想到泛型超幂

| 要查的问题 | 源码与结论 |
| --- | --- |
| 理想的定义、正集和对偶 | [Syntax](Syntax.lean) 定义 `Id_base_d`、`Id_complete_d`、`Id_normal_d` 等。[Dual](Dual.lean) 处理对偶滤子。[FiniteSupport](FiniteSupport.lean) 构造有限支撑扩张，[MemberFull](MemberFull.lean) 比较满成员嵌入下的理想。 |
| 平稳集上的见证 | [Club](Club.lean) 给出闭无界集的有界定义和传输。[StationaryFilter](StationaryFilter.lean) 限制闭无界滤子，[StationaryLimit](StationaryLimit.lean) 处理极限点，[StationaryWitness](StationaryWitness.lean) 在平稳子集上统一退降关系的见证。 |
| 商偏序与陡峭性 | [QuotientOrder](QuotientOrder.lean) 从正集构造偏序并分析极大反链。[Precipitous](Precipitous.lean) 用分割序列和无分支树刻画陡峭性。[PartitionSequence](PartitionSequence.lean) 将稠密要求整理成细化分割列。 |
| 内部良基 | [GenericUltrapower](GenericUltrapower.lean) 先在 ZF 中构造关系超滤，再对每个地面序数界检查有界代表关系。`id_precipitous_iff_ultrapower_wf_l` 比较分割判据与力迫的内部良基句。 |
| 弱背景与外部秩 | [WeakSuccessor](WeakSuccessor.lean) 按给定的枚举确定下降后继和名称。[WeakWellFounded](WeakWellFounded.lean) 与 [WeakRank](WeakRank.lean) 在实际泛型解释中构造序数下降秩。 |
| 同一滤子下比较扩张 | [WeakExtensionCode](WeakExtensionCode.lean)、[WeakExtensionImage](WeakExtensionImage.lean)、[WeakExtensionRange](WeakExtensionRange.lean) 依次给出编码、包含和小扩张的载体。[WeakSubsetImage](WeakSubsetImage.lean) 回收子集，[WeakNS](WeakNS.lean) 识别非平稳理想。 |

## 平稳性和陡峭性的保持

[CountableClubTrace](CountableClubTrace.lean) 给出可数初等子模型的迹。[ProperStationary](ProperStationary.lean) 在 ZFC 下用这些迹证明 proper 力迫和可数闭力迫保持 $\omega_1$ 上的平稳集。首步 proper、尾步 c.c.c. 的情形见 [TwoStepStationary](TwoStepStationary.lean)。

[CCCGenerated](CCCGenerated.lean) 处理生成理想、函数覆盖和预稠密保持。[CCCClub](CCCClub.lean) 从扩张的闭无界集提取地面闭无界子集。[CCCPrecipitous](CCCPrecipitous.lean) 将一般的 `ccc_preserves_precipitous_l` 用到非平稳理想，并给出可测基数上添加 Cohen 实数的应用。

## 闭无界集与相容短列

| 任务 | 阅读顺序 |
| --- | --- |
| 滤子与闭点 | [ClubFilterIntersection](ClubFilterIntersection.lean)、[ClubAgreement](ClubAgreement.lean)、[ClubBinary](ClubBinary.lean)、[ClubClosure](ClubClosure.lean)、[ClubLimits](ClubLimits.lean) |
| 连续列、原像与重编号 | [ClubNondecreasing](ClubNondecreasing.lean)、[ClubNormal](ClubNormal.lean)、[ClubPreimage](ClubPreimage.lean)、[ClubReindex](ClubReindex.lean) |
| 空档和区间分解 | [ClubGaps](ClubGaps.lean)、[ClubBlocks](ClubBlocks.lean)、[ClubCardinals](ClubCardinals.lean)、[ClubMultiples](ClubMultiples.lean)、[ClubWindow](ClubWindow.lean)、[ClubOmegaTail](ClubOmegaTail.lean) |
| 移位与有限支撑 | [ShiftClub](ShiftClub.lean)、[ShiftFixed](ShiftFixed.lean)、[ShiftGaps](ShiftGaps.lean)、[ShiftMinimum](ShiftMinimum.lean) |
| 短列、共尾度与提前出现的初段 | [ClubRowUnion](ClubRowUnion.lean)、[ClubRowCofinality](ClubRowCofinality.lean)、[EarlySegments](EarlySegments.lean)、[CountableSeparation](CountableSeparation.lean) |

[ClubSquareFamily](ClubSquareFamily.lean) 的 `oc_shelah_family_l` 在 ZFC 下从正则基数 $\omega<\delta<\kappa$ 和 $\nu=\kappa^+$ 构造相容短列族。沿证明反查时，先看[连续小集列](ClubFiltration.lean)、[逐段构造](ClubFiltrationBuild.lean)和[初段表](ClubFiltrationTable.lean)，再看[候选图](ClubSquareRun.lean)、[共尾列](ClubSquareLadder.lean)和[小族对齐](ClubSquareAlign.lean)。[归纳](ClubSquareInduction.lean)分别调用[极限步](ClubSquareLimit.lean)、[小尾段](ClubSquareTail.lean)和[大尾段](ClubSquareTailLarge.lean)，相容性由[直接闭集](ClubSquareDirect.lean)、[例外闭集](ClubSquareBlend.lean)和[初段判据](ClubSquareGood.lean)处理。

后继基数上短平方序列的无贯穿性及其向上传输另见 [CardinalSquare](CardinalSquare.lean) 与 [CardinalSquareTransfer](CardinalSquareTransfer.lean)。

[返回力迫导览](../../Model/Forcing/README.md) · [Pmax 准备](../Pmax/README.md)

```powershell
lake --wfail build +YesMetaZFC.SetTheory.Ideal
```
