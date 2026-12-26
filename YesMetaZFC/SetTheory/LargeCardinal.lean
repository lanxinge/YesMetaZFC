import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LRealPlus
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.BoundedPlus
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound
import YesMetaZFC.Model.Forcing.Ground.GenericTree
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.Model.Forcing.Order.NameSound
import YesMetaZFC.Model.Forcing.Ground.QueryTree
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Overview
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawRank
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawPowerStep
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveUpdate
import YesMetaZFC.SetTheory.LargeCardinal.Game.RelativeStart
import YesMetaZFC.SetTheory.LargeCardinal.Types.MinusStretch
import YesMetaZFC.SetTheory.LargeCardinal.Types.OneStep
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LocalTypeTransportTuple
import YesMetaZFC.SetTheory.LargeCardinal.Game.RecoverySyntax
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.LargeCardinal.Game.Rigidity
import YesMetaZFC.SetTheory.LargeCardinal.Game.ReplyDescent
import YesMetaZFC.SetTheory.LargeCardinal.Game.RoundNativeScope
import YesMetaZFC.SetTheory.LargeCardinal.Game.Corollary610
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedStrategy
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.SetTheory.LargeCardinal.Game.GeneralProjection
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.ExternalBookkeeping
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.ExternalFunctionSection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchSchedule
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Overview
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakAnswerTreeSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CountableCover
import YesMetaZFC.Model.SetTheory.Relations.NativeSmemSlice
import YesMetaZFC.SetTheory.LargeCardinal.Demand.AlphabetImage
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ResetRound
import YesMetaZFC.SetTheory.LargeCardinal.Demand.RawReset
import YesMetaZFC.SetTheory.LargeCardinal.Demand.Corollary712
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Return
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Pending
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.QueueStep
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.FrameStart
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Target
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.TestRun
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Realization
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.QueryHull
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.QueryTreeTruth
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.HeightPreserve
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.CounterHeight
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.BoundedLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredProductStep
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredCopy
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredStart
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRawEdge
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredActivity
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredBranch
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredQueue
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredMachineLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportClub
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubiniClub
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPowerIteration
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportPrefixMap
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.Model.Forcing.Collapse.NameCode

/-! # 大基数与 L(A, ℝ) 的决定性

`wd_ub_lar_ad_plus_dc_d` 从 ZFC、一列严格递增的 ω 个 Woodin 及其上一个可测基数
推导 `Axioms.ub_lar_ad_plus_dc`。对内部泛 Baire 集 A，`wd_gamma_lar_ad_plus_dc_l`
给出 L(A, ℝ) 满足 AD⁺ + DC。空谓词给出 `wd_lr_ad_plus_dc_d`。
`wd_tc_lar_ad_plus_dc_l` 只要求每个坐标分别有一对通过坍缩检验的树。
`wd_bounded_lar_ad_plus_dc_d` 进一步给出一个对所有谓词都足够的 Woodin 坐标。
原 AD⁺ 推导 `wd_ub_lar_ad_plus_d` 和 AD 推导 `wd_ub_lar_ad_d` 均保留。

本入口汇总 Cardinals、Extender、Iteration、Types、Game、Demand、Absorption、Determinacy。
同一个配对名字在查询树吸收和正规尾迭代中返回实数迹及其上的 A。
固定参数的双树决定性识别同一收益，规范策略实数和有界获胜条件完成最后下传。

目录职责及可调用模块见 [大基数导航](LargeCardinal/README.md)，
证明路线见 [带谓词的决定性](LargeCardinal/Determinacy/README.md)。
-/
