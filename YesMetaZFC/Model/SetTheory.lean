import YesMetaZFC.Model.SetTheory.DefinitionalSemantics
import YesMetaZFC.Model.SetTheory.DefinitionalTheory
import YesMetaZFC.Model.SetTheory.FromFirstOrder
import YesMetaZFC.Model.SetTheory.FunctionSemantics
import YesMetaZFC.Model.SetTheory.Infinitary
import YesMetaZFC.Model.SetTheory.OrderSemantics
import YesMetaZFC.Model.SetTheory.ProjectSemantics
import YesMetaZFC.Model.SetTheory.ProjectConnectives
import YesMetaZFC.Model.SetTheory.ProjectSoundness
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.Structure
import YesMetaZFC.Model.SetTheory.Theory
import YesMetaZFC.Model.SetTheory.Countable
import YesMetaZFC.Model.SetTheory.CountableGround
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.ProjectCompactness
import YesMetaZFC.Model.SetTheory.Images.ADPlus
import YesMetaZFC.Model.SetTheory.Images.Semiscale
import YesMetaZFC.Model.SetTheory.Images.FiniteADPlus
import YesMetaZFC.Model.SetTheory.Internal
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.Model.SetTheory.ClassChoice
import YesMetaZFC.Model.SetTheory.OmegaLogic

/-! # 集合论结构及现有语义接口

本入口直接汇集本目录的实际定义和证明，数学声明沿用原命名空间。
`Sentence.conj_sat_l` 和 `Sentence.equiv_sat_l` 将闭句的合取与等价逐项解释为模型真值。
`Descriptive.ad_plus_pull_l` 沿成员满单射把 AD⁺ 下传到有相同实数的 ZF 模型。
`FirstOrderSemantics.finite_omit_l` 给出带固定有限赋值的紧致性。
-/
