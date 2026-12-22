import YesMetaZFC.SetTheory.Language
import YesMetaZFC.Model.SetTheory.Theory
import YesMetaZFC.SetTheory.Definitional
import YesMetaZFC.SetTheory.FlatPairing
import YesMetaZFC.Model.SetTheory.FunctionSemantics
import YesMetaZFC.SetTheory.InnerModel
import YesMetaZFC.SetTheory.Collapse
import YesMetaZFC.SetTheory.WellFounded
import YesMetaZFC.SetTheory.Ord
import YesMetaZFC.SetTheory.Card
import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.IndexedIteration
import YesMetaZFC.SetTheory.FunctionCoordinates
import YesMetaZFC.SetTheory.FunctionImageBound
import YesMetaZFC.SetTheory.InjectionImage
import YesMetaZFC.SetTheory.Ideal.ClubCardinals
import YesMetaZFC.SetTheory.Ideal.ClubSquareFamily
import YesMetaZFC.SetTheory.Ideal.ClubAgreement
import YesMetaZFC.SetTheory.Ideal.ClubNondecreasing
import YesMetaZFC.SetTheory.Ideal.ShiftMinimum
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Descriptive
import YesMetaZFC.SetTheory.LargeCardinal
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.SetTheory.FinitaryClub
import YesMetaZFC.SetTheory.FinitarySlice
import YesMetaZFC.SetTheory.FinitaryTrace
import YesMetaZFC.SetTheory.FinitaryFamily
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.CumulativeSelection
import YesMetaZFC.SetTheory.CumulativeUnion
import YesMetaZFC.SetTheory.RankImage
import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.HereditaryAlgebra
import YesMetaZFC.SetTheory.CountableDirected
import YesMetaZFC.SetTheory.CountableCofinal
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.PartialFunctionCCC
import YesMetaZFC.SetTheory.Fiber
import YesMetaZFC.SetTheory.Filter.Tarski
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Boolean.Filter
import YesMetaZFC.Model.SetTheory.Infinitary
import YesMetaZFC.Tactic.DSL.SetTheory
import YesMetaZFC.SetTheory.Axioms.Common
import YesMetaZFC.SetTheory.Axioms.Z
import YesMetaZFC.SetTheory.Axioms.KP
import YesMetaZFC.SetTheory.Axioms.ZF
import YesMetaZFC.SetTheory.Axioms.ZFC
import YesMetaZFC.SetTheory.Axioms.ZFCMinus
import YesMetaZFC.SetTheory.Extension
import YesMetaZFC.SetTheory.SetConstruction
import YesMetaZFC.SetTheory.Foundation
/-!
# 项目集合论公共入口
本层以带定义原子的 Project 核作为唯一生产公式语言：
* 有限一阶项目语法固定在 `Type 0`；
* `x = y` 编译为带审计定义的外延等同原子；
* 一般隶属结构与外延结构显式区分；
* Jech 风格的类是公式/元层谓词，不是对象语言中的集合；
* `L_{κ,κ}` 扩展只提升无穷索引族，不改变底层原子语言。
* KP（含无穷）、ZF 与 ZFC 形成可传递的理论扩张层级；
* 数学证明通过现有语义接口和轻量派生策略组合。
旧纯 `∈` AST 仅由 `SetTheory.Definitional.Audit` 显式导入，用于展开与双向保守性审计。
-/
namespace YesMetaZFC
namespace SetTheory
end SetTheory
end YesMetaZFC
