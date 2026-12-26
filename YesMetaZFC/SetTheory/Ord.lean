import YesMetaZFC.SetTheory.Definitional.Project.Ord.Syntax
import YesMetaZFC.Tactic.DSL.SetTheory.Ordinal
import YesMetaZFC.SetTheory.Ord.Basic
import YesMetaZFC.SetTheory.Ord.Induction
import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Ord.Normal
import YesMetaZFC.SetTheory.Ord.Closure
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Ord.Arithmetic
import YesMetaZFC.SetTheory.Ord.PrimePower
import YesMetaZFC.SetTheory.Ord.NaturalPrime
import YesMetaZFC.SetTheory.Ord.FiniteSequenceParsing
import YesMetaZFC.SetTheory.Ord.PrimePowerSequence
import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.SetTheory.Ord.Code
import YesMetaZFC.SetTheory.Ord.Code.Parity
import YesMetaZFC.SetTheory.Ord.SubsetRankImage
import YesMetaZFC.SetTheory.Ord.NondecreasingRange
import YesMetaZFC.SetTheory.Ord.TailCofinality
import YesMetaZFC.SetTheory.Ord.Accumulation
/-!
# 序数理论入口
统一导出序数、超限序列、递归、正规函数与序数算术公式，以及纸面记号、基础定理、
超限归纳、超限递归、序数值闭包、最小归纳集、自然数归纳与良序序型接口。
同时导出模型内部的 Euclid 引理、不同素数正指数幂互异、素数幂反演和有限序列
完整解析接口。
规范序数配对及内部有限序数列编码具有实际唯一解码图，自然数列仍编码为自然数。
尾段编号保持共尾度，初段秩与单调值域可沿序同构传递。
`ac_chain_l` 按已收集的集合递归添点，用 Hartogs 界保证某一步不再增加新点。
-/
