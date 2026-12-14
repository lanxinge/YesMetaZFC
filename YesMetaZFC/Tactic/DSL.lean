import YesMetaZFC.Tactic.Core
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Tactic.DeepRfl
import YesMetaZFC.Tactic.DSL.FirstOrder
import YesMetaZFC.Tactic.DSL.Metatheory
import YesMetaZFC.Tactic.DSL.BasicSetTheory
import YesMetaZFC.Tactic.DSL.Numeral
import YesMetaZFC.Tactic.DSL.FiniteHierarchy
import YesMetaZFC.Tactic.DSL.Encoding
import YesMetaZFC.Tactic.DSL.Reify
import YesMetaZFC.Tactic.DSL.SetTheory
import YesMetaZFC.Tactic.DSL.Schema
import YesMetaZFC.Tactic.DSL.SetFn
import YesMetaZFC.Tactic.Witness
import YesMetaZFC.Tactic.Witness.Maps
import YesMetaZFC.Tactic.Witness.Standard

/-!
# 数学记号与证明语言总入口

一阶公式、集合论谓词、模式证书、集合程序和模型内见证在此汇合。
各基础层从相应的子模块导入自身所需的语法，避免反向依赖模型构造。
-/
