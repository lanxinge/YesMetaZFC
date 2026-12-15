import YesMetaZFC.Tactic.Core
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
import YesMetaZFC.Tactic.Witness.Standard

/-!
# 数学记号与证明语言总入口

一阶公式、集合论谓词、模式证书、集合程序和模型内见证在此汇合。
Witness.Standard 依次引入 Maps、Witness 和 Let，提供集合项、局部见证与映射复合。
各基础层按需导入子模块，避免反向依赖模型构造。
-/
