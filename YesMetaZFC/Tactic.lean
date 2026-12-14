import YesMetaZFC.Tactic.DSL
import YesMetaZFC.Tactic.FirstOrderDerives
import YesMetaZFC.Tactic.DerivesClosure
import YesMetaZFC.Tactic.DeriveFreeClosed
import YesMetaZFC.Tactic.TheoryInclusion
import YesMetaZFC.Tactic.FiniteBasisModels
import YesMetaZFC.Tactic.TableMem

/-!
# 数学 DSL 与证明策略

从公式到模型内见证的用法和导入层次见 Tactic/README.md。
定理声明、局部别名和参数配平可单独导入 YesMetaZFC.Tactic.Core。
已有存在证明用 obtain_dep 解构，需要构造时用 obtainₛ 写出对象。
-/
