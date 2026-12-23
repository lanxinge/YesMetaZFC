import YesMetaZFC.Tactic.DSL
import YesMetaZFC.Tactic.Slim.Exchange
import YesMetaZFC.Tactic.Chase
import YesMetaZFC.Tactic.FirstOrderDerives
import YesMetaZFC.Tactic.Metatheory
import YesMetaZFC.Tactic.DerivesClosure
import YesMetaZFC.Tactic.DeriveFreeClosed
import YesMetaZFC.Tactic.TheoryInclusion
import YesMetaZFC.Tactic.FiniteBasisModels
import YesMetaZFC.Tactic.TableMem

/-!
# 数学 DSL 与证明策略

从公式到模型内见证的用法和导入层次见 Tactic/README.md。
定义和定理共用参数，haveₛ 和 fillₛ 由实参推出结论，balance 从目标配平。
这些语法和局部别名可单独导入 YesMetaZFC.Tactic.Core。
已有对象可用 let 引用。局部集合和多段映射用 letₛ 构造，obtainₛ 显式命名各份证据。
已有的存在与合取证明用 haveₛ⟨…⟩ 就地解构。Slim 和 Slim.Exchange 的作用域按需打开。
局部证据组合用 balance via。交换图用 chaseₛ，有限行用 rowₛ 和 envₛ，跨模型传输用 transferₛ。
元理论中的固定点推导和一致性反驳使用 deriveₘ，可用 via D 启用可导性条件。
-/
