import YesMetaZFC.Tactic.FirstOrderDerives
import YesMetaZFC.Tactic.DerivesClosure
import YesMetaZFC.Tactic.DeriveFreeClosed
import YesMetaZFC.Tactic.TheoryInclusion
import YesMetaZFC.Tactic.FiniteBasisModels
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Tactic.Balance

/-!
# 轻量证明派生入口

命题推导、全称闭包、公式闭合性、理论包含及有限公理基模型装配各自消费显式合同。
`obtain_dep` 批量引入长存在与合取见证链的字段。
`balance` 用指定引理与局部证据配齐参数，`refine_balance` 保留缺口，`balance?` 给出直接证明建议。
证明由原推导构造子或普通 Lean 定理组成，策略不依赖通用搜索证明器。
领域受控约化 `deep_rfl` 随 `SetTheory.Definitional` 导入。
-/
