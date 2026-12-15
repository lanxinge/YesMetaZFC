import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornSemantics
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProofNode

/-! # 局部规则表的模型语义入口 -/
namespace YesMetaZFC.Automation.ObjectLocalDecision
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open RelationalTranslation ObjectHornSemantics
set_option autoImplicit false
universe x
variable {𝒩 : Structure.{0,0,0,x} signature} {T : SetTheory}

theoremₛ template_satisfies (rules : List (Rule T)) (row : 𝒩.Carrier .set) :
    (template rules).body.satisfies (templateEnv (.cons row .nil)) ↔
      ∃ rule ∈ rules, rule.template.body.satisfies (templateEnv (.cons row .nil)) := by
  rw [template, anyOf_satisfies, exists_map_m]

end YesMetaZFC.Automation.ObjectLocalDecision

/-! # 六类证明节点的内部局部查询语义 -/
namespace YesMetaZFC.Automation.ObjectProofNode
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open RelationalTranslation ObjectHornSemantics NaturalRosserSemantics
set_option autoImplicit false
universe x
variable {𝒩 : Structure.{0,0,0,x} signature} {T : SetTheory}

theoremₛ localTest_satisfies (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (axiomTest : ObjectCheckedTrace.LocalTest T) (row : 𝒩.Carrier .set) :
    (localTest C S hSuccessor hPower hInfinity axiomTest).condition.body.satisfies
      (templateEnv (.cons row .nil)) ↔
      ∃ shape ∈ shapes, ∃ values : Fin shape.arity → 𝒩.Carrier .set,
        (∀ i, mem 𝒩 (values i) (𝒩.funcInterp .successor (.cons row .nil))) ∧
        row = exprValue 𝒩 values shape.head ∧
        ∀ query ∈ shape.queries,
          (queryTest C S hSuccessor hPower hInfinity axiomTest query.1).condition.body.satisfies
            (templateEnv (.cons (exprValue 𝒩 values query.2) .nil)) := by
  change (ObjectLocalDecision.template _).body.satisfies _ ↔ _
  rw [ObjectLocalDecision.template_satisfies, exists_map_m]
  apply exists_congr
  intro shape
  rw [local_rule_satisfies]
  simp only [List.forall_mem_map]

end YesMetaZFC.Automation.ObjectProofNode
