import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTrace
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.NaturalRosserSemantics

/-! # 有界对象轨迹的模型语义

展开轨迹时保留原幂集量词界，不假定候选轨迹在模型外部有限。
-/
namespace YesMetaZFC.Automation.ObjectTrace
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open RelationalTranslation NaturalRosserSemantics
set_option autoImplicit false
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theoremₛ condition_satisfies (step : FormulaTemplate.Binary)
    {bound free : SetContext} (env : Env 𝒩 bound free) (carrier root : SetTerm bound free) :
    (condition step carrier root).satisfies env ↔
      ∃ trace, mem 𝒩 trace (𝒩.funcInterp .powerSet (.cons (carrier.eval env) .nil)) ∧
        mem 𝒩 (root.eval env) trace ∧
        ∀ row, mem 𝒩 row trace →
          step.body.satisfies (templateEnv (.cons row (.cons trace .nil))) := by
  refine exists_congr fun trace => and_congr ?_ (and_congr ?_ ?_)
  · change mem 𝒩 trace (((power_set_term carrier).weakenBound SetSort.set).eval (env.pushBound trace)) ↔ _
    rw [Term.eval_weakenBound]
    rfl
  · change mem 𝒩 ((root.weakenBound SetSort.set).eval (env.pushBound trace)) trace ↔ _
    rw [Term.eval_weakenBound]
  · refine forall_congr' fun row => imp_congr_right fun _ => ?_
    rw [binary_satisfies]; rfl

end YesMetaZFC.Automation.ObjectTrace
