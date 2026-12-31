import YesMetaZFC.Model.SetTheory.Multiverse.FiniteTests
import YesMetaZFC.SetTheory.Kuratowski

/-! # 把一份集合论三元关系放入带参数的普通一阶公式

将 Project 的三个显式槽位绑定到任意纯隶属项。此处只用现有语义对应，
不要求观察者的自然数外部标准。
-/
namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics
open Logic FirstOrder
universe u
local_alias "s" => SetSort.set
attribute [local implicit_reducible] SetTheory.signature
variable {M : SetTheory.Structure.{u}} {Γ Δ : SortContext ℒ}

namespace Tests
private noncomputable def args_m (p q r : FirstOrder.Term ℒ Γ Δ s) :
    Substitution ℒ (fo_bound_context 3) [] Γ Δ :=
  .map (fun i => match i with
    | .here => p
    | .there .here => q
    | .there (.there .here) => r) VariableSubstitution.empty

noncomputable def bind_m (φ : {f : Definitional.Project.Formula 1 3 // f.FreeClosed})
    (p q r : FirstOrder.Term ℒ Γ Δ s) : FirstOrder.Formula ℒ Γ Δ :=
  (fo_formula φ.val φ.property).substitute (args_m p q r)

theoremₛ bind_l (h : Extensional M) (η : FirstOrder.Env (model_l M) Γ Δ)
    (φ : {f : Definitional.Project.Formula 1 3 // f.FreeClosed}) (p q r : FirstOrder.Term ℒ Γ Δ s) :
    (bind_m φ p q r).satisfies η ↔ Definitional.Project.Formula.satisfies
      (⟨fun i => [p.eval η,q.eval η,r.eval η].get i,fun _ => p.eval η⟩ : SetTheory.Env M 3) φ.val := by
  apply (FirstOrder.Formula.satisfies_substitute η _ _).trans
  have eq := FirstOrderSemantics.formula_correct (ℳ := model_l M) h φ.val φ.property
    (η.pullback (args_m p q r)) (fun _ => p.eval η)
  have env : projectEnv (η.pullback (args_m p q r)) (fun _ => p.eval η) =
      (⟨fun i => [p.eval η,q.eval η,r.eval η].get i,fun _ => p.eval η⟩ : SetTheory.Env M 3) := by
    apply congrArg (fun b : Fin 3 → M.Domain => (⟨b,fun _ => p.eval η⟩ : SetTheory.Env M 3))
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => Fin.elim0 i) k) j) i <;> rfl
  rw [env] at eq
  exact eq

noncomputable def pair_m : {f : Definitional.Project.Formula 1 3 // f.FreeClosed} :=
  ⟨set! (i x R) ⟪⟨i,x⟩[kpair_convention_l] ∈ R⟫, by closedₛ⟩

theoremₛ pair_l (h : Extensional M) (I : kpair_convention_l.Interpretation M)
    (η : FirstOrder.Env (model_l M) Γ Δ) (p q r : FirstOrder.Term ℒ Γ Δ s) :
    (bind_m pair_m p q r).satisfies η ↔ M.PairMember I (p.eval η) (q.eval η) (r.eval η) := by
  rw [bind_l h]
  exact Definitional.Project.Formula.satisfies_orderedPairMem_iff I _ .newest (.bound 1) (.bound 2)

end Tests
end YesMetaZFC.SetTheory.Multiverse
