import YesMetaZFC.Model.Arithmetic.ACA0.OmegaClassification
import YesMetaZFC.Model.Arithmetic.ACA0.RangeComprehension
import YesMetaZFC.Logic.Arithmetic.Recursive.InjectionRange

/-! # 单射值域定理的 ω 模型实例 -/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Range
open Logic FirstOrder Logic.Arithmetic.ACA0.Range Logic.Arithmetic.Recursive.Oracle
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive RCA0 OracleFormula
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local notation "𝒩" => Z2.set_structure_l standard_m C hC

theorem edge_sat_m (η : Env 𝒩 Γ Δ) (G : Term τ Γ Δ S) (x y : Term τ Γ Δ N) :
    (edge_m G x y).satisfies η ↔ (G.eval η).val (pair_l (x.eval η) (y.eval η)) := by
  simp only [edge_m, Formula.satisfies, pair_sat_m, Logic.Arithmetic.Z2.mem_m, Term.eval_weakenBound,
    Term.eval, Arguments.eval]
  change (∃ p : Nat, pair_l (x.eval η) (y.eval η) = p ∧ (G.eval η).val p) ↔ _
  simp

theorem image_of_injection_m (h : range_m.TrueIn 𝒩) (G : Z2.set_l 𝒩) {f : Nat → Nat}
    (hg : ∀ x y, G.val (pair_l x y) ↔ f x=y) (inj : Function.Injective f) : C (fun y => ∃ x, f x=y) := by
  have read (x y : Nat) : Edge_d G x y ↔ f x = y := by
    let η : Env 𝒩 [N,N] [S] := ((Env.empty.pushFree G).pushBound (show Z2.num_l 𝒩 from x)).pushBound
      (show Z2.num_l 𝒩 from y)
    have e := edge_relation_m η (.fvar .here) (.bvar (.there .here)) (.bvar .here)
    exact e.symm.trans ((edge_sat_m η _ _ _).trans (hg x y))
  obtain ⟨B, hb⟩ := relation_range_m h G read (fun x => ⟨f x, rfl⟩)
    (fun a b => a.symm.trans b) (fun a b => inj (a.trans b.symm))
  exact (funext (fun y => propext (hb y))) ▸ B.property

theorem omega_range_iff_m {F : (Nat → Bool) → Prop} (hF : ∃ X, F X) :
    Theory.Models (omega_l hF) theory_m ↔ Theory.Models (omega_l hF) Logic.Arithmetic.ACA0.theory_m :=
  models_iff_m

end YesMetaZFC.Model.Arithmetic.ACA0.Range
