import YesMetaZFC.Model.Arithmetic.RCA0.ComputableComprehension
import YesMetaZFC.Model.Arithmetic.RCA0.ScottModel

/-! # RCA₀ 与 WKL₀ 的 ω 模型分类

任取非空布尔实数族。偶奇分支用有界公式取有限并，正反计算证书用 Δ⁰₁ 理解取
图灵归约的结果。因此图灵理想闭包恰好刻画 RCA₀，加入 Scott 路径条件恰好刻画 WKL₀。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local notation "𝒩" => Z2.set_structure_l standard_m C hC

private def join_form_m : OpenFormula τ [N,S,S] :=
  let n : Term τ [] [N,S,S] N := .fvar .here
  let k : Term τ [N] [N,S,S] N := .bvar .here
  let d := Logic.Arithmetic.Z2.add_m k k
  ex_lt_m (Logic.Arithmetic.Z2.succ_m n) (.disj
    (.conj (.equal d (n.weakenBound N)) (Logic.Arithmetic.Z2.mem_m k (.fvar (.there .here))))
    (.conj (.equal (Logic.Arithmetic.Z2.succ_m d) (n.weakenBound N)) (Logic.Arithmetic.Z2.mem_m k (.fvar (.there (.there .here))))))

private theorem join_bound_m : Bounded_m join_form_m :=
  .ex _ (.disj (.conj (.eq _ _) (.mem _ _)) (.conj (.eq _ _) (.mem _ _)))

theorem join_set_m (hR : Theory.Models 𝒩 theory_m) {X Y : Nat → Bool} (A B : Z2.set_l 𝒩)
    (hA : ∀ i, A.val i ↔ X i = true) (hB : ∀ i, B.val i ↔ Y i = true) : C (fun i => join_l X Y i = true) := by
  let η := ((Env.empty (M := 𝒩)).pushFree B).pushFree A
  have e (n : Nat) : join_form_m.satisfies (η.pushFree (show Z2.num_l 𝒩 from n)) ↔ join_l X Y n = true := by
    simp only [join_form_m, ex_lt_sat_m, Formula.satisfies]
    change (∃ k : Nat, k < n+1 ∧ ((k+k=n ∧ A.val k) ∨ (k+k+1=n ∧ B.val k))) ↔ _
    constructor
    · rintro ⟨k, _, ⟨hk, h⟩ | ⟨hk, h⟩⟩
      · rw [join_l, ite_eq_left (show n%2=0 by omega), show n/2=k by omega]
        exact (hA _).mp h
      · rw [join_l, ite_eq_right (show n%2≠0 by omega), show n/2=k by omega]
        exact (hB _).mp h
    · intro h
      refine ⟨n/2, by omega, ?_⟩
      by_cases hz : n%2=0
      · exact Or.inl ⟨by omega, (hA _).mpr (by simpa only [join_l, ite_eq_left hz] using h)⟩
      · exact Or.inr ⟨by omega, (hB _).mpr (by simpa only [join_l, ite_eq_right hz] using h)⟩
  exact delta_set_m hR η (.bounded join_bound_m) (.bounded join_bound_m) e e

variable {F : (Nat → Bool) → Prop}

/-- 无需预设可计算闭包或可数性，RCA₀ 的 ω 模型恰为图灵理想。 -/
theorem omega_rca_iff_m (hF : ∃ X, F X) : Theory.Models (omega_l hF) theory_m ↔ Ideal_d F := by
  refine ⟨fun hR => ?_, ideal_models_m⟩
  let asSet := real_set_l hF
  refine ⟨hF, fun X Y hx hy => (family_real_m _).mp ?_, fun X Y hx h => (family_real_m _).mp ?_⟩
  · exact join_set_m hR (asSet X hx) (asSet Y hy) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · exact reduction_set_m hR (asSet X hx) (fun _ => Iff.rfl) h

/-- 同一非空实数族满足 WKL₀，当且仅当它是 Scott 集。 -/
theorem omega_wkl_iff_m (hF : ∃ X, F X) :
    Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ↔ PA.Scott.Scott_d F := by
  constructor
  · intro hW
    have hI := (omega_rca_iff_m hF).mp (fun φ hφ => hW φ (.inr hφ))
    exact (scott_wkl_iff_m hI).mpr hW
  · intro hS
    exact (scott_wkl_iff_m hS.toIdeal_d).mp hS

end YesMetaZFC.Model.Arithmetic.RCA0
