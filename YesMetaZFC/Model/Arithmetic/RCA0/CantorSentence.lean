import YesMetaZFC.Model.Arithmetic.RCA0.CantorCover
import YesMetaZFC.Logic.Arithmetic.RCA0.Cantor

/-! # Cantor 柱覆盖闭句与弱 König 引理的 ω 模型等价 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Cantor
open Logic FirstOrder Logic.Arithmetic.ACA0.Tree Logic.Arithmetic.RCA0
open Logic.Arithmetic.RCA0.Cantor Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.BinaryWord
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive RCA0.OracleFormula
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local notation "𝒩" => Z2.set_structure_l standard_m C hC

theorem word_sat_m (η : Env 𝒩 Γ Δ) (B : Variable Δ S) {f : Nat → Bool} (hf : ∀ i, (η.freeVal B).val i ↔ f i=true)
    (n a : Num_m Γ Δ) : (word_m B n a).satisfies η ↔ word_l f (n.eval η) = a.eval η := by
  let R (v : Assignment 𝒩 Δ) (i u d : Nat) := (¬(v B).val i ∧ d=u+u) ∨ ((v B).val i ∧ d=u+u+1)
  apply (ACA0.Tree.walk_sat_m (direction_m B) R (fun _ _ _ _ => Iff.rfl) η root_m n a).trans
  apply PA.Walk.standard_iff_m (hC := hC) (word_l f)
  intro i y
  cases b : f i <;> simp [R, hf, b, word_l, eq_comm]

theorem hit_sat_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true)
    (j : Num_m Γ Δ) : (hit_m T B j).satisfies η ↔ Hit_d Z f (j.eval η) := by
  have word (s a k : Z2.num_l 𝒩) := word_sat_m (((η.pushBound s).pushBound a).pushBound k) B hf
    (.bvar .here) (.bvar (.there .here))
  simp only [hit_m, Formula.satisfies, pair_sat_m, Term.eval_weakenBound, word]
  change ((η.freeVal T).val (j.eval η) ∧ ∃ s a k : Nat, pair_l s a = j.eval η ∧ word_l f k = a) ↔ _
  refine and_congr (hz _) ⟨?_, ?_⟩
  · rintro ⟨s, a, k, eq, h⟩
    exact ⟨k, (congrArg snd_l eq.symm).trans ((snd_pair_l s a).trans h.symm)⟩
  · rintro ⟨k, eq⟩
    exact ⟨fst_l (j.eval η), snd_l (j.eval η), k, pair_unpair_l _, eq.symm⟩

private theorem some_hit_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true) :
    (Formula.existsE N (hit_m T B (.bvar .here))).satisfies η ↔ ∃ j, Hit_d Z f j :=
  exists_congr (fun j => hit_sat_m (η.pushBound (show Z2.num_l 𝒩 from j)) T B hz hf _)

private theorem bounded_hit_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true) (t : Num_m Γ Δ) :
    (ex_lt_m t (hit_m T B (.bvar .here))).satisfies η ↔ ∃ j : Nat, Nat.lt j (t.eval η) ∧ Hit_d Z f j :=
  (ex_lt_sat_m η _ _).trans (exists_congr (fun j => and_congr Iff.rfl
    (hit_sat_m (η.pushBound (show Z2.num_l 𝒩 from j)) T B hz hf _)))

variable {F : (Nat → Bool) → Prop} (hF : ∃ X, F X)

private theorem over_sets_m (η : Env (omega_l hF) [] Δ) {p : OpenFormula τ (S :: Δ)} {R : (Nat → Bool) → Prop}
    (law : ∀ (B : Z2.set_l (omega_l hF)) (f : Nat → Bool), (∀ i, B.val i ↔ f i=true) →
      (p.satisfies (η.pushFree B) ↔ R f)) : (p.forallFreeTop S).satisfies η ↔ ∀ f, F f → R f := by
  rw [Formula.satisfies_forallFreeTop]
  refine ⟨fun h f hf => (law (real_set_l hF f hf) f (fun _ => Iff.rfl)).mp (h _), ?_⟩
  intro h B
  obtain ⟨f, hf, ef⟩ := B.property
  exact (law B f ef).mpr (h f hf)

private theorem cover_sat_m (η : Env (omega_l hF) [] [S]) {Z : Nat → Bool}
    (hz : ∀ i, (η.freeVal .here).val i ↔ Z i=true) : cover_m.satisfies η ↔ ∀ f, F f → ∃ j, Hit_d Z f j := by
  apply over_sets_m hF η
  intro B f hf
  exact some_hit_m (η.pushFree B) (.there .here) .here hz hf

private theorem finite_sat_m (η : Env (omega_l hF) [] [S]) {Z : Nat → Bool}
    (hz : ∀ i, (η.freeVal .here).val i ↔ Z i=true) :
    finite_m.satisfies η ↔ ∃ n, ∀ f, F f → ∃ j < n, Hit_d Z f j := by
  rw [finite_m, Formula.satisfies_existsFreeTop]
  apply exists_congr
  intro n
  apply over_sets_m hF (η.pushFree (show Z2.num_l (omega_l hF) from n))
  intro B f hf
  exact bounded_hit_m ((η.pushFree (show Z2.num_l (omega_l hF) from n)).pushFree B) (.there (.there .here)) .here hz hf
    (.fvar (.there .here))

theorem compact_iff_m : compact_m.TrueIn (omega_l hF) ↔ Compact_d F := by
  apply over_sets_m hF Env.empty
  intro B f hf
  exact imp_congr (cover_sat_m hF _ hf) (finite_sat_m hF _ hf)

theorem omega_wkl_compact_iff_m : Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ↔
    Theory.Models (omega_l hF) Logic.Arithmetic.RCA0.Cantor.theory_m := by
  constructor
  · intro hw
    have hs := (omega_wkl_iff_m hF).mp hw
    exact Theory.models_insert.mpr ⟨(compact_iff_m hF).mpr (compact_of_scott_m hs), ideal_models_m hs.toIdeal_d⟩
  · intro hc
    obtain ⟨bar, hr⟩ := Theory.models_insert.mp hc
    exact (omega_wkl_iff_m hF).mpr (scott_of_compact_m ((omega_rca_iff_m hF).mp hr) ((compact_iff_m hF).mp bar))

end YesMetaZFC.Model.Arithmetic.RCA0.Cantor
