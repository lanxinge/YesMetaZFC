import YesMetaZFC.Model.Arithmetic.RCA0.InternalOrder
import YesMetaZFC.Logic.Arithmetic.RCA0.Positive

/-! # 带集参数的有界最小数原则

假设每个命中点都有更小的命中点。对“n 以下均未命中”作有界归纳，
就排除了取到任何命中点的可能。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Internal
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Δ : SortContext τ}
local notation "M" => Z2.reduct_m L
local notation "D" => Z2.num_l L

theorem minimum_m (h : Theory.Models L ParamInd.delta_theory_m) (φ : OpenFormula τ (N :: Δ)) (hp : Bounded_m φ)
    (η : Env L [] Δ) (hit : ∃ x : D, φ.satisfies (η.pushFree x)) :
    ∃ x : D, φ.satisfies (η.pushFree x) ∧ ∀ y : D, Z2.lt_l y x → ¬φ.satisfies (η.pushFree y) := by
  classical
  have hO := ISigma1.qf_m (ISigma1.delta_reduct_m h)
  let no (n : D) := ∀ y : D, Z2.lt_l y n → ¬φ.satisfies (η.pushFree y)
  let p : OpenFormula τ (N::Δ) := all_lt_m (.fvar .here) (.neg (φ.abstractFreeTop.weakenFree N))
  have ep (n : D) : p.satisfies (η.pushFree n) ↔ no n := by
    apply (all_m _ _ _).trans
    exact forall_congr' (fun y => imp_congr Iff.rfl (not_congr ((Formula.satisfies_weakenFree (η.pushBound y) n φ.abstractFreeTop).trans
      (Formula.satisfies_abstractFreeTop η y φ))))
  apply Classical.byContradiction
  intro bad
  have step (n : D) (hn : no n) : no (Z2.succ_l n) := by
    intro y hy
    rcases succ_cases_m hO hy with rfl | lt
    · exact fun yes => bad ⟨_, yes, hn⟩
    · exact hn y lt
  have all := induct_m h p (.all _ (.neg hp.abstract_m.weaken_m)) η no ep
    (fun y hy => (no_lt_zero_m hO y hy).elim) step
  obtain ⟨x, hx⟩ := hit
  exact all (Z2.succ_l x) x ((PA.lt_succ_m hO).mpr (PA.le_refl_m (Fragment.robinson_m hO) x)) hx

/-- 同一谓词的两个最小见证相等，唯一性只用数域的内部线序。 -/
theorem minimum_unique_m (hD : Theory.Models M Logic.Arithmetic.ISigma1.delta_theory_m) {P : D → Prop} {a b : D}
    (ha : P a) (hb : P b) (la : ∀ x, Z2.lt_l x a → ¬P x) (lb : ∀ x, Z2.lt_l x b → ¬P x) : a = b := by
  have hO := ISigma1.qf_m hD
  rcases PA.le_total_m hD a b with h | h
  · exact (PA.le_cases_m hO h).resolve_right (fun lt => lb a lt ha)
  · exact ((PA.le_cases_m hO h).resolve_right (fun lt => la b lt hb)).symm

end YesMetaZFC.Model.Arithmetic.RCA0.Internal
