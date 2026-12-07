import YesMetaZFC.Model.Arithmetic.PA.BetaSequence
import YesMetaZFC.Model.Arithmetic.PA.Minimum
import YesMetaZFC.Model.Arithmetic.Minimum

/-! # 内部有限收集与特征函数编码 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}

/-- 一个界收集所有有见证的实例。定义函数取最小见证，无见证时取零。 -/
theorem collect_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {Δ : SortContext signature_m} (φ : OpenFormula signature_m (.num :: .num :: Δ))
    (ρ : Env A [] Δ) (n : num_l A) : ∃ b, ∀ i, lt_l i n →
      (∃ a, φ.satisfies ((ρ.pushFree i).pushFree a)) →
      ∃ a, lt_l a b ∧ φ.satisfies ((ρ.pushFree i).pushFree a) := by
  classical
  let L : OpenFormula signature_m (.num :: .num :: .num :: Δ) := lt_m (.fvar .here) (.fvar (.there .here))
  let n₀ : OpenFormula signature_m (.num :: Δ) := .neg (φ.existsFreeTop sort_m.num)
  let ψ := Formula.disj (Logic.Arithmetic.Minimum.candidate_m φ L)
    (.conj (.equal (.fvar .here) zero_m) (n₀.weakenFree sort_m.num))
  have sat (i a : num_l A) : ψ.satisfies ((ρ.pushFree i).pushFree a) ↔
      (φ.satisfies ((ρ.pushFree i).pushFree a) ∧ ∀ x, lt_l x a → ¬ φ.satisfies ((ρ.pushFree i).pushFree x)) ∨
      (a = zero_l A ∧ ¬ ∃ x, φ.satisfies ((ρ.pushFree i).pushFree x)) := by
    simp only [ψ, Formula.satisfies, Arithmetic.Minimum.candidate_sat_m, L, lt_sat_m,
      Formula.satisfies_weakenFree, n₀, Formula.satisfies_existsFreeTop, Term.eval, zero_m, Arguments.eval]
    rfl
  obtain ⟨b, hb⟩ := bound_m h ψ ρ n (by
    intro i _
    by_cases w : ∃ x, φ.satisfies ((ρ.pushFree i).pushFree x)
    · obtain_dep ⟨a, ha, am⟩ := minimum_m h φ (ρ.pushFree i) w
      refine ⟨a, (sat i a).mpr (.inl ⟨ha,am⟩), fun c hc => ?_⟩
      rcases (sat i c).mp hc with ⟨hc,cm⟩ | ⟨_,e⟩
      · exact minimum_unique_m h hc ha cm am
      · exact (e w).elim
    · refine ⟨zero_l A, (sat i _).mpr (.inr ⟨rfl,w⟩), fun c hc => ?_⟩
      exact ((sat i c).mp hc).elim (fun ⟨hc,_⟩ => (w ⟨c,hc⟩).elim) And.left)
  refine ⟨b, fun i hi w => ?_⟩
  obtain_dep ⟨a, ha, am⟩ := minimum_m h φ (ρ.pushFree i) w
  exact ⟨a, hb i a hi ((sat i a).mpr (.inl ⟨ha,am⟩)), ha⟩

namespace Beta

/-- 在给定的内部有限区间上编码任意带参数公式的特征函数。 -/
theorem characteristic_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {Δ : SortContext signature_m} (φ : OpenFormula signature_m (.num :: Δ))
    (ρ : Env A [] Δ) (n : num_l A) : ∃ b c, ∀ i, lt_l i n →
      (graph_l b c i (succ_l (zero_l A)) ↔ φ.satisfies (ρ.pushFree i)) := by
  classical
  let p := φ.weakenFree sort_m.num
  let ψ := Formula.disj (.conj p (.equal (.fvar .here) (succ_m Logic.Arithmetic.zero_m)))
    (.conj (.neg p) (.equal (.fvar .here) Logic.Arithmetic.zero_m))
  have sat (i a : num_l A) : ψ.satisfies ((ρ.pushFree i).pushFree a) ↔
      (φ.satisfies (ρ.pushFree i) ∧ a = succ_l (zero_l A)) ∨
        (¬ φ.satisfies (ρ.pushFree i) ∧ a = zero_l A) := by
    simp only [ψ, p, Formula.satisfies, Formula.satisfies_weakenFree]
    rfl
  obtain_dep ⟨b,c,hc⟩ := sequence_m h ψ ρ n (by
    intro i _
    by_cases p : φ.satisfies (ρ.pushFree i)
    · exact ⟨_, (sat i _).mpr (.inl ⟨p,rfl⟩), fun a ha =>
        ((sat i a).mp ha).elim And.right (fun ⟨n,_⟩ => (n p).elim)⟩
    · exact ⟨_, (sat i _).mpr (.inr ⟨p,rfl⟩), fun a ha =>
        ((sat i a).mp ha).elim (fun ⟨w,_⟩ => (p w).elim) And.right⟩)
  refine ⟨b,c,fun i hi => (hc i hi _).trans ((sat i _).trans ?_)⟩
  simp only [Q.nonzero_m (q_models_m h), and_false, or_false, and_true]

end Beta
end YesMetaZFC.Model.Arithmetic.PA
