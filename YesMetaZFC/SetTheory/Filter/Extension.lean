import YesMetaZFC.SetTheory.Filter.Internal
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部滤子的单元素扩张与超滤判据

生成滤子只在给定载体的实际幂集上作 KP 有界分离。二择判据使用经典逻辑，
不选择极大扩张；反向判据只需 KP，完全不需要幂集公理。
-/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project
universe u
variable {ℳ : Structure.{u}}

set_predicate maximal_native_d / maximal_m (A F) in ℳ satisfies maximal_native_sat_l :=
  ⟪filter_sat_d(A, F) ∧ Proper_d(F) ∧ ∀ x2, filter_sat_d(A, x2) → Proper_d(x2) → F ⊆ x2 → x2 ⊆ F⟫

theoremₛ maximal_sat_d {n} (e : Env ℳ n) (A F : Term n) :
    Formula.satisfies e (maximal_m A F) ↔ Maximal_d (A.eval e) (F.eval e) := by
  simp only [schema_read, maximal_m, Maximal_d, Formula.satisfies_conj_iff, filter_sat_d,
    proper_sat_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_subset_iff, Subset_d, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]

noncomputable def adjoin_m : Delta0UnarySchema 2 where
  code := closedₛ Formula.existsMem (.bound 2) (Formula.forallMem .newest
    (.imp (.mem .newest (.bound 3)) (.mem .newest (.bound 2))))
  delta0 := deltaₛ .existsMem _ (.forallMem _ (.imp (.mem ..) (.mem ..)))

theoremₛ adjoin_exists_d (hKP : ℳ.Models KP) {A F B P}
    (power : ℳ.IsPowerSetOf P A)
    (hF : IsFilter_d (ℳ := ℳ) A F) (hB : Subset_d (ℳ := ℳ) B A) :
    ∃ G, IsFilter_d (ℳ := ℳ) A G ∧ Subset_d (ℳ := ℳ) F G ∧ ℳ.mem B G ∧
      ∀ t, ℳ.mem t G ↔ Subset_d (ℳ := ℳ) t A ∧
        ∃ s, ℳ.mem s F ∧ ∀ x, ℳ.mem x s → ℳ.mem x B → ℳ.mem x t := by
  obtainₛ G, k := ⟪t ∈ 𝒫(A) | ∃ s ∈ F, ∀ x ∈ s, x ∈ B → x ∈ t⟫
  refine ⟨G, ⟨fun t ht => ((k t).mp ht).1,
    (k A).mpr ⟨fun _ hx => hx, A, hF.2.1, fun _ hx _ => hx⟩, ?_, ?_⟩,
    fun s hs => (k s).mpr ⟨hF.1 s hs, s, hs, fun _ hx _ => hx⟩,
    (k B).mpr ⟨hB, A, hF.2.1, fun _ _ hx => hx⟩, k⟩
  · intro s t hs hst ht
    obtain_dep ⟨r, hr, h⟩ := ((k s).mp hs).2
    exact (k t).mpr ⟨ht, r, hr, fun x hx hb => hst x (h x hx hb)⟩
  · intro s t hs ht
    obtain_dep ⟨r, hr, h⟩ := ((k s).mp hs).2
    obtain_dep ⟨q, hq, h₁⟩ := ((k t).mp ht).2
    obtain_dep ⟨v, hv, hvr, hvq⟩ := hF.2.2.2 r q hr hq
    obtainₛ w, hw := ⟪z ∈ v | z ∈ B⟫
    exact ⟨w, (k w).mpr ⟨fun x hx => hB x ((hw x).mp hx).2,
      v, hv, fun x hx hb => (hw x).mpr ⟨hx, hb⟩⟩,
      fun x hx => h x (hvr x ((hw x).mp hx).1) ((hw x).mp hx).2,
      fun x hx => h₁ x (hvq x ((hw x).mp hx).1) ((hw x).mp hx).2⟩

theoremₛ adjoin_proper_d {A F B C G}
    (hF)
    (hC : ∀ x, ℳ.mem x C ↔ ℳ.mem x A ∧ ¬ ℳ.mem x B)
    (hG : ∀ t, ℳ.mem t G ↔ Subset_d (ℳ := ℳ) t A ∧
      ∃ s, ℳ.mem s F ∧ ∀ x, ℳ.mem x s → ℳ.mem x B → ℳ.mem x t)
    (h : ¬ ℳ.mem C F) : Proper_d (ℳ := ℳ) G := by
  intro t ht
  obtain_dep ⟨s, hs, k⟩ := ((hG t).mp ht).2
  apply Classical.byContradiction
  intro h₁
  apply h
  apply hF.2.2.1 s C hs
  · intro x hx
    exact (hC x).mpr ⟨hF.1 s hs x hx, fun hb => h₁ ⟨x, k x hx hb⟩⟩
  · exact fun x hx => ((hC x).mp hx).1

/-- 给定载体的幂集已存在时，KP 足以从极大性推出二择。 -/
theoremₛ maximal_decides_d (hKP) {A F B C P}
    (power)
    (h : Maximal_d (ℳ := ℳ) A F) (hB hC) :
    ℳ.mem B F ∨ ℳ.mem C F := by
  rcases Classical.em (ℳ.mem C F) with hc | hc
  · exact Or.inr hc
  · obtain_dep ⟨G, hG, hFG, hb, k⟩ := adjoin_exists_d hKP power h.1 hB
    exact Or.inl (h.2.2 G hG (adjoin_proper_d h.1 hC k hc) hFG B hb)

/-- 二择性质反推极大性；互补集合仍是内部集合。 -/
theoremₛ maximal_of_decides_d (hKP) ..
    (hF) (h : Proper_d (ℳ := ℳ) F)
    (k : ∀ B C, Subset_d (ℳ := ℳ) B A →
      (∀ x, ℳ.mem x C ↔ ℳ.mem x A ∧ ¬ ℳ.mem x B) → ℳ.mem B F ∨ ℳ.mem C F) :
    Maximal_d (ℳ := ℳ) A F := by
  refine ⟨hF, h, fun G hG hp hFG B hb => ?_⟩
  obtainₛ C, hc := ⟪z ∈ A | z ∉ B⟫
  rcases k B C (hG.1 B hb) hc with h₁ | h₁
  · exact h₁
  · obtain_dep ⟨r, hr, hrB, hrC⟩ := hG.2.2.2 B C hb (hFG C h₁)
    obtain ⟨x, hx⟩ := hp r hr
    exact False.elim (((hc x).mp (hrC x hx)).2 (hrB x hx))

end YesMetaZFC.SetTheory.FilterZF
