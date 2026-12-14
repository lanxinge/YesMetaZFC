import YesMetaZFC.SetTheory.Boolean.Algebra
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 集合编码布尔代数中的滤子与理想

载体、序、顶底与滤子／理想均为内部对象。纯公式及其满足对应可直接用于 ZF
分离；生成构造量化内部子集，不需要枚举生成元或选择有限表示。
-/

namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project FilterZF
universe u
variable {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (𝕀 : 𝒞.Interpretation ℳ)

set_predicate Join_d / join_m[𝒞] (B R a b c) in ℳ using 𝕀 satisfies join_sat_d :=
  ⟪c ∈ B ∧ ∀ d, d ∈ B → (Formula.satisfies_orderedPairMem_iff(c, d, R) ↔
    Formula.satisfies_orderedPairMem_iff(a, d, R) ∧ Formula.satisfies_orderedPairMem_iff(b, d, R))⟫

end

section
variable (𝕀 : 𝒞.Interpretation ℳ)

set_predicate Filter_d / filter_m[𝒞] (B R t F) in ℳ using 𝕀 satisfies filter_sat_d :=
  ⟪F ⊆ B ∧ t ∈ F ∧ (∀ a b, a ∈ F → b ∈ B → Formula.satisfies_orderedPairMem_iff(a, b, R) → b ∈ F) ∧
    ∀ a' b' c, a' ∈ F → b' ∈ F → Meet_d(B, R, a', b', c) → c ∈ F⟫

end

section
variable (𝕀 : 𝒞.Interpretation ℳ)

set_predicate Ideal_d / ideal_m[𝒞] (B R z I) in ℳ using 𝕀 satisfies ideal_sat_d :=
  ⟪I ⊆ B ∧ z ∈ I ∧ (∀ a b, a ∈ I → b ∈ B → Formula.satisfies_orderedPairMem_iff(b, a, R) → b ∈ I) ∧
    ∀ a' b' c, a' ∈ I → b' ∈ I → Join_d(B, R, a', b', c) → c ∈ I⟫

end

noncomputable def generated_filter_m (𝒞 : OrderedPairConvention) : UnarySchema 4 where
  code := closedₛ .forallE (.imp (.conj (filter_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 0))
    (Formula.subset (.bound 2) (.bound 0))) (.mem (.bound 1) (.bound 0)))

noncomputable def generated_ideal_m (𝒞 : OrderedPairConvention) : UnarySchema 4 where
  code := closedₛ .forallE (.imp (.conj (ideal_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 0))
    (Formula.subset (.bound 2) (.bound 0))) (.mem (.bound 1) (.bound 0)))

theoremₛ generated_filter_exists_d (𝕀 : 𝒞.Interpretation ℳ) (hZF : ℳ.Models ZF)
    (B R t S : ℳ.Domain) (ht : ℳ.mem t B) (hS : Subset_d (ℳ := ℳ) S B) :
    ∃ G, Filter_d 𝕀 B R t G ∧ Subset_d (ℳ := ℳ) S G ∧
      ∀ F, Filter_d 𝕀 B R t F → Subset_d (ℳ := ℳ) S F → Subset_d (ℳ := ℳ) G F := by
  obtainₛ G, k := ⟪a ∈ B | ∀ F, Filter_d(B, R, t, F) → S ⊆ F → a ∈ F⟫ using 𝕀
  refine ⟨G, ⟨fun a ha => ((k a).mp ha).1, (k t).mpr ⟨ht, fun _ h _ => h.2.1⟩,
    ?_, ?_⟩, fun a ha => (k a).mpr ⟨hS a ha, fun _ _ h => h a ha⟩,
    fun F hF hSF a ha => ((k a).mp ha).2 F hF hSF⟩
  · intro a b ha hb hab
    exact (k b).mpr ⟨hb, fun F hF hSF => hF.2.2.1 a b (((k a).mp ha).2 F hF hSF) hb hab⟩
  · intro a b c ha hb hc
    exact (k c).mpr ⟨hc.1, fun F hF hSF => hF.2.2.2 a b c
      (((k a).mp ha).2 F hF hSF) (((k b).mp hb).2 F hF hSF) hc⟩

theoremₛ generated_ideal_exists_d (𝕀 hZF)
    (B R z S : ℳ.Domain) (hz : ℳ.mem z B) (hS) :
    ∃ G, Ideal_d 𝕀 B R z G ∧ Subset_d (ℳ := ℳ) S G ∧
      ∀ I, Ideal_d 𝕀 B R z I → Subset_d (ℳ := ℳ) S I → Subset_d (ℳ := ℳ) G I := by
  obtainₛ G, k := ⟪a ∈ B | ∀ I, Ideal_d(B, R, z, I) → S ⊆ I → a ∈ I⟫ using 𝕀
  refine ⟨G, ⟨fun a ha => ((k a).mp ha).1, (k z).mpr ⟨hz, fun _ h _ => h.2.1⟩,
    ?_, ?_⟩, fun a ha => (k a).mpr ⟨hS a ha, fun _ _ h => h a ha⟩,
    fun I hI hSI a ha => ((k a).mp ha).2 I hI hSI⟩
  · intro a b ha hb hab
    exact (k b).mpr ⟨hb, fun I hI hSI => hI.2.2.1 a b (((k a).mp ha).2 I hI hSI) hb hab⟩
  · intro a b c ha hb hc
    exact (k c).mpr ⟨hc.1, fun I hI hSI => hI.2.2.2 a b c
      (((k a).mp ha).2 I hI hSI) (((k b).mp hb).2 I hI hSI) hc⟩

end YesMetaZFC.SetTheory.BooleanZF
