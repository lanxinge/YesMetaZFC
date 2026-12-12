import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 无限自然数集的后继点 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bg_next_d / bg_next_m (S i j) in M :=
  ⟪j ∈ S ∧ i ∈ j ∧ ∀ t ∈ S, i ∈ t → t ∉ j⟫

theorem bg_next_l (Z : M.Models ZF) {ω S} (hω : M.IsOmega ω)
    (hS : M.MemberSubset S ω) (inf : ¬ Finite_d I ω S) :
    ∀ i, M.mem i ω → ∃ j, Bg_next_d S i j := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  intro i hi
  obtain ⟨b, hb, hbω⟩ := hω.1.2 i hi
  have ne : ∃ j, M.mem j S ∧ M.mem i j := by
    apply Classical.byContradiction
    intro h
    apply inf ((fe_fin_iff_bound_l I Z hω hS).mpr ⟨b, hbω, fun j hj => ?_⟩)
    rcases o.compare_eq_l Z.1 hi (hS j hj) with e | h₁ | h₂
    · exact e ▸ hb.predecessor_mem
    · exact (h ⟨j, hj, h₁⟩).elim
    · exact (hb j).mpr (Or.inl h₂)
  let φ : UnarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 2)) (.mem (.bound 1) .newest)}
  let ρ := (⟨fun _ => S, fun _ => S⟩ : Env M 1).push i
  have sat j : φ.denote ρ j ↔ M.mem j S ∧ M.mem i j := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    rfl
  obtain ⟨j, hj, h⟩ := ne
  obtain ⟨k, _, hk, min⟩ := ZF.ordinal_min_l Z φ ρ (o.mem (hS j hj)) ((sat j).mpr ⟨hj, h⟩)
  exact ⟨k, ((sat k).mp hk).1, ((sat k).mp hk).2, fun t ht hit htk => min t htk ((sat t).mpr ⟨ht, hit⟩)⟩

/-- 每个自然数送到无限集中的下一个点。 -/
theorem bg_next_function_l (h : M.Models ZF) {ω S} (hw : M.IsOmega ω)
    (sw : M.MemberSubset S ω) (si : ¬ Finite_d I ω S) :
    ∃ f, M.IsSetFunctionFromTo I f ω ω ∧ ∀ i j, M.PairMember I i j f ↔ Bg_next_d S i j := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  let φ : BinarySchema 1 := {code := closedₛ (bg_next_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  have sat i j : φ.denote ρ i j ↔ Bg_next_d S i j := readₛ bg_next_sat_l ..
  obtain ⟨f, hf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω)
    (fun i hi => (bg_next_l I h hw sw si i hi).imp fun j hj => (sat i j).mpr hj)
    (fun i _ j k hj hk => by
      obtain ⟨hj, ij, jm⟩ := (sat i j).mp hj
      obtain ⟨hk, ik, km⟩ := (sat i k).mp hk
      exact (o.compare_eq_l h.1 (sw j hj) (sw k hk)).elim id
        (fun e => (e.elim (fun jk => km j hj ij jk) (fun kj => jm k hk ik kj)).elim))
    (fun i j _ hj => sw j ((sat i j).mp hj).1)
  exact ⟨f, hf, fun i j => (read i j).trans ⟨fun h => (sat i j).mp h.2, fun h =>
    ⟨o.transitive j (sw j h.1) i h.2.1, (sat i j).mpr h⟩⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
