import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # 闭集的通用截面与解析集的对角线论证

全部依赖限于 Mathlib。供无段数限制以及有段数限制的两种重排和集使用。
-/

open MeasureTheory Filter Topology

namespace YesMetaZFC.PeakLimits
noncomputable section

abbrev Baire := ℕ → ℕ
abbrev Input := Baire × Baire

/-- 对任意可数基空间的全体闭集作一致编码。 -/
theorem universal_closed_l (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ K : Set (Baire × X), IsClosed K ∧
      ∀ C : Set X, IsClosed C → ∃ r : Baire, ∀ x, (r,x) ∈ K ↔ x ∈ C := by
  classical
  obtain ⟨B,count,_,base⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := Set.countable_coe_iff.mpr count
  obtain ⟨idx,inj⟩ := Countable.exists_injective_nat B
  let U (v : B) := {p : Baire × X | p.1 (idx v) = 1} ∩ (Prod.snd ⁻¹' v.val)
  have openU (v : B) : IsOpen (U v) := by
    apply IsOpen.inter
    · have cont : Continuous (fun p : Baire × X => p.1 (idx v)) :=
        (continuous_apply _).comp continuous_fst
      exact (isOpen_discrete ({1} : Set ℕ)).preimage cont
    exact (base.isOpen v.property).preimage continuous_snd
  refine ⟨(⋃ v, U v)ᶜ,(isOpen_iUnion openU).isClosed_compl,fun C closed => ?_⟩
  let bit (v : B) : ℕ := if v.val ⊆ Cᶜ then 1 else 0
  let code : Baire := Function.extend idx bit (fun _ => 0)
  have key v : code (idx v) = 1 ↔ v.val ⊆ Cᶜ := by
    rw [show code (idx v) = bit v from inj.extend_apply _ _ _]
    simp [bit]
  refine ⟨code,fun x => ⟨fun h => ?_,fun h q => ?_⟩⟩
  · by_contra no
    obtain ⟨v,z,a,d⟩ := base.exists_subset_of_mem_open
      (show x ∈ Cᶜ from no) closed.isOpen_compl
    exact h (Set.mem_iUnion.mpr ⟨⟨v,z⟩,(key _).mpr d,a⟩)
  obtain ⟨v,e,d⟩ := Set.mem_iUnion.mp q
  exact (key v).mp e d h

theorem universal_analytic_l :
    ∃ U : Set Input, AnalyticSet U ∧
      ∀ A : Set Baire, AnalyticSet A → ∃ c : Baire, ∀ x, (c,x) ∈ U ↔ x ∈ A := by
  obtain ⟨K,closed,all⟩ := universal_closed_l (Baire × Baire)
  let code (z : Input × Baire) := (z.1.1,(z.1.2,z.2))
  have con : Continuous code :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let U := Prod.fst '' (code ⁻¹' K)
  have sec c x : (c,x) ∈ U ↔ ∃ y, (c,(x,y)) ∈ K := by
    constructor
    · rintro ⟨⟨z,y⟩,a,w⟩
      change z = (c,x) at w
      subst z
      exact ⟨y,a⟩
    rintro ⟨y,z⟩
    exact ⟨((c,x),y),z,rfl⟩
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Input × Baire) := inferInstance
  have : TopologicalSpace.SeparableSpace (Input × Baire) := inferInstance
  refine ⟨U,(closed.preimage con).analyticSet.image_of_continuous continuous_fst,fun A h => ?_⟩
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,v,rfl⟩
  · obtain ⟨c,y⟩ := all ∅ isClosed_empty
    refine ⟨c,fun x => ?_⟩
    simp [sec,y]
  obtain ⟨c,y⟩ := all {z | f z.2 = z.1} (isClosed_eq (v.comp continuous_snd) continuous_fst)
  refine ⟨c,fun x => ?_⟩
  simp only [sec,y,Set.mem_ofPred_eq,Set.mem_range]

def Universal_l (U : Set Input) := ∀ A : Set Baire,
  AnalyticSet A → ∃ c : Baire, ∀ x, (c,x) ∈ U ↔ x ∈ A

theorem diagonal_l {U : Set Input} (h : Universal_l U) : ¬ MeasurableSet U := by
  intro b
  have d : Continuous (fun x : Baire => (x,x)) := continuous_id.prodMk continuous_id
  obtain ⟨c,v⟩ := h _ ((b.preimage d.measurable).compl.analyticSet)
  have z : (c,c) ∈ U ↔ (c,c) ∉ U := v c
  exact not_iff_self z.symm

end
end YesMetaZFC.PeakLimits
