import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Hull
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际源集合拥有的子集与函数

从 X 中分离 D 的全部源内部子集。差集与交集的封闭来自已有 rudimentary 闭包，
常值代表也在 X 内直接构造；不假定 X 包含全部背景子集或函数。
-/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Source_d (X D B : M.Domain) : Prop := ∀ A, M.mem A B ↔ M.mem A X ∧ M.MemberSubset A D

set_predicate source_native_d / source_m (X D B) in M satisfies source_native_sat_l :=
  ⟪B ⊆ X ∧ ∀ x3 ∈ X, x3 ∈ B ↔ x3 ⊆ D⟫

theorem source_delta_l {n} (X D B : Term n) : Formula.IsDelta0 (source_m X D B) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.atom ..)))

theorem source_sat_l {n} (ρ : Env M n) (X D B : Term n) : Formula.satisfies ρ (source_m X D B) ↔
    Source_d (X.eval ρ) (D.eval ρ) (B.eval ρ) := by
  simp only [source_m, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_weaken]
  exact ⟨fun ⟨sub, h⟩ A => ⟨fun ha => ⟨sub A ha, (h A (sub A ha)).mp ha⟩,
    fun ⟨ha, hd⟩ => (h A ha).mpr hd⟩,
    fun h => ⟨fun A ha => ((h A).mp ha).1, fun A ha => (h A).trans (and_iff_right ha)⟩⟩

theorem source_field_exists_l (hKP : M.Models KP) {X D} (hc : Rd_closed_d X) (hD : M.mem D X) :
    ∃ B, Source_d X D B ∧ Field_d D B := by
  let φ : Delta0UnarySchema 1 := { code := closedₛ Formula.subset .newest (.bound 1), delta0 := deltaₛ .atom _ _ _ }
  obtain ⟨B, hb⟩ := KP.separation_exists_d hKP φ ⟨fun _ => D, fun _ => D⟩ X
  have hB : Source_d X D B := fun A => (hb A).trans (and_congr_right fun _ => readₛ Formula.satisfies_subset_iff ..)
  refine ⟨B, hB, ⟨fun A hA => ((hB A).mp hA).2, (hB D).mpr ⟨hD, fun _ h => h⟩, ?_, ?_⟩⟩
  · intro A hA
    obtain ⟨C, hC⟩ := KP.difference_exists_d hKP A D
    have hCX := hc .diff D A D hD ((hB A).mp hA).1 hD C hC
    exact ⟨C, (hB C).mpr ⟨hCX, fun x hx => ((hC x).mp hx).1⟩, hC⟩
  · intro A C hA hC
    obtain ⟨T, hT⟩ := KP.difference_exists_d hKP C A
    have hTX := hc .diff A C D ((hB A).mp hA).1 ((hB C).mp hC).1 hD T hT
    obtain ⟨E, hE⟩ := KP.intersection_exists_d hKP A C
    have hEX := hc .diff A T D ((hB A).mp hA).1 hTX hD E (fun x => (hE x).trans (by
      change M.mem x A ∧ M.mem x C ↔ M.mem x A ∧ ¬ M.mem x T
      rw [hT x]
      exact ⟨fun ⟨ha, hb⟩ => ⟨ha, fun h => h.2 hb⟩,
        fun ⟨ha, hn⟩ => ⟨ha, Classical.byContradiction fun hb => hn ⟨ha, hb⟩⟩⟩))
    exact ⟨E, (hB E).mpr ⟨hEX, fun x hx => ((hB A).mp hA).2 x ((hE x).mp hx).1⟩, hE⟩

/-- 由单点集与乘积在源内构造任意常值代表。 -/
theorem source_constant_l (K : M.Models KP) {X D x : M.Domain} (c : Rd_closed_d X)
    (hD : M.mem D X) (hx : M.mem x X) :
    ∃ f, M.mem f X ∧ Fn0_d D X f ∧ ∀ i y, Rd_entry_d i y f ↔ M.mem i D ∧ y = x := by
  obtain ⟨S, hs⟩ := rd_fun_exists_l K .pair x x x
  have hS := c .pair x x x hx hx hx S hs
  obtain ⟨f, hF⟩ := rd_fun_exists_l K .prod D S D
  have hf := c .prod D S D hD hS hD f hF
  have sy y : M.mem y S ↔ y = x := (hs y).trans ⟨fun h => h.elim id id, Or.inl⟩
  have read i y : Rd_entry_d i y f ↔ M.mem i D ∧ y = x := by
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain_dep ⟨j, z, hj, hz, hp'⟩ := (hF p).mp hpf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp' hp
      exact ⟨hj, (sy z).mp hz⟩
    · rintro ⟨hi, e⟩
      subst y
      obtain ⟨p, hp⟩ := (kp_pair_l K).total i x
      exact ⟨p, hp, (hF p).mpr ⟨i, x, hi, (sy x).mpr rfl, hp⟩⟩
  refine ⟨f, hf, ⟨?_, fun i hi => ⟨x, hx, (read i x).mpr ⟨hi, rfl⟩⟩, ?_⟩, read⟩
  · intro p hp
    obtain_dep ⟨i, y, hi, hy, hpair⟩ := (hF p).mp hp
    exact ⟨i, hi, y, (sy y).mp hy ▸ hx, hpair⟩
  · exact fun i _ y _ z _ hy hz => ((read i y).mp hy).2.trans ((read i z).mp hz).2.symm

theorem source_function_l (hKP : M.Models KP) {X D} (hc : Rd_closed_d X) (hD : M.mem D X) :
    ∃ f, M.mem f X ∧ Fn0_d D X f :=
  (source_constant_l hKP hc hD hD).imp fun _ h => ⟨h.1, h.2.1⟩

end YesMetaZFC.SetTheory.FilterZF
