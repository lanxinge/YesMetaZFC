import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部可数多值闭包

每个对象指定一个实际可数后继集合。幂集上的一步闭包由分离构造，沿模型的 ω
迭代并取并，得到包含任意可数种子的可数闭集。全过程使用内部函数图。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Cc_closed_d (F N : M.Domain) : Prop :=
  ∀ x Y, M.mem x N → M.PairMember I x Y F → M.MemberSubset Y N

set_predicate cc_closed_native_d / cc_closed_m[𝒞] (F N) in M using I satisfies cc_closed_native_sat_l :=
  ⟪∀ x2 ∈ N,  ∀ x3, Formula.satisfies_orderedPairMem_iff(x2, x3, F) → x3 ⊆ N⟫

theorem cc_closed_sat_l {n} (ρ : Env M n) (F N : Term n) :
    Formula.satisfies ρ (cc_closed_m 𝒞 F N) ↔ Cc_closed_d I (F.eval ρ) (N.eval ρ) := by
  simp only [cc_closed_m, Cc_closed_d, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_subset_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h x Y hx => h x hx Y, fun h x hx Y => h x Y hx⟩

set_predicate Cc_step_d / cc_step_m[𝒞] (F A C) in M using I :=
  ⟪∀ y, y ∈ C ↔ y ∈ A ∨ ∃ x Y, x ∈ A ∧ Formula.satisfies_orderedPairMem_iff(x, Y, F) ∧ y ∈ Y⟫

namespace ZFC
variable (hZFC : M.Models ZFC) {ω X P F} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P X) (hF : M.IsSetFunctionFromTo I F X P)
    (hval : ∀ x Y, M.PairMember I x Y F → M.CardinalLessOrEqual I Y ω)
include hZFC hω hP hF hval

omit hP in
/-- 一步闭包保持内部可数性。 -/
theorem cc_step_countable_l {A C} (hA : M.MemberSubset A X) (ha : M.CardinalLessOrEqual I A ω)
    (hC : Cc_step_d I F A C) : M.CardinalLessOrEqual I C ω := by
  let hZF := models_zf_l hZFC
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 1)) (.existsE
      (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3)) (.mem (.bound 1) .newest))) }
  have hφ x y : φ.denote ρ x y ↔ y = x ∨ ∃ Y, M.PairMember I x Y F ∧ M.mem y Y := by
    simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff]
    rfl
  apply countable_cover_l I hZFC hω φ ρ ha
  · intro x hx D hD
    obtain_dep ⟨Y, _, hxy⟩ := hF.2.2 x (hA x hx)
    obtain_dep ⟨T, hT⟩ := KP.exists_insert (ZF.modelsKP hZF) Y x
    obtain_dep ⟨f, hf⟩ := ZF.countable_insert_l I hZF hω (hval x Y hxy) hT
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I (show M.MemberSubset D T from fun y hy => by
      rcases (hφ x y).mp ((hD y).mp hy).2 with he | ⟨Z, hxz, hyz⟩
      · exact (hT y).mpr (Or.inr he)
      · exact (hT y).mpr (Or.inl (hF.1.2 x Z Y hxz hxy ▸ hyz)))
    exact ZF.exists_compositionInjection hZF I hg hf
  · intro y hy
    rcases (hC y).mp hy with hy | ⟨x, Y, hx, hxy, hyY⟩
    · exact ⟨y, hy, (hφ y y).mpr (Or.inl rfl)⟩
    · exact ⟨x, hx, (hφ x y).mpr (Or.inr ⟨Y, hxy, hyY⟩)⟩

/-- 内部可数多值函数的可数闭包真实存在；种子与闭包都是原模型中的集合。 -/
theorem cc_hull_l {A} (hA : M.MemberSubset A X) (ha : M.CardinalLessOrEqual I A ω) : ∃ N,
    M.MemberSubset A N ∧ M.MemberSubset N X ∧ M.CardinalLessOrEqual I N ω ∧ Cc_closed_d I F N := by
  let hZF := models_zf_l hZFC
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := { code := closedₛ cc_step_m 𝒞 (.bound 2) (.bound 1) .newest }
  have hφ C D : φ.denote ρ C D ↔ Cc_step_d I F C D := readₛ cc_step_sat_l I _ _ _ _
  have total C (hCP : M.mem C P) : ∃ D, φ.denote ρ C D := by
    let η := ρ.push C
    let ψ : UnarySchema 2 := {
      code := closedₛ .disj (.mem .newest (.bound 1)) (.existsE (.existsE
        (.conj (.mem (.bound 1) (.bound 3)) (.conj
          (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4)) (.mem (.bound 2) .newest))))) }
    obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF ψ η X
    refine ⟨D, (hφ C D).mpr (fun y => ?_)⟩
    rw [hD y]
    simp only [schema_read, ψ, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I]
    change (M.mem y X ∧ (M.mem y C ∨ ∃ x Y, M.mem x C ∧ M.PairMember I x Y F ∧ M.mem y Y)) ↔ _
    exact ⟨And.right, fun h => ⟨h.elim ((hP C).mp hCP y)
      (fun ⟨x, Y, _, hxy, hy⟩ => (hP Y).mp (hF.output_mem_of_pairMember hxy) y hy), h⟩⟩
  obtain_dep ⟨G, hG, hg⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := P) (target := P) total
    (fun C _ D E hD hE => hZF.1.eq_of_same_members D E (fun y => ((hφ C D).mp hD y).trans ((hφ C E).mp hE y).symm))
    (fun C D hC hD => (hP D).mpr (fun y hy => ((hφ C D).mp hD y).mp hy |>.elim ((hP C).mp hC y)
      (fun ⟨x, Y, _, hxy, hyY⟩ => (hP Y).mp (hF.output_mem_of_pairMember hxy) y hyY)))
  obtain_dep ⟨Q, hQ, hz, hs⟩ := iterate_l I hZF hω hG ((hP A).mpr hA)
  have step {i j C D} (hji : M.SuccessorOf j i) (hi : M.PairMember I i C Q) (hj : M.PairMember I j D Q) : Cc_step_d I F C D :=
    (hφ C D).mp ((hg C D).mp (hs i j C D hji hi hj)).2
  let η : Env M 2 := (⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push ω
  let ψ : UnarySchema 2 := {
    code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
      (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 2))) }
  have hψ i : ψ.denote η i ↔ ∀ C, M.PairMember I i C Q → M.CardinalLessOrEqual I C ω := by
    simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_cardinalLessOrEqual_iff I hZF.1]
    rfl
  have count : ∀ i, M.mem i ω → ∀ C, M.PairMember I i C Q → M.CardinalLessOrEqual I C ω := by
    apply hω.induction (fun i => ∀ C, M.PairMember I i C Q → M.CardinalLessOrEqual I C ω)
    · obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF ψ η ω
      exact ⟨D, fun i => (hD i).trans (and_congr_right fun _ => hψ i)⟩
    · intro e he C hC
      exact hQ.1.2 e A C (hz e he) hC ▸ ha
    · intro i hi ih j hji D hj
      obtain_dep ⟨C, hC, hiC⟩ := hQ.2.2 i hi
      exact cc_step_countable_l I hZFC hω hF hval ((hP C).mp hC) (ih C hiC) (step hji hiC hj)
  obtain_dep ⟨Y, hY⟩ := ZF.exists_range_of_setFunction hZF I hQ.1 hQ.2.1
  obtain_dep ⟨N, hN⟩ := KP.exists_union (ZF.modelsKP hZF) Y
  have hQY : M.IsSetFunctionFromTo I Q ω Y := ⟨hQ.1, hQ.2.1, fun i hi => by
    obtain_dep ⟨C, _, hC⟩ := hQ.2.2 i hi
    exact ⟨C, (hY C).mpr ⟨i, hC⟩, hC⟩⟩
  have hy : M.CardinalLessOrEqual I Y ω := surjection_bound_l I hZFC hQY (fun C hC => by
    obtain_dep ⟨i, hi⟩ := (hY C).mp hC
    exact ⟨i, hQ.input_mem_of_pairMember hi, hi⟩)
  obtain_dep ⟨e, he, _⟩ := hω.1.1
  refine ⟨N, fun x hx => (hN x).mpr ⟨A, (hY A).mpr ⟨e, hz e he⟩, hx⟩, ?_,
    countable_union_l I hZFC hω hy hN (fun C hC => ?_), ?_⟩
  · intro x hx
    obtain_dep ⟨C, hC, hxC⟩ := (hN x).mp hx
    obtain_dep ⟨i, hi⟩ := (hY C).mp hC
    exact (hP C).mp (hQ.output_mem_of_pairMember hi) x hxC
  · obtain_dep ⟨i, hi⟩ := (hY C).mp hC
    exact count i (hQ.input_mem_of_pairMember hi) C hi
  · intro x C hx hxC y hyC
    obtain_dep ⟨D, hD, hxD⟩ := (hN x).mp hx
    obtain_dep ⟨i, hi⟩ := (hY D).mp hD
    obtain_dep ⟨j, hji, hj⟩ := hω.1.2 i (hQ.input_mem_of_pairMember hi)
    obtain_dep ⟨E, _, hjE⟩ := hQ.2.2 j hj
    exact (hN y).mpr ⟨E, (hY E).mpr ⟨j, hjE⟩, (step hji hi hjE y).mpr (Or.inr ⟨x, C, hxD, hxC, hyC⟩)⟩

end ZFC
end YesMetaZFC.SetTheory
