import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.Tactic.Witness.Standard

/-! # 单射原像保持有限误差 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fe_pull_d / fe_pull_m (f A U) in M using I :=
  ⟪∀ i, i ∈ U ↔ ∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(i, x, f)⟫

private set_predicate Fe_pull_at_d / fe_pull_at_m (f A i) in M using I :=
  ⟪∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(i, x, f)⟫

theoremₛ fe_pull_exists_l (h : M.Models ZF) {X Y f} (hf : M.IsSetFunctionFromTo I f X Y) (A : M.Domain) :
    ∃ U, Fe_pull_d I f A U := by
  obtainₛ U, hU := ⟪i ∈ X | Fe_pull_at_d(f, A, i)⟫ using I
  exact ⟨U, fun i => (hU i).trans (⟨And.right,
    fun ⟨x, hx, ix⟩ => ⟨hf.input_mem_of_pairMember ix, x, hx, ix⟩⟩)⟩

/-- 单射把原像交集嵌入给定有限覆盖。 -/
theoremₛ fe_pull_orth_l (h) {ω X Y f A B U V}
    (hf : M.IsSetInjectionFromTo I f X Y) (hu : Fe_pull_d I f A U) (hv : Fe_pull_d I f B V)
    (orth : Fe_orth_d I ω A B) : Fe_orth_d I ω U V := by
  obtain ⟨T, ht, cover⟩ := orth
  obtainₛ K, hk := ⟪z ∈ U | z ∈ V⟫
  obtainₛ g, hg := ⟪f ↾ K⟫ using I
  have sub i (hi : M.mem i K) : M.mem i X := by
    obtain ⟨x, _, ix⟩ := (hu i).mp ((hk i).mp hi).1
    exact hf.1.input_mem_of_pairMember ix
  have gt := hg.isSetFunctionFromTo hf.1 sub
  have inj : M.IsSetInjectionFromTo I g K T := ⟨⟨gt.1, gt.2.1, fun i hi => by
    obtain ⟨x, hx, ix⟩ := (hu i).mp ((hk i).mp hi).1
    obtain ⟨y, hy, iy⟩ := (hv i).mp ((hk i).mp hi).2
    have e := hf.1.1.2 i x y ix iy
    exact ⟨x, cover x hx (e.symm ▸ hy), (hg.2 i x).mpr ⟨hi, ix⟩⟩⟩,
    fun i j x ix jx => hf.2 i j x ((hg.2 i x).mp ix).2 ((hg.2 j x).mp jx).2⟩
  obtain ⟨n, hn, f, hf⟩ := ht
  exact ⟨K, ⟨n, hn, ZF.exists_compositionInjection h I inj hf⟩, fun i hi hj => (hk i).mpr ⟨hi, hj⟩⟩

/-- 双射的反向原像恰好是目标集内的原集合。 -/
theoremₛ fe_pull_inverse_l {X Y f g A U} (hf : M.IsSetBijectionFromTo I f X Y)
    (inv : ∀ i x, M.PairMember I x i g ↔ M.PairMember I i x f)
    (ay : M.MemberSubset A Y) (eq : Fe_pull_d I f A U) : Fe_pull_d I g U A := by
  intro x
  constructor
  · intro hx
    obtain ⟨i, _, ix⟩ := hf.2 x (ay x hx)
    exact ⟨i, (eq i).mpr ⟨x, hx, ix⟩, (inv i x).mpr ix⟩
  · rintro ⟨i, hi, xi⟩
    obtain ⟨y, hy, iy⟩ := (eq i).mp hi
    exact (hf.1.1.1.2 i y x iy ((inv i x).mp xi)) ▸ hy

end YesMetaZFC.SetTheory.Combinatorics
