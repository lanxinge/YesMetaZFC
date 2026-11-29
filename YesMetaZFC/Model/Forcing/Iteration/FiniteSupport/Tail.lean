import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.Amalgamation
import YesMetaZFC.Model.Forcing.CCC.Predense
import YesMetaZFC.Model.Forcing.Iteration.Fusion.Countable
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 前缀之外的内部支撑大小

尾支撑用实际分离集合表示。可数个有限支撑条件的坐标并也在模型内部可数；
两个结论供有限大小归纳中的可数覆盖直接调用。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Row_tail_d / row_tail_m (α p D) in M :=
  ⟪∀ i, i ∈ D ↔ (∃ s, entry_sat_l(i, s, p)) ∧ ¬ i ∈ α⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_tail_bound_d / row_tail_bound_m (α p k) in M using I :=
  ⟪∃ D, row_tail_sat_l(α, p, D) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D, k)⟫


theorem row_tail_exists_l (hZF : M.Models ZF) (α p : M.Domain) : ∃ D, Row_tail_d α p D := by
  obtain ⟨S, hS⟩ := coord_exists_l M hZF p
  obtain ⟨D, hD⟩ := KP.difference_exists_d (ZF.modelsKP hZF) α S
  exact ⟨D, fun i => (hD i).trans (and_congr_left fun _ => hS i)⟩

/-- 把一个已有尾坐标移入新前缀，尾支撑大小严格减少一个。 -/
theorem row_tail_delete_l (hZF : M.Models ZF) {α β p n s i}
    (hs : M.SuccessorOf s n) (hαβ : M.MemberSubset α β) (hiβ : M.mem i β) (hiα : ¬ M.mem i α)
    (hi : ∃ v, Entry_d M i v p)
    (hp : Row_tail_bound_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α p s) :
    Row_tail_bound_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β p n := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain ⟨D, hD, hd⟩ := hp
  obtain ⟨E, hE⟩ := ZF.erase_set_l hZF i D
  obtain ⟨f, hf⟩ := ZF.delete_bound_l I hZF hs hd ((hD i).mpr ⟨hi, hiα⟩) hE
  obtain ⟨T, hT⟩ := row_tail_exists_l hZF β p
  obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I (show M.MemberSubset T E from fun j hj => by
    obtain ⟨hj, hjβ⟩ := (hT j).mp hj
    exact (hE j).mpr ⟨(hD j).mpr ⟨hj, fun hjα => hjβ (hαβ j hjα)⟩, fun he => hjβ (he ▸ hiβ)⟩)
  exact ⟨T, hT, ZF.exists_compositionInjection hZF I hg hf⟩

end YesMetaZFC.Model.Forcing.Internal
