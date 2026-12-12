import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 后继基数上短平方序列的无贯穿性 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_square_thread_d / oc_square_thread_m (ν F D) in M using I :=
  ⟪Oc_club_d(ν, D) ∧ ∀ β ∈ ν, Oc_acc_d(D, β) →
    ∃ C, Formula.satisfies_orderedPairMem_iff(β, C, F) ∧ ∀ x, x ∈ C ↔ x ∈ D ∧ x ∈ β⟫

set_predicate Oc_card_square_d / oc_card_square_m (ℓ ν F) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(F) ∧
    (∀ β ∈ ν, Formula.satisfies_isLimitOrdinal_iff(β) → ∃ C, Formula.satisfies_orderedPairMem_iff(β, C, F)) ∧
    (∀ β C, Formula.satisfies_orderedPairMem_iff(β, C, F) →
      Oc_club_d(β, C) ∧ ∃ θ r, θ ⊆ ℓ ∧ Or_subset_rank_d(C, θ, r)) ∧
    ∀ γ ∈ ν, ∀ C, Formula.satisfies_orderedPairMem_iff(γ, C, F) → ∀ β ∈ γ, Oc_acc_d(C, β) →
      ∃ D, Formula.satisfies_orderedPairMem_iff(β, D, F) ∧ ∀ x, x ∈ D ↔ x ∈ C ∧ x ∈ β⟫

/-- 正则基数上的闭无界集具有该基数的序型。 -/
theorem oc_club_rank_l (h : M.Models ZF) {ν D} (vr : M.IsRegularCardinal I ν) (dd : Oc_club_d ν D) :
    ∃ r, Or_subset_rank_d I D ν r := by
  let vo := vr.isCardinal.1
  obtain ⟨θ, r, rank⟩ := or_subset_rank_l I h vo dd.1.1
  have sub := (or_subset_rank_below_l I h vo dd.1.1 rank).2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP h) rank.1 vo with eq | lt | gt
  · exact ⟨r, eq ▸ rank⟩
  · obtain ⟨b, bv, upper⟩ := (ZF.small_subset_bounded_l I h vr dd.1.1 lt ⟨r, rank.2.1.1⟩).exists_bound
    obtain ⟨x, xd, bx⟩ := dd.2 b bv
    exact ((upper x xd).elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP h) x (eq ▸ bx))
      (fun xb => KP.mem_irrefl_d (ZF.modelsKP h) x ((vo.mem (dd.1.1 x xd)).transitive b bx x xb))).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP h) ν (sub ν gt)).elim

/-- 闭无界集的非零极限秩恰落在一个积点上。 -/
theorem oc_club_rank_acc_l (h : M.Models ZF) {ν D r β η} (vo : M.IsOrdinal ν)
    (dd : Oc_club_d ν D) (rank : Or_subset_rank_d I D ν r) (be : M.PairMember I β η r)
    (lim : M.IsLimitOrdinal η) : Oc_acc_d D β := by
  let K := ZF.modelsKP h
  let rf := rank.2.1.1.1
  have bo := vo.mem (dd.1.1 β (rf.input_mem_of_pairMember be))
  obtain ⟨R, rr⟩ := KP.intersection_exists_d K D β
  have later x (xr : M.mem x R) : ∃ y, M.mem y R ∧ M.mem x y := by
    obtain ⟨xd, xb⟩ := (rr x).mp xr
    obtain ⟨i, iv, xi⟩ := rf.2.2 x xd
    obtain ⟨j, je, ij⟩ := lim.2.2 i ((rank.2.2 β η be i).mpr ⟨x, xd, xb, xi⟩)
    obtain ⟨y, yd, yb, yj⟩ := (rank.2.2 β η be j).mp je
    obtain ⟨x', _, x'y, x'i⟩ := (rank.2.2 y j yj i).mp ij
    exact ⟨y, (rr y).mpr ⟨yd, yb⟩, rank.2.1.1.2 x' x i x'i xi ▸ x'y⟩
  obtain ⟨U, uu⟩ := KP.exists_union K R
  have uβ : M.MemberSubset U β := fun x xu =>
    ((uu x).mp xu).elim fun y ⟨yr, xy⟩ => bo.transitive y ((rr y).mp yr).2 x xy
  have uo := bo.of_transitive_subset uβ (fun y yu x xy => by
    obtain ⟨z, zr, yz⟩ := (uu y).mp yu
    exact (uu x).mpr ⟨z, zr, (bo.mem ((rr z).mp zr).2).transitive y yz x xy⟩)
  have into x (xr : M.mem x R) : M.mem x U := by
    obtain ⟨y, yr, xy⟩ := later x xr
    exact (uu x).mpr ⟨y, yr, xy⟩
  have acc : Oc_acc_d D U := by
    obtain ⟨i, ie⟩ := lim.2.1
    obtain ⟨x, xd, xb, _⟩ := (rank.2.2 β η be i).mp ie
    exact ⟨⟨x, into x ((rr x).mpr ⟨xd, xb⟩), xd⟩, fun z zu => by
      obtain ⟨y, yr, zy⟩ := (uu z).mp zu
      exact ⟨y, into y yr, zy, ((rr y).mp yr).1⟩⟩
  rcases KP.ordinal_trichotomy_l K uo bo with eq | ub | bu
  · exact eq ▸ acc
  · have ud := dd.1.2 U (vo.transitive β (dd.1.1 β (rf.input_mem_of_pairMember be)) U ub) acc
    exact (KP.mem_irrefl_d K U (into U ((rr U).mpr ⟨ud, ub⟩))).elim
  · exact (KP.mem_irrefl_d K β (uβ β bu)).elim

/-- 即使外部宇宙增加了闭无界集，保持真实后继基数的短平方序列仍不可能获得贯穿。 -/
theorem oc_card_square_no_thread_l (Z : M.Models ZFC) {ω ℓ ν F D} (hw : M.IsOmega ω)
    (li : M.IsInfiniteCardinal I ω ℓ) (sc : M.IsCardinalSuccessor I ν ℓ)
    (short : ∀ β C, M.PairMember I β C F → ∃ θ r, M.MemberSubset θ ℓ ∧ Or_subset_rank_d I C θ r) :
    ¬ Oc_square_thread_d I ν F D := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let vr := ZFC.cardinal_succ_regular_l I Z hw li sc
  have wv := ((ZF.omega_cardinal_l I h hw).eq_or_mem_of_cardinalLessOrEqual h I li.1 li.2).elim
    (fun e => e.symm ▸ sc.2.1) (sc.1.1.transitive ℓ sc.2.1 ω)
  intro thread
  obtain ⟨η, _, lim, le, ev, _⟩ := ZF.oa_omega_bound_l h I hw vr.isLimitOrdinal vr wv sc.2.1
  obtain ⟨r, rank⟩ := oc_club_rank_l I h vr thread.1
  obtain ⟨β, bd, be⟩ := rank.2.1.2 η ev
  have bv := thread.1.1.1 β bd
  obtain ⟨C, bc, cut⟩ := thread.2 β bv (oc_club_rank_acc_l I h sc.1.1 thread.1 rank be lim)
  obtain ⟨θ, s, tl, rC⟩ := short β C bc
  obtain ⟨a, ad, ab, ar⟩ := (rank.2.2 β η be ℓ).mp le
  have ac := (cut a).mpr ⟨ad, ab⟩
  obtain ⟨i, it, ai⟩ := rC.2.1.1.1.2.2 a ac
  have eq := or_subset_rank_restrict_l I h (sc.1.1.mem bv) cut rank rC ar ai
  exact KP.mem_irrefl_d K ℓ (eq.symm ▸ tl i it)

end YesMetaZFC.SetTheory.Ideal
