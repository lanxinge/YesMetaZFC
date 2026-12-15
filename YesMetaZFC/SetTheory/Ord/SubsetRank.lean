import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 序数子集的秩及其初段 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Or_subset_rank_d / or_subset_rank_m (C τ r) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(τ) ∧ Formula.satisfies_isBijectionFromTo_iff(r,C,τ) ∧
    ∀ a i, Formula.satisfies_orderedPairMem_iff(a,i,r) →
      ∀ j, j ∈ i ↔ ∃ v ∈ C, v ∈ a ∧ Formula.satisfies_orderedPairMem_iff(v,j,r)⟫

/-- 成员关系的坍缩给出序数子集的规范秩。 -/
theoremₛ or_subset_rank_l (Z : M.Models ZF) {γ C} (go : M.IsOrdinal γ) (sub : M.MemberSubset C γ) :
    ∃ τ r, Or_subset_rank_d I C τ r := by
  obtain_dep ⟨R, τ, read, well, hτ⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I go sub
  have to := hτ.isOrdinal Z I well
  obtain_dep ⟨r, rc, rr⟩ := hτ
  have rb : M.IsSetBijectionFromTo I r C τ := ⟨⟨⟨rc.1, rc.2.1, fun a ac =>
    ((rc.2.1 a).mp ac).imp fun i ai => ⟨(rr i).mpr ⟨a, ai⟩, ai⟩⟩, rc.isSetInjective Z I well⟩,
    fun i hi => ((rr i).mp hi).imp fun a ai => ⟨(rc.2.1 a).mpr ⟨i, ai⟩, ai⟩⟩
  refine ⟨τ, r, to, rb, fun a i ai j => (rc.2.2.2 a (rb.1.1.input_mem_of_pairMember ai) i ai j).trans
    ⟨fun ⟨v, vc, va, vj⟩ => ⟨v, vc, ((read v a).mp va).2.2, vj⟩,
      fun ⟨v, vc, va, vj⟩ => ⟨v, vc, (read v a).mpr ⟨vc, rb.1.1.input_mem_of_pairMember ai, va⟩, vj⟩⟩⟩

private set_predicate Or_rank_diff_d / or_rank_diff_m (r s a) in M using I :=
  ⟪∃ i j, Formula.satisfies_orderedPairMem_iff(a,i,r) ∧ Formula.satisfies_orderedPairMem_iff(a,j,s) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

/-- 截取任意初段，段内各点在原子集中的秩不变。 -/
theoremₛ or_subset_rank_restrict_l (Z) {β C D τ σ r s a i j}
    (bo : M.IsOrdinal β) (cut : ∀ v, M.mem v D ↔ M.mem v C ∧ M.mem v β)
    (hr : Or_subset_rank_d I C τ r) (hs : Or_subset_rank_d I D σ s)
    (ar : M.PairMember I a i r) (as' : M.PairMember I a j s) : i = j := by
  let kp := ZF.modelsKP Z
  letₛ U := ⟪a ∈ β | Or_rank_diff_d(r, s, a)⟫ using I
  apply Classical.byContradiction
  intro ne
  have ad := hs.2.1.1.1.input_mem_of_pairMember as'
  obtain_dep ⟨b, bU, least⟩ := bo.least_eq_l Z.1 (fun v hv => ((hU v).mp hv).1)
    ⟨a, (hU a).mpr ⟨((cut a).mp ad).2, i, j, ar, as', ne⟩⟩
  obtain_dep ⟨bβ, k, l, bk, bl, kl⟩ := (hU b).mp bU
  have transfer {v k l} (vb : M.mem v b) (vr : M.PairMember I v k r) (vs : M.PairMember I v l s) : k = l :=
    Classical.byContradiction fun ne => (least v ((hU v).mpr ⟨bo.transitive b bβ v vb, k, l, vr, vs, ne⟩)).elim
      (fun eq => KP.mem_irrefl_d kp b (eq ▸ vb))
      (fun bv => KP.mem_irrefl_d kp b ((bo.mem bβ).transitive v vb b bv))
  apply kl (Z.1.eq_of_same_members k l fun t => ?_)
  refine (hr.2.2 b k bk t).trans ((Iff.intro ?_ ?_).trans (hs.2.2 b l bl t).symm)
  · rintro ⟨v, vc, vb, vt⟩
    have vd := (cut v).mpr ⟨vc, bo.transitive b bβ v vb⟩
    obtain_dep ⟨w, _, vw⟩ := hs.2.1.1.1.2.2 v vd
    exact ⟨v, vd, vb, (transfer vb vt vw).symm ▸ vw⟩
  · rintro ⟨v, vd, vb, vt⟩
    have vc := ((cut v).mp vd).1
    obtain_dep ⟨w, _, vw⟩ := hr.2.1.1.1.2.2 v vc
    exact ⟨v, vc, vb, transfer vb vw vt ▸ vw⟩

private set_predicate Or_rank_above_d / or_rank_above_m (r a) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(a,i,r) ∧ a ∈ i⟫

/-- 序数子集中的规范秩逐点不超过原坐标，因而整个序型不超过环境序数。 -/
theoremₛ or_subset_rank_below_l (Z) {γ C τ r} (go sub) (rank : Or_subset_rank_d I C τ r) :
    (∀ a i, M.PairMember I a i r → i = a ∨ M.mem i a) ∧ M.MemberSubset τ γ := by
  let kp := ZF.modelsKP Z
  let rf := rank.2.1.1.1
  letₛ U := ⟪x ∈ C | Or_rank_above_d(r, x)⟫ using I
  have no : ¬ ∃ x, M.mem x U := by
    intro ne
    obtain_dep ⟨a, au, least⟩ := go.least_eq_l Z.1 (fun x hx => sub x ((hU x).mp hx).1) ne
    obtain_dep ⟨ac, i, ai, ha⟩ := (hU a).mp au
    obtain_dep ⟨b, bc, ba, br⟩ := (rank.2.2 a i ai a).mp ha
    exact (least b ((hU b).mpr ⟨bc, a, br, ba⟩)).elim
      (fun e => KP.mem_irrefl_d kp a (e.symm ▸ ba))
      (fun h => KP.mem_irrefl_d kp a ((go.mem (sub a ac)).transitive b ba a h))
  have le a i (ai : M.PairMember I a i r) : i = a ∨ M.mem i a :=
    (KP.ordinal_trichotomy_l kp (rank.1.mem (rf.output_mem_of_pairMember ai))
      (go.mem (sub a (rf.input_mem_of_pairMember ai)))).elim Or.inl fun h =>
      Or.inr (h.resolve_right fun h => no ⟨a, (hU a).mpr ⟨rf.input_mem_of_pairMember ai, i, ai, h⟩⟩)
  exact ⟨le, fun i hi => by
    obtain_dep ⟨a, ac, ai⟩ := rank.2.1.2 i hi
    exact (le a i ai).elim (fun e => e.symm ▸ sub a ac) (go.transitive a (sub a ac) i)⟩
end YesMetaZFC.SetTheory

