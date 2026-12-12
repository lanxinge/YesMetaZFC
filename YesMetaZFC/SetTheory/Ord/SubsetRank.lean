import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Notation.Predicate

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
theorem or_subset_rank_l (Z : M.Models ZF) {γ C} (go : M.IsOrdinal γ) (sub : M.MemberSubset C γ) :
    ∃ τ r, Or_subset_rank_d I C τ r := by
  obtain ⟨R,τ,read,well,hτ⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I go sub
  have to := hτ.isOrdinal Z I well
  obtain ⟨r,rc,rr⟩ := hτ
  have rb : M.IsSetBijectionFromTo I r C τ := ⟨⟨⟨rc.1,rc.2.1,fun a ac =>
    ((rc.2.1 a).mp ac).imp fun i ai => ⟨(rr i).mpr ⟨a,ai⟩,ai⟩⟩,rc.isSetInjective Z I well⟩,
    fun i hi => ((rr i).mp hi).imp fun a ai => ⟨(rc.2.1 a).mpr ⟨i,ai⟩,ai⟩⟩
  refine ⟨τ,r,to,rb,fun a i ai j => ?_⟩
  exact (rc.2.2.2 a (rb.1.1.input_mem_of_pairMember ai) i ai j).trans
    ⟨fun ⟨v,vc,va,vj⟩ => ⟨v,vc,((read v a).mp va).2.2,vj⟩,
      fun ⟨v,vc,va,vj⟩ => ⟨v,vc,(read v a).mpr ⟨vc,rb.1.1.input_mem_of_pairMember ai,va⟩,vj⟩⟩

private set_predicate Or_rank_diff_d / or_rank_diff_m (r s a) in M using I :=
  ⟪∃ i j, Formula.satisfies_orderedPairMem_iff(a,i,r) ∧ Formula.satisfies_orderedPairMem_iff(a,j,s) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

/-- 截取任意初段，段内各点在原子集中的秩不变。 -/
theorem or_subset_rank_restrict_l (Z : M.Models ZF) {β C D τ σ r s a i j}
    (bo : M.IsOrdinal β) (cut : ∀ v, M.mem v D ↔ M.mem v C ∧ M.mem v β)
    (hr : Or_subset_rank_d I C τ r) (hs : Or_subset_rank_d I D σ s)
    (ar : M.PairMember I a i r) (as' : M.PairMember I a j s) : i = j := by
  let φ : UnarySchema 2 := {code := closedₛ (or_rank_diff_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 2 := (⟨fun _ => r,fun _ => r⟩ : Env M 1).push s
  have read a : φ.denote ρ a ↔ Or_rank_diff_d I r s a := readₛ or_rank_diff_sat_l I Z.1 ..
  obtain ⟨U,u⟩ := ZF.separation_exists_d Z φ ρ β
  have view a : M.mem a U ↔ M.mem a β ∧ Or_rank_diff_d I r s a :=
    (u a).trans (and_congr_right fun _ => read a)
  apply Classical.byContradiction
  intro ne
  have ad := hs.2.1.1.1.input_mem_of_pairMember as'
  obtain ⟨b,bU,least⟩ := bo.least_eq_l Z.1 (fun v hv => ((view v).mp hv).1)
    ⟨a,(view a).mpr ⟨((cut a).mp ad).2,i,j,ar,as',ne⟩⟩
  obtain ⟨bβ,k,l,bk,bl,kl⟩ := (view b).mp bU
  have transfer {v k l} (vb : M.mem v b) (vr : M.PairMember I v k r) (vs : M.PairMember I v l s) : k = l :=
    Classical.byContradiction fun ne => (least v ((view v).mpr ⟨bo.transitive b bβ v vb,k,l,vr,vs,ne⟩)).elim
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) b (eq ▸ vb))
      (fun bv => KP.mem_irrefl_d (ZF.modelsKP Z) b ((bo.mem bβ).transitive v vb b bv))
  apply kl (Z.1.eq_of_same_members k l fun t => ?_)
  refine (hr.2.2 b k bk t).trans ((Iff.intro ?_ ?_).trans (hs.2.2 b l bl t).symm)
  · rintro ⟨v,vc,vb,vt⟩
    have vd := (cut v).mpr ⟨vc,bo.transitive b bβ v vb⟩
    obtain ⟨w,_,vw⟩ := hs.2.1.1.1.2.2 v vd
    exact ⟨v,vd,vb,(transfer vb vt vw).symm ▸ vw⟩
  · rintro ⟨v,vd,vb,vt⟩
    have vc := ((cut v).mp vd).1
    obtain ⟨w,_,vw⟩ := hr.2.1.1.1.2.2 v vc
    exact ⟨v,vc,vb,transfer vb vw vt ▸ vw⟩


private set_predicate Or_rank_above_d / or_rank_above_m (r a) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(a,i,r) ∧ a ∈ i⟫

/-- 序数子集中的规范秩逐点不超过原坐标，因而整个序型不超过环境序数。 -/
theorem or_subset_rank_below_l (Z : M.Models ZF) {γ C τ r} (go : M.IsOrdinal γ)
    (sub : M.MemberSubset C γ) (rank : Or_subset_rank_d I C τ r) :
    (∀ a i, M.PairMember I a i r → i = a ∨ M.mem i a) ∧ M.MemberSubset τ γ := by
  let kp := ZF.modelsKP Z
  let rf := rank.2.1.1.1
  let φ : UnarySchema 1 := {code := closedₛ (or_rank_above_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => r,fun _ => r⟩
  have sat x : φ.denote ρ x ↔ Or_rank_above_d I r x := readₛ or_rank_above_sat_l I ..
  obtain ⟨U,uu⟩ := ZF.separation_exists_d Z φ ρ C
  have bad x := (uu x).trans (and_congr_right fun _ => sat x)
  have no : ¬ ∃ x, M.mem x U := by
    intro ne
    obtain ⟨a,au,least⟩ := go.least_eq_l Z.1 (fun x hx => sub x ((bad x).mp hx).1) ne
    obtain ⟨ac,i,ai,ha⟩ := (bad a).mp au
    obtain ⟨b,bc,ba,br⟩ := (rank.2.2 a i ai a).mp ha
    have bu := (bad b).mpr ⟨bc,a,br,ba⟩
    exact (least b bu).elim (fun e => KP.mem_irrefl_d kp a (e.symm ▸ ba))
      (fun h => KP.mem_irrefl_d kp a ((go.mem (sub a ac)).transitive b ba a h))
  have le a i (ai : M.PairMember I a i r) : i = a ∨ M.mem i a :=
    (KP.ordinal_trichotomy_l kp (rank.1.mem (rf.output_mem_of_pairMember ai))
      (go.mem (sub a (rf.input_mem_of_pairMember ai)))).elim Or.inl (fun h =>
      Or.inr (h.resolve_right (fun h => no ⟨a,(bad a).mpr ⟨rf.input_mem_of_pairMember ai,i,ai,h⟩⟩)))
  exact ⟨le,fun i hi => by
    obtain ⟨a,ac,ai⟩ := rank.2.1.2 i hi
    exact (le a i ai).elim (fun e => e.symm ▸ sub a ac) (go.transitive a (sub a ac) i)⟩
end YesMetaZFC.SetTheory

