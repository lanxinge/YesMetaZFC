import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction

/-! # 把后继界的一个序数实参移入原界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω e x y a b r n z t h u s ξ ζ K : M.Domain}

variable (k : M.Models KP) in
/-- 在 ξ 内给 ξ+1 留出一个位置。ξ 编成零，自然数右移，
其余坐标不动。只要求 ξ 包含所有自然数。 -/
set_predicate Rsu_slot_d / rsu_slot_m (ω ξ x y) in M using k,k.1 :=
  ⟪(y ∈ ω ∧ ((num0_sat_l[0] (y) ∧ Formula.satisfies_extensionalEq_iff_eq(x,ξ)) ∨
      (x ∈ ω ∧ KP.succ0_sat_l(y,x)))) ∨
    (y ∉ ω ∧ x ∈ ξ ∧ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

theoremₛ rsu_slot_delta_l {n} (ω ξ x y : Term n) : (rsu_slot_m ω ξ x y).IsDelta0 :=
  .disj (.conj (.mem ..) (.disj (.conj (num0_delta_l ..) (.atom ..))
    (.conj (.mem ..) (KP.succ0_delta_l ..)))) (.conj (.neg (.mem ..)) (.conj (.mem ..) (.atom ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

theoremₛ Rsu_slot_d.injective_l (a : Rsu_slot_d ω ξ x y) (b : Rsu_slot_d ω ξ z y) :
    x = z := by
  rcases a with ⟨yw,t⟩ | ⟨nw,_,rfl⟩
  · rcases b with ⟨_,u⟩ | ⟨no,_⟩
    · rcases t with ⟨zero,rfl⟩ | ⟨xw,s⟩ <;> rcases u with ⟨empty,rfl⟩ | ⟨_,r⟩
      · rfl
      · exact (zero _ r.predecessor_mem).elim
      · exact (empty _ s.predecessor_mem).elim
      exact s.predecessor_eq Z.1 (hw.members_areOrdinals k _ xw) r
    exact (no yw).elim
  exact b.elim (fun h => (nw h.1).elim) fun h => h.2.2.symm

theoremₛ rsu_slot_l (wk : M.MemberSubset ω ξ) (next : M.SuccessorOf ζ ξ)
    (xz : M.mem x ζ) : ∃ y, M.mem y ξ ∧ Rsu_slot_d ω ξ x y ∧ ∀ z, Rsu_slot_d ω ξ x z → y = z := by
  have nw : ¬ M.mem ξ ω := fun h => KP.mem_irrefl_d k _ (wk _ h)
  rcases (next _).mp xz with xi | same
  · have ne : x ≠ ξ := fun e => KP.mem_irrefl_d k _ (e ▸ xi)
    by_cases xw : M.mem x ω
    · haveₛ⟨y,s,yw⟩ := hw.1.2 _ xw
      refine ⟨y,wk _ yw,.inl ⟨yw,.inr ⟨xw,s⟩⟩,?_⟩
      rintro z (⟨_,⟨_,eq⟩ | ⟨_,r⟩⟩ | ⟨no,_,rfl⟩)
      · exact (ne eq).elim
      · exact Z.1.eq_of_same_members y z fun t => (s t).trans (r t).symm
      exact (no xw).elim
    refine ⟨x,xi,.inr ⟨xw,xi,rfl⟩,?_⟩
    rintro z (⟨_,⟨_,eq⟩ | ⟨yes,_⟩⟩ | ⟨_,_,eq⟩)
    · exact (ne eq).elim
    · exact (xw yes).elim
    exact eq
  obtain rfl := Z.1.eq_of_same_members x ξ same
  haveₛ⟨o,zero,ow⟩ := hw.1.1
  refine ⟨o,wk _ ow,.inl ⟨ow,.inl ⟨zero,rfl⟩⟩,?_⟩
  rintro z (⟨_,⟨empty,_⟩ | ⟨yes,_⟩⟩ | ⟨_,loop,_⟩)
  · exact num_unique_l Z.1 (show Num_d 0 o from zero) empty
  · exact (nw yes).elim
  exact (KP.mem_irrefl_d k _ loop).elim

end YesMetaZFC.SetTheory.InnerModel
