import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputWord

/-! # 把有限赋值分到两段高槽
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω c e j d i x y a b V z h v w v' w' J W h' K l : M.Domain}

variable (e : Extensional M) in
set_predicate Rp_live_d / rp_live_m (l i j) in M using e :=
  ⟪j ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(j,i)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 两段不相交的高槽。原赋值的实参和更新位置放在 d 以前，
其余位置放在 d 之后，使填充操作自动给出默认参数。 -/
theoremₛ rp_slots_l (hw : M.IsOmega ω) (bw : M.mem b ω) (l i : M.Domain) :
    ∃ d e J, M.mem d ω ∧ M.mem e ω ∧ Sbc_slots_d b e J ∧
      ∀ j h, Rd_entry_d j h J → (M.mem h d ↔ Rp_live_d l i j) := by
  haveₛ⟨d,V,dw,lo⟩ := sbc_slots_l Z hw bw
  haveₛ⟨e,W,ew,hi⟩ := sbc_slots_l Z hw dw
  have v := (co_inj0_iff_l k).mp lo.2.1
  have w := (co_inj0_iff_l k).mp hi.2.1
  obtainₛ (point) J,fn,read := ⟪j ∈ b ↦ h ∈ e |
    (Rp_live_d(l,i,j) ∧ rd_entry0_sat_l(j,h,V)) ∨ (¬ Rp_live_d(l,i,j) ∧ rd_entry0_sat_l(j,h,W))⟫ using I
  case value =>
    intro j jb
    by_cases test : Rp_live_d l i j
    · haveₛ⟨h,hd,jh⟩ := v.1.2.2 _ jb
      exact ⟨h,hi.1 _ hd,.inl ⟨test,jh⟩,fun z h' =>
        v.1.1.2 _ _ _ jh (h'.resolve_right (fun h => h.1 test)).2⟩
    haveₛ⟨h,he,jh⟩ := w.1.2.2 _ (lo.1 _ jb)
    exact ⟨h,he,.inr ⟨test,jh⟩,fun z h' =>
      w.1.1.2 _ _ _ jh (h'.resolve_left (fun h => test h.1)).2⟩
  have inj : M.IsSetInjectionFromTo I J b e := by
    refine ⟨fn,?_⟩
    intro x y h xh yh
    rcases ((read x h).mp xh).2 with a | a <;> rcases ((read y h).mp yh).2 with c | c
    · exact v.2 _ _ _ a.2 c.2
    · exact ((hi.fresh_l c.2).2.2 (lo.fresh_l a.2).2.1).elim
    · exact ((hi.fresh_l a.2).2.2 (lo.fresh_l c.2).2.1).elim
    · exact w.2 _ _ _ a.2 c.2
  refine ⟨d,e,J,dw,ew,⟨fun _ h => hi.1 _ (lo.1 _ h),(co_inj0_iff_l k).mpr inj,?_⟩,?_⟩
  · intro j _ h _ jh
    rcases ((read j h).mp jh).2 with v' | w'
    · exact (lo.fresh_l v'.2).2.2
    exact fun hb => (hi.fresh_l w'.2).2.2 (lo.1 _ hb)
  intro j h jh
  rcases ((read j h).mp jh).2 with a | a
  · exact iff_of_true (lo.fresh_l a.2).2.1 a.1
  exact iff_of_false (hi.fresh_l a.2).2.2 a.1

end YesMetaZFC.SetTheory.InnerModel
