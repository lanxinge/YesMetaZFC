import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedRules
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageMatrix

/-! # 比较条目时消去查询界常量
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a b A n z t h D p v w α B T G τ : M.Domain}
variable {θ K l : M.Domain}

/-- 条目本身已经给出所有实参。比较成功阶段时可量化
任一包含这些实参的序数，不把外部界 a 当成公式常量。 -/
def Rz_ask_d (l : M.Models KP) (ω c X p w z : M.Domain) : Prop :=
  ∃ b, M.mem b X ∧ M.IsOrdinal b ∧ Rst_ask_d l ω c X b p w z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z
theoremₛ rz_ask_iff_l (hw : M.IsOmega ω) (ax : M.mem a X) (od : M.IsOrdinal a)
    (scope : Rth_scope_d ω a z) :
    Rz_ask_d k ω c X p w z ↔ Rst_ask_d k ω c X a p w z := by
  refine ⟨?_,fun t => ⟨a,ax,od,t⟩⟩
  rintro ⟨b,_,ob,v,vx,tag,row⟩
  refine ⟨v,vx,tag,?_⟩
  rcases KP.ordinal_trichotomy_l k od ob with rfl | lt | gt
  · exact row
  · exact (rth_row_restrict_l Z hw (ob.transitive _ lt)).mpr ⟨row,scope⟩
  exact ((rth_row_restrict_l Z hw (od.transitive _ gt)).mp row).1

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw oa lx hs cl

theoremₛ rz_matrix_l : Rp_form_d hs (l := 4)
    (fun v => Rst_ask_d k ω c X (v 2) (v 3) (v 0) (v 1)) := by
  haveₛ⟨φ,s1,hc,read⟩ := rst_ask_formula_l Z hw
  exact ⟨φ,s1,hc,read oa lx hs cl⟩

theoremₛ rz_ask_l (px : M.mem p X) :
    Rz_form_d hs ω p (l := 2) (fun v => Rz_ask_d k ω c X p (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  have nat := ja_nat_subset_l Z hw lx px
  have ord : Rp_form_d hs (l := 5) (fun v => M.IsOrdinal (v 0)) :=
    rp_delta_l Z hs tr (set! (a _ _ _ _) ⟪⌜KP.ord0_m⌝ₚ(a)⟫) (KP.ord0_delta_l ..)
      (by closedₛ) (fun _ => KP.ord0_sat_l k ..)
  let arg : Fin 4 → Fin 5 := fun i => [3,4,0,2].get i
  have test := (rp_closed_l hs).conj ord ((rp_closed_l hs).rename (rz_matrix_l Z hw oa lx hs cl) arg)
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  exact ⟨o,nat _ ow,ZF.finite_empty_l I Z hw empty,fun _ h => (empty _ h).elim,
    _,(rp_closed_l hs).ex test,fun _ _ => Iff.rfl⟩

/-- 正确表的一个条目是本级纯问题。 -/
theoremₛ Rk_prev_d.fixed_line_l {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
    (p : M.Domain) :
    Rz_def_d hs ω p g (n := 3) (fun v => Rk_line_d k ω c X g (v 1) (v 2) (v 0)) := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have nat := ja_nat_subset_l Z hw lx xx
  cases g with
  | one =>
    haveₛ⟨φ,pr,hc,read⟩ := ra_mc_formula_l Z hw
    have pure : Rp_form_d hs (l := 3) (fun v => Ra_mc_row_d k ω c X (v 1) (v 2) (v 0)) :=
      ⟨φ,pr,hc,read oa lx hs cl⟩
    exact pure.fixed_l Z hw nat
  | step _ _ G τ =>
    haveₛ⟨_,stage⟩ := prior.ready
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    have low : M.MemberSubset τ X := fun _ h => sub _ ((height _).mp h).1
    refine ⟨_,(rz_matrix_l Z hw oa lx hs cl).fixed_l Z hw nat,fun v inside => ?_⟩
    haveₛ⟨T,tab⟩ := rth_positive_exists_l Z hw c X G τ (v 1) (v 2)
    refine Iff.trans ?_ (tab.ask_l Z cl.1 low (inside 2))
    exact ⟨fun ⟨_,other,h⟩ => Rth_positive_d.unique_l other tab ▸ h,fun h => ⟨T,tab,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
