import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundEntry
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundParameter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedAsk
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedRules

/-! # 将后继界的一次查询还原为原界上的同级问题
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x b δ A V n z h D q p v w α η B ξ ζ : M.Domain}
variable {ρ K l : M.Domain}

/-- 关于高一界的问题。只给扩充后的参数 q 和已缩小的条目 x，
原参数、原界和原条目都在矩阵内读回。 -/
def Rsu_read_d (l : M.Models KP) (ω c X q w x : M.Domain) : Prop :=
  ∃ V, M.mem V X ∧ ∃ ξ, M.mem ξ X ∧ ∃ ζ, M.mem ζ X ∧ ∃ p, M.mem p X ∧ ∃ z, M.mem z X ∧
    (Rsu_pop_d q p ξ ∧ M.SuccessorOf ζ ξ ∧ Rsu_entry_d V ω ξ ζ z x) ∧
    Rst_ask_d l ω c X ζ p w z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs
variable (cl : Ra_closed_d B X) (wx : M.mem ω X) (qx : M.mem q X)
include cl wx qx

theoremₛ rsu_question_l :
    Rz_gate_d hs ω q D ρ (n := 2) (fun v =>
      ∃ w, Rg_input_d X D ρ w ∧ Rsu_read_d k ω c X q w (v 0)) := by
  have tr := ja_value_trans_l K lx
  have nat := tr _ wx
  have rules := rz_closed_l Z hw oa lx hs q
  have guard' : Rz_form_d hs ω q (l := 10) (fun v =>
      Rsu_pop_d (v 1) (v 3) (v 5) ∧ M.SuccessorOf (v 4) (v 5) ∧
      Rsu_entry_d (v 6) (v 0) (v 5) (v 4) (v 2) (v 8)) := by
    refine rz_delta_l Z hw hs tr nat (set! (ω q z p ζ ξ V _ x _)
      ⟪⌜rsu_pop_m⌝ₚ(q,p,ξ) ∧ ⌜KP.succ0_m⌝ₚ(ζ,ξ) ∧ ⌜rsu_entry_m⌝ₚ(V,ω,ξ,ζ,z,x)⟫)
      (.conj (rsu_pop_delta_l ..) (.conj (KP.succ0_delta_l ..) (rsu_entry_delta_l ..))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,rsu_pop_sat_l Z.1,KP.succ0_sat_l Z.1,rsu_entry_sat_l k]
    rfl
  have base := rules.fix_l qx (rz_self_l Z hw hs tr nat q)
    (rules.fix_l wx (rz_omega_l Z hw hs tr nat q) guard')
  let arg : Fin 4 → Fin 8 := fun i => [5,0,2,1].get i
  have ask := (rz_matrix_l Z hw oa lx hs cl).fixed_l (p := q) Z hw nat
  have all := rules.conj base (rules.rename ask arg)
  exact ⟨_,rules.ex (rules.ex (rules.ex (rules.ex (rules.ex all)))),fun _ _ => Iff.rfl⟩

omit hw oa lx hs cl wx qx in
theoremₛ Rsu_entry_d.read_l (ord : M.IsOrdinal ξ) (hw : M.IsOmega ω)
    (vx : M.mem V X) (ix : M.mem ξ X) (zx : M.mem ζ X) (px : M.mem p X) (xx : M.mem z X)
    (pop : Rsu_pop_d q p ξ) (next : M.SuccessorOf ζ ξ) (code : Rsu_entry_d V ω ξ ζ z x) :
    Rsu_read_d k ω c X q w x ↔ Rst_ask_d k ω c X ζ p w z := by
  refine ⟨?_,fun h => ⟨V,vx,ξ,ix,ζ,zx,p,px,z,xx,⟨pop,next,code⟩,h⟩⟩
  rintro ⟨_,_,δ,_,b,_,_,_,_,_,⟨tag,step,other⟩,hit⟩
  obtain ⟨rfl,rfl⟩ := pop.unique_l k ord tag
  obtain rfl := Z.1.eq_of_same_members ζ b (fun i => (next i).trans (step i).symm)
  exact (code.injective_l Z hw other).symm ▸ hit

end YesMetaZFC.SetTheory.InnerModel
