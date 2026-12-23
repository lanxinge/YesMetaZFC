import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedRules
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan

/-! # 由指定参数包读回求值关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i A n t h q p u v w α B K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (px : M.mem p X)
include Z hw oa lx hs px
variable {g : Ru_kind M}

/-- 从指定包 p = ⟨q,h⟩ 读到 h 后，本级统一求值无需再带 h 作参数。 -/
theoremₛ rz_value_l (key : KPair_d M p q h) :
    Rz_def_d hs ω p g (n := 2) (fun v => Rp_value_d k hs g h (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  have nat := ja_nat_subset_l Z hw lx px
  have hx := (key.mem_l M tr px).2
  have tail := rz_tail_l Z hw hs tr nat px key
  have eval := (rp_eval_l Z hs tr).fixed_l (p := p) Z hw nat
  cases g with
  | one =>
    let arg : Fin 3 → Fin 3 := fun i => [2,1,0].get i
    have both := (tail.reindex_l (fun _ => (0 : Fin 3))).and_l Z hw oa lx hs (eval.reindex_l arg)
    exact both.exists_l
  | step _ _ _ _ =>
    have pair : Rz_form_d hs ω p (l := 5) (fun v => KPair_d M (v 0) (v 1) (v 2)) :=
      rz_delta_l Z hw hs tr nat (set! (u h w _ _) ⟪⌜kpair0_m⌝ₚ(u,h,w)⟫)
        (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
    let arg : Fin 3 → Fin 5 := fun i => [4,3,0].get i
    have both := pair.and_l Z hw oa lx hs (eval.reindex_l arg)
    have head := tail.reindex_l (fun _ => (1 : Fin 5))
    refine ⟨_,(head.and_l Z hw oa lx hs both).exists_l.exists_l,fun v _ => ⟨?_,?_⟩⟩
    · rintro ⟨u,ux,⟨w,ok,tag⟩,hit⟩
      exact ⟨w,ok,h,hx,u,ux,rfl,tag,hit⟩
    rintro ⟨w,ok,t,_,u,ux,eq,tag,hit⟩
    change t = h at eq
    subst t
    exact ⟨u,ux,⟨w,ok,tag⟩,hit⟩

end YesMetaZFC.SetTheory.InnerModel
