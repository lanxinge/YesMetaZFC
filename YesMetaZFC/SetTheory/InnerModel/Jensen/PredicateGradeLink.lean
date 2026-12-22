import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProgramMatch

/-! # 普通选值等级在两级壳上的保持

零级只需在目标小壳内反射 Skolem 查询。正级先在整个像中比较前一级求值，
然后仅在目标小壳内比较最后一次最小化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {m C V W : M.Domain}

namespace Spred_s0map_d
variable (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (strong : ¬ Num_d 0 n → Spred_s1map_d I c R d S j sx.1 sy.1)
    (bij : M.IsSetBijectionFromTo I j X U)
include hw oa hx ob hy og hl od hp sx sy strong bij

theoremₛ lower_grade_l
    (low : ∀ i, M.mem i n → ∀ F T, Ra_grade_d k ω B Y P i F T → Ra_tclosed_d Y F U)
    (mn : M.mem m n) (g : Ra_grade_d k ω A X L m G H) (s : Ra_grade_d k ω B Y P m F T) :
    Ra_comm_d j G F ∧ Ra_comm_d j H T :=
  (strong (fun e => e m mn)).grade_l Z hw oa hx ob hy og hl od hp sx sy bij g s (low m mn F T s)

include f

theoremₛ grade_link_l
    (low : ∀ i, M.mem i n → ∀ F T, Ra_grade_d k ω B Y P i F T → Ra_tclosed_d Y F U)
    (top : ∀ F T, Ra_grade_d k ω B Y P n F T → Ra_tclosed_d Y F C)
    (wc : M.MemberSubset ω C) (cu : M.MemberSubset C U)
    (g : Ra_grade_d k ω A X L m G H) (s : Ra_grade_d k ω B Y P m F T) :
    Ra_sync_d j n U C m G F := by
  intro D at'
  rcases at' with ⟨mn,du⟩ | ⟨eq,dc⟩
  · subst D
    exact (lower_grade_l Z hw oa hx ob hy og hl od hp sx sy strong bij low mn g s).1.link_l
  subst D m
  have cl := top F T s
  have ran y (yc : M.mem y C) := (bij.2 y (cu y yc)).imp fun _ h => h.2
  rcases g.unfold_l.2.2 with ⟨zero,flag⟩ | ⟨i,im,_,_,sc,a,b⟩
  · have sk := cl.skolem_l Z hw ob hy od hp sy s wc
    exact f.flag_on_l Z hw ob hy od hp sx sy sk ran oa hx og hl flag (s.zero_l zero)
  · obtain_dep ⟨_,_,p,q⟩ := s.prev_l hw sc
    have ev := (lower_grade_l Z hw oa hx ob hy og hl od hp sx sy strong bij low im a p).2
    exact f.jump_on_l Z sx sy (ja_value_trans_l K hx) (ja_value_trans_l K hy)
      (ja_value_closed_l K oa hx).1 a.functions_l.2 p.functions_l.2 ev
      (fun _ _ _ _ xu yv => f.order_l Z oa hx ob hy og hl od hp sx sy xu yv)
      (ra_order_coherence_l K og hl).2.1 (ra_order_coherence_l K od hp).2.1 b q cl ran

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
