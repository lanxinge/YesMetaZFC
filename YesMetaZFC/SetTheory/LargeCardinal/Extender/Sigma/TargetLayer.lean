import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerInduction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectedNames

/-! # 良基商上用于合并理论的投射层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i a b A V n h H D F v β m E : M.Domain}
variable {B J L Q U G ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 目标在每个低级都有真正的极限投射层。
先用 j(ω) = ω 把此前各行的界送出，再在目标构造谓词中取初段。 -/
theoremₛ Eu_action_d.target_layer_l (ht : Ra_height_d β Y)
    (nm : M.MemberSubset n m) (dst : Rth_level_d k ω b Y β n E ν) :
    Rg_level_d k ω b Y β n E ν ∧ Rth_above_d k ω b Y β ω n := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨_,_,ob,ly,_,cut⟩ := act.construct_l Z oa lx old
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have wx := sub _ ((height _).mp uq.source.ready.2.layer.wide).1
  have ww := (act.bounded_l Z).omega_l k Z hw wx
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx wx).1
  have wide {i V v} (im : M.MemberSubset i m) (line : Rth_level_d k ω b Y β i V v) : M.mem ω v := by
    haveₛ⟨A,ρ,lev⟩ := rth_level_exists_l Z hw ot c X i line.unfold_l.1
    have wr := (act.lower_limit_l Z lev im).2
    rcases (act.image_l Z ht lev im line).value with rv | ⟨_,hv⟩
    · exact ((act.elementary.s0_l I).mem_l k uq.source.model uq.target ww rv).mp wr
    exact (hv _).mpr ⟨act.elementary.inject.1.output_mem_of_pairMember ww,hw.isOrdinal k⟩
  have on' := hw.members_areOrdinals k _ dst.unfold_l.1
  have high : Rth_above_d k ω b Y β ω n := fun i h _ _ =>
    wide (fun a ai => nm a (on'.transitive i h a ai))
  exact ⟨dst.layer_l Z hw ob ly ht uq.target (uq.level_l Z).2 cut high (wide nm dst),high⟩

end YesMetaZFC.SetTheory.LargeCardinal
