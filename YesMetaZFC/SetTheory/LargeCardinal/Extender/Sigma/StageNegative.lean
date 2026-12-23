import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageCodes
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageHistory

/-! # 固定阶段在任意代表上的正负判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P x y a b r δ A n t H F p : M.Domain}
variable {u v m B J L Q U W G W' ρ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable {Φ Ψ : M.Domain → M.Domain → Prop}
    (name : Ru_def_d act.quot.source.model kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d act.quot.source.model (n := 2) (fun v => Ψ (v 0) (v 1)))
include name matrix

/-- 单个阶段的答案已经在低实参上的历史表内，故在任意名字上可测。
这里没有将无界的整行真值当成同次数的可定义关系。 -/
theoremₛ Eu_action_d.stage_decide_l (dr : M.mem δ ρ) (ry : Rd_entry_d r y J) :
    (Ew_big_d ω d L F fun e => ∀ x, Ew_value_d d L r e x → Rst_seen_d k ω X A ρ Φ Ψ δ x) ∨
      Ew_big_d ω d L F fun e => ∀ x, Ew_value_d d L r e x → ¬ Rst_seen_d k ω X A ρ Φ Ψ δ x := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,lb,lu,hu,ux,small⟩ := top.initial_l Z hw
  haveₛ⟨m,a,f,tag,mw,inj,fp,W,space,fn⟩ := (uq.raw.node _).mp (uq.collapse.function.bound_l ry).1
  haveₛ⟨W',wu,sq⟩ := small.space m mw
  obtain rfl := Z.1.eq_of_same_members W' W fun t => (sq _).trans (space t).symm
  haveₛ⟨C,cx,record⟩ := top.prior.history_l Z hw oa lx uq.source.model uq.source.amenable
    top.height top.layer name matrix lb lu hu ux wu ((uq.source.pool _).mp fp) fn dr
  have dx := ux _ ((hu _).mp dr).1
  have test : Rs_def_d uq.source.model (n := 1) (fun v => Rd_entry_d δ (v 0) C) :=
    rs_delta_l Z uq.source.model (ja_value_trans_l K lx) envₛ[δ,C] (by rowₛ)
      (set! (u δ C) ⟪⌜rd_entry0_m⌝ₚ(δ,u,C)⟫)
      (rd_entry0_delta_l ..) (by closedₛ) (fun _ => rd_entry0_sat_l Z.1 ..)
  haveₛ⟨p,pa,seed⟩ := act.seeds mw inj
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l pa).1
  have decide := uq.source.decide_l Z uq.measures (ps := fun _ : Fin 1 => p) (fun _ => node)
    (uq.source.first_l Z test)
  rcases decide with yes | no
  · refine .inl (Ew_big_d.mono_l yes fun e fe ok x rx => ?_)
    haveₛ⟨t,ct,tx⟩ := (Ew_value_d.read_l tag).mp rx
    exact (record _ _ tx δ (.inr rfl)).mp (ok (fun _ => t) (fun _ => (seed _ fe _).mpr ct))
  refine .inr (Ew_big_d.mono_l no fun e fe bad x rx hit => ?_)
  haveₛ⟨t,ct,tx⟩ := (Ew_value_d.read_l tag).mp rx
  exact bad (fun _ => t) (fun _ => (seed _ fe _).mpr ct) ((record _ _ tx δ (.inr rfl)).mpr hit)

end YesMetaZFC.SetTheory.LargeCardinal
