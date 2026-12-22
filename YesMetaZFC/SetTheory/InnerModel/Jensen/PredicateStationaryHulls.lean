import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachCut
import YesMetaZFC.Model.SetTheory.Embedding.ApproachPress

/-! # 在同一平稳族中选取可回拉的两站

指定站号的不可数正则共尾度，取壳链的正确下标集与它相交。
即便参数表为多值，仍可在共同的平稳子集上固定一个参数，
再在该子集内取自身极限点。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Lr_stations_d (l : M.Models KP) (ω μ W B R S : M.Domain) : Prop where
  stationary : Oc_stationary_d μ S
  atStage : ∀ i, M.mem i S → ¬ M.IsCofinality (kp_pair_l l) ω i
  realize : ∀ i, M.mem i S → ∃ H N D σ, Lr_stage_d l ω μ W B R i H N D σ ∧
    Ra_closed_d D N ∧ Fc_internal_d (kp_pair_l l) ω H ∧ M.Equinumerous (kp_pair_l l) H i ∧
    ∀ j, M.mem j i → ∀ P, Lr_prefix_d R j P → ∃ a, M.mem a i ∧ Lr_above_d l μ j P a

variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
include hw wm reg

omit wm in
theoremₛ lr_h_stations_l (rt : M.IsRegularCardinal I θ) (wt : M.mem ω θ) (tm : M.mem θ μ)
    (mc : M.mem μ χ) (high : M.IsRegularCardinal I χ) (hh : H_d I χ W)
    (bw : M.MemberSubset B W) (ma : M.mem μ A) (aw : M.MemberSubset A W) (small : Fc_below_d I ω μ A) :
    ∃ T K R S, Lr_approach_d k ω μ W A T K R ∧ Lr_stations_d k ω μ W B R S ∧
      ∀ i, M.mem i S → M.IsCofinality I θ i := by
  have wm := reg.isCardinal.1.transitive θ tm _ wt
  obtain_dep ⟨T,K,R,L,h,club,stages⟩ := lr_h_chain_l C hw wm reg mc high hh bw ma aw small
  obtain_dep ⟨S,stat,read⟩ := club.cofinal_stationary_l C hw wm reg rt tm
  have cf i (is' : M.mem i S) := ((read i).mp is').2
  have unc i (is' : M.mem i S) (bad : M.IsCofinality I ω i) :=
    KP.mem_irrefl_d k θ (bad.eq (cf i is') ▸ wt)
  refine ⟨T,K,R,S,h,⟨stat,unc,fun i is' => ?_⟩,cf⟩
  obtain_dep ⟨_,H,N,D,σ,s,cn,_,_,size,internal,gap⟩ := stages i ((read i).mp is').1
  exact ⟨H,N,D,σ,s,cn,internal (unc i is'),size,gap⟩

theoremₛ Lr_stations_d.align_l (h : Lr_approach_d k ω μ W A T K R)
    (st : Lr_stations_d k ω μ W B R S)
    (hit : ∀ i, M.mem i S → ∀ H, Lr_prefix_d R i H → ∃ x, M.mem x H ∧ Rd_entry_d i x f) :
    ∃ x E j, M.mem x W ∧ Lr_stations_d k ω μ W B R E ∧ M.MemberSubset E S ∧
      M.mem j E ∧ Oc_acc_d E j ∧
      ∀ i, M.mem i E → Rd_entry_d i x f ∧ ∀ H, Lr_prefix_d R i H → M.mem x H := by
  obtain_dep ⟨x,E,xw,stat,sub,row⟩ := h.press_l C hw wm reg st.stationary hit
  obtain_dep ⟨j,je,acc⟩ := stat.self_acc_l Z hw wm reg
  exact ⟨x,E,j,xw,⟨stat,fun i t => st.atStage i (sub _ t),
    fun i t => st.realize i (sub _ t)⟩,sub,je,acc,row⟩

end YesMetaZFC.SetTheory
