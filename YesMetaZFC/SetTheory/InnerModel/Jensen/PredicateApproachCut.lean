import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutPreimage

/-! # 可逼近链每一站的共同后继与高段

取壳时把输入基数、共同后继和高段指标放进种子。低段和高段的载体
由指标唯一决定。允许把相同低段用于其他未落入壳中的作用段。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ τ η ζ ι ρ j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (cw : Ra_closed_d B W)
    (h : Lr_stage_d k ω μ W B R i H N D σ) (cn : Ra_closed_d D N)
include hw tw cw h cn

theoremₛ Lr_stage_d.cut_l (zh : M.mem ζ H) (th : M.mem θ H) (ah : M.mem α H)
    (lz : M.IsLimitOrdinal ζ) (zt : M.mem ζ θ) (ta : M.mem θ α)
    (lu : Ja_value_d B θ U) (ht : Ra_height_d θ U) (num : Ra_local_size_d ζ θ U)
    (old : Ra_power_cut_d B θ U ζ α Y) (yw : M.mem Y W) :
    ∃ d b V β X π, Rd_entry_d d ζ σ ∧ Rd_entry_d b θ σ ∧ Rd_entry_d V U σ ∧
      M.IsLimitOrdinal d ∧ M.mem d b ∧ M.IsLimitOrdinal b ∧
      Ja_value_d D b V ∧ Ra_height_d b V ∧ Ra_local_size_d d b V ∧
      M.mem b β ∧ Rd_entry_d β α σ ∧ Rd_entry_d X Y σ ∧ Ra_power_cut_d D b V d β X ∧
      M.IsRestrictionOf I π σ V ∧ Ra_delta_map_d k V U π ∧ Ra_fin_map_d k V D U B π ∧
      Rd_entry_d d ζ π := by
  have tn := h.2.1.1
  have e := spred_s1_of_emb_l I Z hw h.2.2.1
  have onto := h.2.1.2.2.1
  obtain_dep ⟨d,_,dz⟩ := onto ζ zh
  obtain_dep ⟨b,_,bt⟩ := onto θ th
  obtain_dep ⟨β,_,ba⟩ := onto α ah
  have uw := tw _ yw _ (ja_value_mem_l (ZF.models_kpi_l Z) ta lu old.level)
  obtain_dep ⟨V,_,vu,ld,db,lb,lv,hv,sz⟩ := e.local_preimage_l Z tn tw cn cw dz bt
    lz (old.ordinal.mem ta) zt lu uw ht num
  obtain_dep ⟨X,bb,xy,cut⟩ := e.power_preimage_l Z tn tw cn cw dz bt vu ba ta old yw
  obtainₛ π,res := ⟪σ ↾ V⟫ using I
  obtain ⟨map,pass⟩ := e.section_l Z tn tw vu res
  exact ⟨d,b,V,β,X,π,dz,bt,vu,ld,db,lb,lv,hv,sz,bb,ba,xy,cut,res,map,pass,
    (res.2 d ζ).mpr ⟨((hv d).mp db).1,dz⟩⟩

end YesMetaZFC.SetTheory
