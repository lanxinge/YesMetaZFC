import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageOutputs
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageInput

/-! # 在共同支撑上同时表示输入与输出
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g g' P i x y a b r δ A n z : M.Domain}
variable {t h H F q u v w m B J L Q s T U W G ρ θ h' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable {Φ : M.Domain → M.Domain → Prop} {Ψ : M.Domain → M.Domain → M.Domain → Prop}
    (name : Ru_def_d act.quot.source.model kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (mat : Rs_def_d act.quot.source.model (n := 3) (fun v => Ψ (v 0) (v 1) (v 2)))
include name mat

/-- 若界 δ 内已有成功的整表输入和输出，在同一成功域上先选输入，
再按该输入取值。两张图同时延拓到原支撑的有限幂。 -/
theoremₛ Eu_action_d.stage_outputs_l (dr : M.mem δ ρ) (ry : Rd_entry_d r y J)
    (tag : Rd_triple_d r m a f)
    (early : Ew_big_d ω d L F fun e => ∀ x, Ew_value_d d L r e x →
      Rst_seen_d k ω X A ρ Φ (fun w x => ∃ z, M.mem z X ∧ Ψ z w x) δ x) :
    ∃ s t q z g' h', Rd_entry_d s t J ∧ Rd_entry_d q z J ∧
      Rd_triple_d s m a g' ∧ Rd_triple_d q m a h' ∧ Ew_big_d ω d L F fun e =>
        ∀ x w u, Ew_value_d d L r e x → Ew_value_d d L s e w → Ew_value_d d L q e u →
          Rg_input_d X A δ w ∧ Ψ u w x := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨W,T,g,mw,inj,space,wx,tx,tw,gf,ff,gg,fg,ok,hit⟩ :=
    act.stage_code_l Z top name (Ψ := fun w x => ∃ z, M.mem z X ∧ Ψ z w x)
      (mat.exists_l (n := 2)) dr ry tag early
  haveₛ⟨h,fh,gh,out⟩ := uq.source.ready.outputs_l Z uq.source.omega oa lx uq.source.model
    uq.source.amenable old tx tw gg fg gf ff mat (fun _ _ iw _ ix => (ok _ _ iw _ ix).2)
  haveₛ⟨s,t,g',st,sg,read⟩ := uq.at_support_l Z mw inj space wx tx tw hit fg gg
  haveₛ⟨q,z,h',qz,qh,value⟩ := uq.at_support_l Z mw inj space wx tx tw hit fh gh
  refine ⟨s,t,q,z,g',h',st,qz,sg,qh,hit.mono_l fun e fe good x w u rx sw qu => ?_⟩
  haveₛ⟨i,ci,ix⟩ := (Ew_value_d.read_l tag).mp rx
  have iw := read _ fe _ ci (good _ ci) _ sw
  have iu := value _ fe _ ci (good _ ci) _ qu
  exact ⟨(ok _ _ iw _ ix).1,out _ _ iu _ _ iw ix⟩

end YesMetaZFC.SetTheory.LargeCardinal
