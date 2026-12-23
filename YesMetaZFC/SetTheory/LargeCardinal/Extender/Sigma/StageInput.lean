import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageCodes
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Witness

/-! # 在原支撑上延拓部分函数并取商
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g g' P i x y a b r δ A n t : M.Domain}
variable {H F v w m B J L Q s T U W G ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
include Z in
/-- 在指定支撑上将部分函数送入商。只从正条件中抽取一个点，
支撑和延拓函数均无须使用该条件的其余坐标。 -/
theoremₛ Eu_quot_d.at_support_l (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
    (mw : M.mem m ω) (inj : Co_inj0_d m L a) (space : Ep_space_d d m W)
    (wx : M.mem W X) (tx : M.mem T X) (tw : M.MemberSubset T W)
    (hit : Ew_big_d ω d L F (fun e => ∀ i, Cp0_d m L d a e i → M.mem i T))
    (fg : Fn0_d T X g) (gg : Ru_graph_d k ω c X kind g) :
    ∃ s t g', Rd_entry_d s t J ∧ Rd_triple_d s m a g' ∧
      ∀ e, Fn0_d L d e → ∀ i, Cp0_d m L d a e i → M.mem i T →
        ∀ w, Ew_value_d d L s e w → Rd_entry_d i w g := by
  haveₛ⟨e,fe,ok⟩ := hit.point_l Z uq.measures
  haveₛ⟨i,ci⟩ := cp0_exists_l k inj.1 fe
  haveₛ⟨s,g',node,tag,read⟩ := uq.source.extend_l Z mw inj space wx tx tw ⟨i,ok _ ci⟩ fg gg
  haveₛ⟨t,_,st⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr node)
  exact ⟨s,t,g',st,tag,read⟩

variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable {Φ Ψ : M.Domain → M.Domain → Prop}
    (name : Ru_def_d act.quot.source.model kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d act.quot.source.model (n := 2) (fun v => Ψ (v 0) (v 1)))
include name matrix

/-- 将共同界内的成功输入送入商，同时保留原代表的全部支撑信息。 -/
theoremₛ Eu_action_d.stage_input_l (dr : M.mem δ ρ) (ry : Rd_entry_d r y J)
    (tag : Rd_triple_d r m a f)
    (early : Ew_big_d ω d L F fun e => ∀ x, Ew_value_d d L r e x → Rst_seen_d k ω X A ρ Φ Ψ δ x) :
    ∃ s t g', Rd_entry_d s t J ∧ Rd_triple_d s m a g' ∧ Ew_big_d ω d L F fun e =>
      ∀ x w, Ew_value_d d L r e x → Ew_value_d d L s e w → Rg_input_d X A δ w ∧ Ψ w x := by
  haveₛ⟨W,T,g,mw,inj,space,wx,tx,tw,_,_,gg,fg,ok,hit⟩ :=
    act.stage_code_l Z top name matrix dr ry tag early
  haveₛ⟨s,t,g',st,code,read⟩ := act.quot.at_support_l Z mw inj space wx tx tw hit fg gg
  refine ⟨s,t,g',st,code,hit.mono_l fun e fe good x w rx sw => ?_⟩
  haveₛ⟨i,ci,ix⟩ := (Ew_value_d.read_l tag).mp rx
  exact ok _ _ (read _ fe _ ci (good _ ci) _ sw) _ ix

end YesMetaZFC.SetTheory.LargeCardinal
