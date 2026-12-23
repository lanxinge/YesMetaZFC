import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageScope
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Action
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Generation

/-! # 在原支撑上提取成功域
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P i x y a b r δ A n t H : M.Domain}
variable {F v w m B J L Q T U W G W' ρ θ K : M.Domain}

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

/-- 固定实际代表的支撑 a。在有限幂 W 中切出已成功的行 T，
得到同次数的输入图 g。任意满足原条件的赋值在 a 上都落入 T。 -/
theoremₛ Eu_action_d.stage_code_l (dr : M.mem δ ρ) (ry : Rd_entry_d r y J)
    (tag : Rd_triple_d r m a f)
    (early : Ew_big_d ω d L F fun e => ∀ x, Ew_value_d d L r e x → Rst_seen_d k ω X A ρ Φ Ψ δ x) :
    ∃ W T g, M.mem m ω ∧ Co_inj0_d m L a ∧ Ep_space_d d m W ∧ M.mem W X ∧
      M.mem T X ∧ M.MemberSubset T W ∧ Ru_graph_d k ω c X kind f ∧ Fn0_d W X f ∧
      Ru_graph_d k ω c X kind g ∧ Fn0_d T X g ∧
      (∀ i w, Rd_entry_d i w g → ∀ x, Rd_entry_d i x f → Rg_input_d X A δ w ∧ Ψ w x) ∧
      Ew_big_d ω d L F (fun e => ∀ i, Cp0_d m L d a e i → M.mem i T) := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨_,_,_,lb,lu,hu,ux,small⟩ := top.initial_l Z hw
  haveₛ⟨_,_,_,code,mw,inj,fp,W,space,fn⟩ := (uq.raw.node _).mp (uq.collapse.function.bound_l ry).1
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  haveₛ⟨W',wu,sq⟩ := small.space m mw
  have eq := Z.1.eq_of_same_members W' W fun t => (sq _).trans (space t).symm
  subst W'
  have gf := (uq.source.pool _).mp fp
  haveₛ⟨T,g,tx,tw,read,fg,gg,hit⟩ := top.prior.scope_l Z hw oa lx uq.source.model
    uq.source.amenable top.height top.layer name matrix lb lu hu ux wu gf fn old dr
  refine ⟨W,T,g,mw,inj,space,ux _ wu,tx,tw,gf,fn,gg,fg,hit,early.mono_l fun e _ ok i ci => ?_⟩
  haveₛ⟨x,_,ix⟩ := fn.2.1 i ((space i).mpr ci.1)
  exact (read _ _ ix).mpr (ok x ((Ew_value_d.read_l tag).mpr ⟨i,ci,ix⟩))

end YesMetaZFC.SetTheory.LargeCardinal
