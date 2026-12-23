import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageForward
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterProgramImages

/-! # 商中的真见证反射为一个共同成功阶段
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P i x y b r δ A n t h H F : M.Domain}
variable {p u v w β m E B J L Q s U W G b' ρ τ ν θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable {Ψ Ψ' : M.Domain → M.Domain → Prop}
    (lift : Eu_relation_d (l := 2) ω d L F J
      (fun v => Ψ (v 0) (v 1)) (fun v => Ψ' (v 0) (v 1)))
    (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
include lift dst keep img

/-- 在商里取一份真见证。其代表的全部取值已在同一个源界内单值生成。
取这个界同时超过查询的逐点界，便得到共同的成功阶段。 -/
theoremₛ Eu_action_d.stage_down_l (px : M.mem p X)
    (gen : Rp_gen_d ω ρ act.quot.source.model kind p)
    (ry : Rd_entry_d r y J) (input : Rg_input_d Y E ν t) (yes : Ψ' t y) :
    ∃ δ, M.mem δ ρ ∧ Ew_big_d ω d L F fun e =>
      ∀ x, Ew_value_d d L r e x →
        Rst_seen_d k ω X A ρ (Rp_value_d k act.quot.source.model kind p) Ψ δ x := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,lb,lu,height,sub⟩ := top.layer.initial
  have low : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have ord := (height.nonempty_limit_l Z lb.1 lu ((height _).mp top.low).1).1
  have vy : M.MemberSubset ν Y := by
    intro i iv
    haveₛ⟨_,_,_,du,iu⟩ := (img _).mp iv
    exact uq.collapse.transitive _ (act.elementary.inject.1.output_mem_of_pairMember du) _ iu
  haveₛ⟨s,sg,st⟩ := uq.collapse.onto _ (input.mem_l Z (uq.level_l Z).2.1 vy)
  haveₛ⟨b',br,below⟩ := (act.sup_input_l Z top keep img dst st).mp input
  have node := (uq.raw.node _).mp sg
  have point {e} (fe : Fn0_d L d e) := node.value_l k fe
  haveₛ⟨m,u,f,tag,mw,_,fp,W,space,fn⟩ := node
  haveₛ⟨δ,dr,lim,bd,terms⟩ := top.values_l Z hw oa lx uq.source.model uq.source.amenable
    px gen br ((uq.source.pool _).mp fp) fn (fun _ h => ⟨m,mw,(space _).mp h⟩)
  let ps : Fin 2 → M.Domain := fun i => [s,r].get i
  let v : Fin 2 → M.Domain := fun i => [t,y].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have both := below.and_l Z uq.measures hw ((lift vals).mp yes)
  refine ⟨δ,dr,both.mono_l fun e fe h x rx => ?_⟩
  haveₛ⟨w,_,sw,_⟩ := point fe
  haveₛ⟨t,_,tw⟩ := (Ew_value_d.read_l tag).mp sw
  haveₛ⟨i,ib,rest⟩ := h.1 w sw
  have lo : Rg_input_d X A δ w := ⟨i,lim.1.transitive _ bd _ ib,rest⟩
  have matrix : Ψ w x := h.2 (fun j => [w,x].get j) (by rowₛ)
  exact lo.at_stage_l Z hw oa lx uq.source.model uq.source.amenable lim
    (fun _ hit => low _ (ord.transitive _ dr _ hit)) (ord.transitive _ dr) (terms _ _ tw) matrix

end YesMetaZFC.SetTheory.LargeCardinal
