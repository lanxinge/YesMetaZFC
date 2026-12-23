import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageTruth
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageBackward
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageStrict

/-! # 任意目标条目与共同成功界的等价
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r δ A n t h H F : M.Domain}
variable {p v β E B J L Q T U G a' ρ τ ν θ p' K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
    (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (tab : Rth_positive_d k ω b Y E ν a' p' T)
include dst keep img hx gen aa pp tab

/-- 对任意目标条目，真实成立等价于存在一个共同的源阶段，
使该条目的代表在测度一的赋值点上都已经成功。 -/
theoremₛ Eu_action_d.stage_entry_l (ry : Rd_entry_d r y J) :
    M.mem y T ↔ ∃ δ, M.mem δ ρ ∧ Ew_big_d ω d L F fun e =>
      ∀ x, Ew_value_d d L r e x → Rst_seen_d k ω X A ρ
        (Rp_value_d k act.quot.source.model kind h) (Rst_ask_d k ω c X a p) δ x := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  have vy : M.MemberSubset ν Y := by
    intro i iv
    haveₛ⟨_,_,_,du,iu⟩ := (img _).mp iv
    exact uq.collapse.transitive _ (fn.output_mem_of_pairMember du) _ iu
  have test := rst_ask_l Z hw oa lx uq.source.model uq.source.amenable
    (fn.input_mem_of_pairMember aa) (fn.input_mem_of_pairMember pp)
  have name := rp_value_l Z uq.source.model (ja_value_trans_l K lx) kind hx
  have lift : Eu_relation_d (l := 2) ω d L F J
      (fun v => Rst_ask_d k ω c X a p (v 0) (v 1))
      (fun v => Rst_ask_d k ω b Y a' p' (v 0) (v 1)) := act.ask_l Z aa pp
  rw [tab.ask_l Z (uq.level_l Z).2.1 vy (fn.output_mem_of_pairMember pp)]
  constructor
  · rintro ⟨t,input,yes⟩
    exact act.stage_down_l Z top lift dst keep img hx gen ry input yes
  rintro ⟨δ,dr,early⟩
  exact act.stage_up_l Z top name test lift dst keep img ry dr early

end YesMetaZFC.SetTheory.LargeCardinal
