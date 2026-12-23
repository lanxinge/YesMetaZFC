import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageInput
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageEarlyWitness
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations

/-! # 有界成功推出商的正真值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y b r δ A n t h H F v : M.Domain}
variable {w β E B J L Q s U G ρ τ ν θ K l : M.Domain}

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
variable {Ψ' : M.Domain → M.Domain → Prop}
    (lift : Eu_relation_d (l := 2) ω d L F J
      (fun v => Ψ (v 0) (v 1)) (fun v => Ψ' (v 0) (v 1)))
    (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
include lift dst keep img

/-- 同一个源界以前逐点成立的高一级问题，在商中也成立。
只对界内的见证取代表，不对整行高一级真值作可测性假设。 -/
theoremₛ Eu_action_d.stage_up_l (ry : Rd_entry_d r y J)
    (dr : M.mem δ ρ) (early : Ew_big_d ω d L F fun e =>
      ∀ x, Ew_value_d d L r e x → Rst_seen_d k ω X A ρ Φ Ψ δ x) :
    ∃ t, Rg_input_d Y E ν t ∧ Ψ' t y := by
  have nq := (act.quot.raw.node _).mp (act.quot.collapse.function.bound_l ry).1
  have point {e} (fe : Fn0_d L d e) := nq.value_l k fe
  haveₛ⟨_,_,_,tag,_⟩ := nq
  haveₛ⟨s,t,_,st,_,hit⟩ := act.stage_input_l Z top name matrix dr ry tag early
  have input := (act.sup_input_l Z top keep img dst st).mpr ⟨δ,dr,
    hit.mono_l fun e fe h w sw => by
      haveₛ⟨x,_,rx,_⟩ := point fe
      exact (h x w rx sw).1⟩
  let ps : Fin 2 → M.Domain := fun i => [s,r].get i
  let v : Fin 2 → M.Domain := fun i => [t,y].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  exact ⟨t,input,(lift vals).mpr (hit.mono_l fun _ _ h w eval => (h _ _ (eval 1) (eval 0)).2)⟩

end YesMetaZFC.SetTheory.LargeCardinal
