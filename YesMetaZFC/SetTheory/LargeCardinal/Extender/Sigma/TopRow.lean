import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DegreeLos
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLast

/-! # 高次作用的末行及其已有理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P b δ A n H D F β m B J L Q U : M.Domain}
variable {G A' ρ σ τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 取与实际代表次数相同的理论行。用临界点的极限性保证投射高于 ω。 -/
theoremₛ Eu_action_d.high_l :
    ∃ n A ρ, M.SuccessorOf n m ∧ Ru_top_d k ω c X θ d n A ρ (.step θ m D σ) := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨δ,crit,_⟩ := act.critical
  have dx := act.elementary.inject.1.input_mem_of_pairMember crit.image
  have hw := uq.source.omega
  exact stage.top_l Z hw oa lx uq.source.model uq.source.amenable ht old
    ((ht _).mpr ⟨dx,crit.ordinal⟩) (hw.subset_limitOrdinal k (crit.limit_l Z (act.bounded_l Z)))

/-- 对实际作用次数的任意已有表，保留全体逐点真值。 -/
theoremₛ Eu_action_d.high_preserve_l (succ : M.SuccessorOf n m)
    (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ))
    (ht : Ra_height_d β Y) (right : Rth_level_d k ω b Y β n A' τ)
    (named : Eu_named_d k ω θ D σ act.quot.source.model) :
    Eu_preserve_d ω d L F J A θ A' := by
  haveₛ⟨_,_,dst,next⟩ := right.prev_l act.quot.source.omega succ
  exact act.degree_tables_l Z ht dst named top.prior.row next

end YesMetaZFC.SetTheory.LargeCardinal
