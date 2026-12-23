import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.WeakScope
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageShortRange
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 弱可顺从的正次数作用保持最早缺失理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P a b A V n h H F q p β E B J : M.Domain}
variable {L Q T U W G N ζ V' a' ρ τ S' θ p' K O ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ) (pp : Rd_entry_d p p' j)
    (lim : M.IsLimitOrdinal ζ) (move : Ra_image_union_d j ζ ζ')
    (src : Rth_positive_d k ω c X A ρ ζ p W) (tab : Rth_positive_d k ω b Y E τ ζ' p' T)
include dst keep img pp lim move src tab

/-- 极限 ζ 在末行投射以下。若更早的理论都已存在，那么
sup j[ζ] 处的理论一旦属于目标，原理论也属于源。 -/
theoremₛ Eu_action_d.moving_l (weak : Ew_weak_d d X Y) (zr : M.mem ζ ρ)
    (key : KPair_d M p q h) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
    (earlier : ∀ a, M.mem a ζ → M.MemberSubset ω a →
      ∃ Q, M.mem Q X ∧ Rth_positive_d k ω c X A ρ a p Q)
    (ty : M.mem T Y) : M.mem W X := by
  have uq := act.quot
  have hw := uq.source.omega
  by_cases zh : M.mem ζ H
  · exact act.low_limit_l Z top dst keep img pp lim move src tab weak zh ty
  have wz : M.mem ω ζ := by
    haveₛ⟨_,_,_,_,lh,ht,dt,_⟩ := uq.source.levels
    haveₛ⟨_,crit,_⟩ := act.critical
    have wh := ja_value_trans_l K lh _ ((ht _).mp dt).1 _ (crit.above_omega_l Z hw (act.bounded_l Z))
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with eq | h | h
    · exact (zh (eq ▸ wh)).elim
    · exact h
    exact (zh (ja_value_trans_l K lh _ wh _ h)).elim
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have map := act.bounded_l Z
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := top.layer.initial
  haveₛ⟨zu,_⟩ := (hu _).mp zr
  have num := map.omega_l k Z hw (ux _ ((hu _).mp top.layer.wide).1)
  haveₛ⟨V,V',S',vv,tv,sx,trace⟩ := act.moving_trace_l Z top dst weak zr move tab ty
  refine src.moving_back_l Z hw oa lx map num lim wz (ux _ zu) move vv tv sx trace tab ?_
  intro a a' az wa aa
  haveₛ⟨O,ox,lo⟩ := earlier a az wa
  haveₛ⟨N,hi⟩ := rth_positive_exists_l Z hw b Y E τ a' p'
  have ar := (top.layer.theory.unfold_l.2.1.ordinal_l
    (top.height.nonempty_limit_l Z oa lx (ux _ zu)).1).transitive _ zr _ az
  exact ⟨O,N,lo,hi,(act.small_table_l Z top dst keep img aa pp lo hi gen ar wa key ox).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
