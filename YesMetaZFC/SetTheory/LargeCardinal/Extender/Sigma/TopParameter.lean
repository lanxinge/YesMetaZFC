import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterTerms
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Solidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSelfReference

/-! # 由目标生成性同时确定末行投射和标准参数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P b δ A n z h H F p β E B J : M.Domain}
variable {L Q U G ρ τ ν θ h' p' q' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
    {g : Ru_kind M} (low : g.low Y) (row : Ru_row_d k ω b Y β E g)
include ht dst keep img low row

/-- 指定参数的目标生成性同时给出末行投射上界和该参数处的缺表。
高位理论见证随原表取像，故目标不能有更小的缺表参数。 -/
theoremₛ Eu_action_d.standard_l (hp : Rp_param_d k ω θ ρ p) (solid : Rp_solid_d A p h)
    (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j)
    (key : KPair_d M q' p' h') (qy : M.mem q' Y)
    (gen : Rp_gen_d ω ν act.quot.target g q') :
    ν = τ ∧ Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨δ,lim,other,_⟩ := act.sup_l Z top
  obtain rfl := Z.1.eq_of_same_members ν δ fun z => (img z).trans (other z).symm
  have lower := act.sup_le_l Z top ht dst keep img
  have oh := (ht.nonempty_limit_l Z ob ly qy).1
  have sub := dst.unfold_l.2.1.sub_l oh
  have vy : M.MemberSubset ν Y := fun _ h => ((ht _).mp (sub _ (lower _ h))).1
  have eq : ν = τ := by
    rcases KP.ordinal_trichotomy_l k lim.1 (dst.unfold_l.2.1.ordinal_l oh) with eq | lt | gt
    · exact eq
    · haveₛ⟨Q,_,hit⟩ := dst.unfold_l.2.1.2 _ lt _ qy
      exact (gen.no_data_l Z hw ob ly uq.target low row lim key vy ⟨q',Q,key,hit⟩).elim
    exact (KP.mem_irrefl_d k τ (lower _ gt)).elim
  subst τ
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have hp' := (act.elementary.s0_l I).param_l Z hw uq.source.model uq.target (ja_value_trans_l K lx)
    uq.collapse.transitive uq.source.amenable.1 top.height ht hp pp (.inr (.inl img))
  have solid' := act.solid_l Z top.height top.layer.theory keep hp.1 solid pp hh
  haveₛ⟨_,_,_,_,_,height,inside⟩ := top.layer.initial
  have ww := (act.bounded_l Z).omega_l k Z hw (inside _ ((height _).mp top.layer.wide).1)
  have wy := act.elementary.inject.1.output_mem_of_pairMember ww
  exact ⟨rfl,gen.standard_l Z hw ob ly uq.target low row lim key ht wy dst hp' solid',solid'⟩

end YesMetaZFC.SetTheory.LargeCardinal
