import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SmallSets
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum

/-! # 小理论像表的零次代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i a b r A V n z H F p m B J : M.Domain}
variable {L Q U W G V' W' U' ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 小理论像表中的每个成员都有零次代表。先在投射层内取一个传递初段
容纳全部合法条目，再与它逐点取交；不要求高值图本身已在源层中。 -/
theoremₛ Eu_action_d.entry_name_l (ar : M.mem a ρ)
    (src : Rth_positive_d k ω c X A ρ a p W) (ww : Rd_entry_d W W' j)
    (zw : M.mem z W') : ∃ r, Eg_word_d ω X d L X r ∧ Rd_entry_d r z J := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  haveₛ⟨_,_,U',lb,lu,hu,ux⟩ := top.layer.initial
  haveₛ⟨i,ib,V,lv,av⟩ := (ja_limit_l K lb lu _).mp ((hu _).mp ar).1
  have vu := ja_value_mem_l K ib lv lu
  have tv := ja_value_trans_l K lv
  haveₛ⟨m,succ,_⟩ := hw.1.2 _ top.layer.theory.unfold_l.1
  have line : Rth_table_d k ω c X θ m a p W :=
    .inr ⟨n,succ.predecessor_mem,A,ρ,succ,top.layer.theory,src⟩
  have small := line.bounded_l Z hw (ja_value_closed_l K (lb.1.mem ib) lv).1
    (ja_nat_subset_l Z hw lv av) (tv _ av)
  haveₛ⟨V',vy,vv⟩ := map.inject.1.2.2 _ (ux _ vu)
  have sub : M.MemberSubset W' V' := by
    transferₛ from small via map.delta using [ww,vv] reading Formula.satisfies_subset_iff
  have tr : M.TransitiveSet V' := by
    transferₛ from tv via map.delta using [vv] reading Formula.satisfies_isTransitive_iff
  exact act.small_name_l Z top lb lu hu ux vu vv (uq.collapse.transitive _ vy _ (sub _ zw))
    (tr _ (sub _ zw))

end YesMetaZFC.SetTheory.LargeCardinal
