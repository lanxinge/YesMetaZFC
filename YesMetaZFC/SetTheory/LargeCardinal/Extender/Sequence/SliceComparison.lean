import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CardinalSlice
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DifferentBounds
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CardinalPosition

/-! # 由已完成行分离两个来源的旧子集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ f g P i x a b r δ A V n h H : M.Domain}
variable {D D' F F' α β μ E B J L Q T U W G N X' W' U' ρ τ π : M.Domain}
variable {κ θ h' N' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 从供体的两条实在记录得到不同来源之间的分离集。
较早的记录通过固定 r 以下各点的因子图给出截面。
分离集和所用的片段都在供体计算的 r 后继层内。 -/
theoremₛ Eu_action_d.slice_separation_l (ob : M.IsOrdinal β)
    (data : Eu_pairs_d k ω d P L J j θ n A ρ β E τ D δ V h h' act.quot.source.model act.quot.target)
    (other : Rmp_origin_d k ω β V h' r j' act.quot.target (.step β n E τ))
    (map : Ra_delta_map_d k X' Y j') (fix : ∀ i, M.mem i r → Rd_entry_d i i j')
    (floor : Eg_floor_d D' C U' d a X κ H)
    (og : M.IsOrdinal γ) (lu : InnerModel.Ja_value_d C γ U')
    (inside : M.mem L U') (large : ¬ Ra_number_d d U' L)
    (row : Eg_record_d k ω C L d F N) (acc : Ra_acceptable_d k C L)
    (dr : M.mem d r) (card : Ra_card_d r N)
    (old : Eg_record_d k ω C α d F' W') (al : M.mem α L)
    (edge : Eg_edge_d k ω H W π d α F') (ra : M.MemberSubset r α)
    (next : Ra_delta_map_d k W Y f) (comp : Cp0_d H W Y π f g)
    (low : ∀ i, M.mem i r → Rd_entry_d i i f) (rest : M.IsRestrictionOf I g j H) :
    ∃ μ T N' x, Eg_test_bound_d r L N μ ∧ InnerModel.Ja_value_d C μ N' ∧
      Ra_agree_d r N' N ∧ M.mem T N' ∧ Eg_piece_d ω r F H T ∧
      M.mem x N' ∧ M.MemberSubset x r ∧ ¬ M.mem x X' := by
  have hw := act.quot.source.omega
  haveₛ⟨_,crit,_⟩ := act.critical
  have wr := card.2.1.transitive _ dr _ (crit.above_omega_l Z hw (act.bounded_l Z))
  haveₛ⟨ol,ln,ht,_⟩ := row.level_l Z
  have lim := ht.nonempty_limit_l Z ol ln card.1
  have bound := floor.bound_l Z og lu ol ln ht inside large
  haveₛ⟨μ,N',T,test,lm,lv,_,same,hv,tv,piece⟩ :=
    old.slice_l Z hw wr lim ln ht acc bound floor.owner dr card al edge ra next comp low rest
      floor.agree.sub act.trace
  have rl := ol.transitive r ((ht r).mpr ⟨card.1,card.2.1⟩)
  haveₛ⟨x,xv,xr,out⟩ := act.separate_l Z ob data other map fix rl (fun _ h => h)
    piece lm lv same.small same.index hv tv
  exact ⟨μ,T,N',x,test,lv,same,tv,piece,xv,xr,out⟩

/-- 没有事先指定任何低表、较早记录或因子图。在供体长度层上
要么实际分离一个 r 子集，要么指出一个非 Z 型截点的初段条件反例。 -/
theoremₛ Eu_action_d.recorded_separation_l (ob : M.IsOrdinal β)
    (data : Eu_pairs_d k ω d P L J j θ n A ρ β E τ D δ V h h' act.quot.source.model act.quot.target)
    (other : Rmp_origin_d k ω β V h' r j' act.quot.target (.step β n E τ))
    (map : Ra_delta_map_d k X' Y j') (fix : ∀ i, M.mem i r → Rd_entry_d i i j')
    (floor : Eg_floor_d D' C U' d a X κ H)
    (og : M.IsOrdinal γ) (lu : InnerModel.Ja_value_d C γ U')
    (inside : M.mem L U') (large : ¬ Ra_number_d d U' L)
    (row : Eg_record_d k ω C L d F N) (acc : Ra_acceptable_d k C L)
    (dr : M.mem d r) (card : Ra_card_d r N) :
    (∃ x, M.mem x N ∧ M.MemberSubset x r ∧ ¬ M.mem x X') ∨
      Eg_slice_failure_d k ω C L d F N κ H r := by
  haveₛ⟨ol,ln,ht,_⟩ := row.level_l Z
  have bound := floor.bound_l Z og lu ol ln ht inside large
  refine Or.imp_left ?_ (row.cardinal_slice_l Z act.quot.source.omega acc bound floor.owner dr card)
  rintro ⟨μ,N',T,_,lm,lv,_,same,hv,tv,piece⟩
  have rl := ol.transitive r ((ht r).mpr ⟨card.1,card.2.1⟩)
  haveₛ⟨x,xv,xr,out⟩ := act.separate_l Z ob data other map fix rl (fun _ h => h)
    piece lm lv same.small same.index hv tv
  exact ⟨x,same.sub _ xv,xr,out⟩

end YesMetaZFC.SetTheory.LargeCardinal
