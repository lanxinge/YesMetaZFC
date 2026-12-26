import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerCollection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOuterMaster
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 较高可接受层的内部基数给出各级投射的共同下界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S γ P i a b A V t h H p α β B U : M.Domain}
variable {W G ρ ν θ K C z q n l κ : M.Domain}

/-- κ 是所有纯理论投射的共同下界，且高度为 κ 的极限层已在载体以内。 -/
structure Rth_floor_d (l : M.Models KP) (ω e Y θ κ : M.Domain) : Prop where
  wide : M.mem ω κ
  initial : ∃ A b V, M.IsLimitOrdinal b ∧ Ja_value_d A b V ∧ Ra_height_d κ V ∧ M.MemberSubset V Y
  lower : ∀ n G ρ, Rth_level_d l ω e Y θ n G ρ → M.MemberSubset κ ρ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
/-- 一旦实际有首个低投射级，该行投射恰等于切点。 -/
theoremₛ Rth_floor_d.exact_l (floor : Rth_floor_d k ω e Y θ κ)
    (drop : Rth_drop_d k ω e Y θ κ n G ρ) : ρ = κ :=
  Z.1.eq_of_same_members ρ κ fun i => ⟨drop.2.1 i,floor.lower _ _ _ drop.1 i⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (acc : Ra_acceptable_d k A α) (wk : M.mem ω κ) (card : Ra_card_d κ X)
include Z hw oa lx acc wk card

/-- 若表已在 X，且实参界严格低于 X 的基数 κ，整表属于高度为 κ 的层。
表中各项的有限串全部装在含有 a 的一个更早层中。 -/
theoremₛ Ra_card_d.table_l (ak : M.mem a κ) (tx : M.mem t X)
    (tab : Rth_table_d k ω e Y θ n a p t) :
    ∃ V, Ra_layer_d A κ V ∧ M.mem t V := by
  haveₛ⟨b,V,ba,lb,lv,hv⟩ := card.level_l Z hw oa lx wk
  haveₛ⟨i,ib,W,lw,aw⟩ := (ja_limit_l K lb lv a).mp ((hv a).mp ak).1
  have small := tab.bounded_l Z hw (ja_value_closed_l K (lb.1.mem ib) lw).1
    (ja_nat_subset_l Z hw lw aw) (ja_value_trans_l K lw _ aw)
  exact ⟨V,⟨b,lb.1,lv,hv⟩,card.subset_l Z hw oa lx ba lb lv hv acc
    (ja_value_mem_l K ib lw lv) tx small⟩

variable (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y) (ht : Ra_height_d θ Y)
    (low : Ra_layer_d A ν U) (kn : M.mem κ ν) (uy : M.MemberSubset U Y)
include ob ly ht low kn uy

/-- 只要上层读得到小结构的主码，就能利用上层的可接受性和内部基数。
允许 Y 使用另一构造谓词，且不要求 Y 满足生成性或坚实性。 -/
theoremₛ Ra_card_d.floor_l (yx : M.mem Y X) (px : M.mem P X)
    (read : ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z)) : Rth_floor_d k ω e Y θ κ := by
  haveₛ⟨b,V,_,lb,lv,hv⟩ := card.level_l Z hw oa lx wk
  have layer : Ra_layer_d A κ V := ⟨b,lb.1,lv,hv⟩
  haveₛ⟨_,_,lu,_⟩ := id low
  have vu := ja_value_trans_l K lu _ (layer.mem_l Z low kn)
  refine ⟨wk,⟨A,b,V,lb,lv,hv,fun _ h => uy _ (vu _ h)⟩,?_⟩
  intro n G ρ lev
  haveₛ⟨_,_,_,hu⟩ := id low
  have ky := uy _ ((hu _).mp kn).1
  have ot := (ht.nonempty_limit_l Z ob ly ky).1
  have kt := (ht κ).mpr ⟨ky,card.2.1⟩
  rcases KP.ordinal_trichotomy_l k card.2.1 (lev.unfold_l.2.1.ordinal_l ot) with eq | lt | rk
  · exact eq ▸ fun _ h => h
  · exact (lev.unfold_l.2.1.ordinal_l ot).transitive _ lt
  haveₛ⟨p,py,t,tab,out⟩ := lev.missing_l Z hw ot (ot.transitive _ kt _ rk)
  have tx := tab.collect_l Z hw ob ly ot ht read oa lx yx px (ja_value_trans_l K ly _ ky _ rk) py
  haveₛ⟨V,layer,tv⟩ := card.table_l Z hw oa lx acc wk rk tx tab
  exact (out (uy _ (ja_value_trans_l K lu _ (layer.mem_l Z low kn) _ tv))).elim

/-- 可截取的解释谓词与载体同在上层时，无需再向上走一步。 -/
theoremₛ Ra_card_d.inner_floor_l (sy : Spred_d I e Y H S) (cy : Ra_closed_d H Y)
    (yx : M.mem Y X) (hx : M.mem H X) : Rth_floor_d k ω e Y θ κ := by
  haveₛ⟨P,px,read⟩ := ja_inner_master_l Z hw ob ly sy cy oa lx yx hx
  balance [card.floor_l]

/-- 谓词不可截取时，在载体和谓词所在层之上再取一层。
两次均只需给定实际层，无需后继指标。 -/
theoremₛ Ra_card_d.outer_floor_l (sy : Spred_d I e Y H S)
    (oc : M.IsOrdinal γ) (lv : Ja_value_d C γ V)
    (yv : M.mem Y V) (hv : M.mem H V) (vx : M.mem V X) : Rth_floor_d k ω e Y θ κ := by
  have tr := ja_value_trans_l K lx
  have sv := ja_rel_mem_l Z oc lv yv hv sy
  haveₛ⟨P,px,read⟩ := ja_outer_master_l Z hw oc lv (ja_value_trans_l K ly)
    (ja_value_closed_l K ob ly).1 yv sv sy.1 oa lx vx (tr _ card.1 _ wk)
  exact card.floor_l Z hw oa lx acc wk ob ly ht low kn uy (tr _ vx _ yv) px read

end YesMetaZFC.SetTheory.InnerModel
