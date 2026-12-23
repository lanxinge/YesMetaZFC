import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalOrderType
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberedCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateElementaryLevel

/-! # 后继层对旧域上良基关系的坍塌封闭
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R γ P x b r A D F p u v α U W G N κ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在内部后继基数 α 处，较早层 W 上的良基关系只要属于大模型 N，
其传递坍塌和坍塌图都已经属于 J_α。关系不必外延。 -/
theoremₛ Ra_card_d.small_collapse_l (hw : M.IsOmega ω) (wa : M.mem ω α)
    (og : M.IsOrdinal γ) (ln : Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (ka : M.mem κ α) (card : Ra_card_d α N) (size : Ra_local_size_d κ α N)
    (ba : M.mem b α) (lw : Ja_value_d A b W) (dn : M.mem D N) (dw : M.MemberSubset D W)
    (rn : M.mem R N) (rel : M.IsSetRelationOn I R D) (col : Wc_map_d D R Y F) :
    ∃ X, Ja_value_d A α X ∧ Ra_height_d α X ∧ M.mem Y X ∧ M.mem F X := by
  haveₛ⟨r,_,ra,lr,wide⟩ := card.limit_bound_l Z hw wa og ln ka size
  haveₛ⟨ag,lim,X,lx,ht,local',cut⟩ := card.successor_level_l Z hw lr og ln ra wide acc
  have xn := ja_value_mem_l K ag lx ln
  have wx := ja_value_mem_l K ba lw lx
  have ne : Nonempty {x // M.mem x X} := ⟨⟨W,wx⟩⟩
  have model := cut.model_l Z hw lr lim lx ht ra local' xn ne
  have same := cut.agree_l Z hw lim lx ht ra local'
  have cx := (ja_value_closed_l K lim.1 lx).1
  have cn := (ja_value_closed_l K og ln).1
  have dx := same.subset_l k cx cn wx dn dw
  haveₛ⟨P,px,prod⟩ := ja_prod_l k cx dx dx
  have rx : M.mem R X := by
    refine same.subset_l k cx cn px rn fun p pr => ?_
    haveₛ⟨u,v,key⟩ := rel.1 p pr
    haveₛ⟨ud,vd⟩ := rel.2 u v ⟨p,key,pr⟩
    exact (prod p).mpr ⟨u,ud,v,vd,key⟩
  haveₛ⟨U,G,ux,gx,internal⟩ := rt_relation_collapse_l Z.1 (ja_value_trans_l K lx) ne
    (ZFCMinus.models_kp_l model) (ja_minus_separation_l model) dx rx (col.well_founded_l k)
  exact ⟨X,lx,ht,internal.unique_l Z col ▸ ux,internal.graph_unique_l Z col ▸ gx⟩

end YesMetaZFC.SetTheory.InnerModel
