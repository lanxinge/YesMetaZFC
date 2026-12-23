import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 可接受层中奇异基数的局部后继
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X d g i y a b r A H v α μ T U ξ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 在可接受的层里，内部奇异基数下方有共尾多个内部基数。
给定高度 ξ，把它和一条共尾图的长度一起放进更早层，再取该层高度的内部后继。 -/
theoremₛ Ra_cf_d.limit_cardinals_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (wm : M.mem ω μ) (card : Ra_card_d μ X)
    (dm : M.mem d μ) (cf : Ra_cf_d d μ X) :
    ∀ ξ, M.mem ξ μ → ∃ θ, M.mem ξ θ ∧ M.mem θ μ ∧ Ra_card_d θ X := by
  haveₛ⟨b,H,ba,lb,lh,ht⟩ := card.level_l Z hw oa lx wm
  intro ξ xm
  haveₛ⟨r,T,rm,_,⟨a,ot,lt,pt⟩,xt,dt⟩ := ja_layer_pair_l Z lb lh ht ((ht _).mp xm).1 ((ht _).mp dm).1
  have lr := pt.nonempty_limit_l Z ot lt dt
  have dr := (pt d).mpr ⟨dt,cf.2.2.1⟩
  have xr := (pt ξ).mpr ⟨xt,card.2.1.mem xm⟩
  have rx := ja_value_trans_l K lx _ card.1 _ rm
  haveₛ⟨θ,rt,sub,big,num⟩ := ja_internal_next_l Z oa lx lr.1 rx card.2.1 card.1 (card.2.2 _ rm)
  refine ⟨θ,big.2.1.transitive _ rt _ xr,?_,big⟩
  rcases KP.ordinal_trichotomy_l k big.2.1 card.2.1 with eq | tm | mt
  · subst θ
    haveₛ⟨_,lm,U,lu,hu,small,cut⟩ := card.successor_level_l Z hw lr oa lx rt num acc
    haveₛ⟨g,gx,fn,co⟩ := cf.2.2.2.2.1
    haveₛ⟨v,vm,bd⟩ := cut.bounded_l Z hw lr lm.1 lu lm hu rt small gx (fn0_function_l k fn).1
    haveₛ⟨i,id',y,ym,iy,vy⟩ := co _ vm
    have yv := bd _ _ (lr.1.transitive _ dr _ id') ym iy
    exact (KP.mem_irrefl_d k v ((lm.1.mem vm).transitive _ yv _ vy)).elim
  · exact tm
  exact (KP.mem_irrefl_d k μ (sub _ mt)).elim

end YesMetaZFC.SetTheory.InnerModel
