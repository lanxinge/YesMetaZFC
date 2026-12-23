import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFirst

/-! # 一级投射的下界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y b δ z h H D F q p E B : M.Domain}
variable {J L Q T U G σ τ ν δ' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act
variable (pr : Ra_pr1_d k ω c X σ) (dst : Ra_pr1_d k ω b Y τ)
include pr dst

/-- 若目标的第一投射不超过 j(δ)，在 j(δ) 上的完整变参数表中
便能取出目标投射处缺失的那个截面。 -/
theoremₛ Eu_action_d.lower_l (ds : M.mem δ σ) (dd : Rd_entry_d δ δ' j) :
    M.mem δ' τ := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨⟨_,_,⟨_,_,lx⟩,_,_,_,ob,ly⟩,cy⟩ := u1.level_l Z
  have ty := u1.collapse.transitive
  have od := ((act.elementary.s0_l I).ordinal_l k u1.source.model u1.target
    (ja_value_trans_l K lx) ty dd).mp (pr.1.mem ds)
  have dy := act.elementary.inject.1.output_mem_of_pairMember dd
  refine dst.above_tables_l Z hw ob ly u1.target cy od dy (fun x xy => ?_)
  haveₛ⟨p,pa,_⟩ := act.diagonal dd
  haveₛ⟨q,_,qx⟩ := u1.collapse.onto x xy
  haveₛ⟨_,T,_,rt,tab,_⟩ := act.bounded_table_l Z pr ds dd (.inr rfl) pa qx
  exact ⟨T,(u1.collapse.function.bound_l rt).2,tab⟩

/-- j 在源投射以下的逐点像的上确界仍不超过目标投射。 -/
theoremₛ Eu_action_d.bound_l :
    ∃ ν, M.IsLimitOrdinal ν ∧ Ra_image_union_d j σ ν ∧ M.MemberSubset ν τ ∧
      ∀ i y, M.mem i σ → Rd_entry_d i y j → M.mem y ν := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := u1.order
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,other,sub⟩ := ra_pr1_exists_l Z hw u1.source.model tr
  obtain rfl := pr.unique_l k other
  have fin := (act.elementary.s0_l I).fin_map_l k u1.source.model u1.target tr u1.collapse.transitive
  have el : Spred_s1_emb_d I X B Y U j := ⟨c,R,b,S,u1.source.model,u1.target,act.elementary⟩
  have map := el.bounded_l k tr u1.collapse.transitive
  haveₛ⟨ν,lim,img,step⟩ := map.limit_image_l Z fin (ja_pr1_limit_l Z hw oa lx sub pr) sub
  refine ⟨ν,lim,img,fun z zn => ?_,step⟩
  haveₛ⟨i,is',y,iy,zy⟩ := (img z).mp zn
  exact dst.1.transitive _ (act.lower_l Z pr dst is' iy) _ zy

end YesMetaZFC.SetTheory.LargeCardinal
