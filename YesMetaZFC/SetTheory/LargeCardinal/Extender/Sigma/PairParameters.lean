import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.NextTheory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairEarlier
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Solidity

/-! # 最早缺失对在像中的参数界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y b A n z h H F p u m B : M.Domain}
variable {J L Q U G ζ ρ τ ν θ p' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 逐点送出有限参数，用逐点像上确界作末界。
即便末界等于最低参数，取像后也只要求它不高于该位的像。 -/
theoremₛ Eu_action_d.valid_pair_l (img : Ra_image_union_d j ρ τ)
    (hp : Rmp_valid_d k ω ρ p ζ) (pp : Rd_entry_d p p' j)
    (lim : M.IsLimitOrdinal ζ') (move : Ra_image_union_d j ζ ζ') :
    Rmp_valid_d k ω τ p' ζ' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  have ty := uq.collapse.transitive
  have cx := uq.source.amenable.1
  have m := act.elementary.s0_l I
  have finmap := m.fin_map_l k uq.source.model uq.target tr ty
  have nat := cx.naturals_l Z hw (m.inject.1.input_mem_of_pairMember pp)
  haveₛ⟨fin,part⟩ := m.finite_image_l Z hw uq.source.model uq.target tr ty cx nat pp hp.1.1.1
  haveₛ⟨ν,_,sup,step⟩ := act.sup_l Z top
  obtain rfl := Z.1.eq_of_same_members τ ν fun y => (img y).trans (sup y).symm
  haveₛ⟨_,_,_,_,_,hu,_⟩ := top.layer.initial
  have high y (yp : M.mem y p') : M.mem y τ ∧ M.MemberSubset ζ' y := by
    haveₛ⟨i,ip,iy⟩ := (part _).mp yp
    have ir := hp.1.1.2.1 i ip
    have oy := (m.ordinal_l k uq.source.model uq.target tr ty iy).mp ((hu _).mp ir).2
    refine ⟨step _ _ ir iy,fun z h => ?_⟩
    haveₛ⟨x,xz,u,xu,zu⟩ := (move _).mp h
    exact oy.transitive _ ((finmap.member xu iy).mp (hp.1.1.2.2 _ ip _ xz)) _ zu
  refine ⟨⟨⟨fin,fun _ h => (high _ h).1,fun _ h => (high _ h).2⟩,
    lim.1,lim.2.1,?_⟩,hw.subset_limitOrdinal k lim⟩
  intro x h
  haveₛ⟨i,iz,y,iy,xy⟩ := (move _).mp h
  exact (img _).mpr ⟨i,hp.1.2.2.2 _ iz,y,iy,xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
