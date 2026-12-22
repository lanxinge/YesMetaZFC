import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize

/-! # 低关系谓词的可接受性

在新增子集的序数 κ 处，只要求谓词是 κ 上的关系。
去掉 κ 的有限尾，再把它扩大到下一个极限 r。在同一宏后继内先把旧层
编号到 r，再用 r 的两段自然数交错编号回 κ。空谓词因此在每一层可接受。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable {O d n m : M.Domain}

section
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (step : Ja_step_d A X Y) (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X)
include hw oa lx step ob ly lim ht

private theoremₛ ja_tail_number_l (ok : M.IsOrdinal κ) (kt : M.mem κ θ) (kw : ¬ M.mem κ ω)
    (ky : M.mem κ Y) (ty : M.mem θ Y) (rel : M.IsSetRelationOn I A κ)
    (wy : M.mem W Y) (wk : M.MemberSubset W κ) (out : ¬ M.mem W X) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X κ := by
  have xy := (ja_step_spec_l K step).2.2
  have ow := hw.isOrdinal k
  obtain_dep ⟨u,n,_,_,tail⟩ := oc_tail_exists_l Z hw lim kt
  obtain ⟨nw,base,sum⟩ := tail.value_l Z hw
  have lu : M.IsLimitOrdinal u := base.resolve_left fun zero =>
    kw ((ZF.ordinalAddition_empty_left Z I zero n (ow.mem nw) κ sum).symm ▸ nw)
  have uk := ZF.ordinalAddition_left_eq_or_mem Z I (ow.mem nw) sum
  have ut := uk.elim (fun e => e.symm ▸ kt) (lim.1.transitive κ kt u)
  obtain_dep ⟨r,add,_⟩ := ZF.ordinalAddition_existsUnique Z I u ow
  have lr := (ZF.ordinalAddition_isNormalOrdinalFunction Z I lu.1).limit_value (hw.isLimitOrdinal k) add
  have kr := (ZF.ordinalAddition_mem_iff Z I ow add).mpr (.inr ⟨n,nw,sum⟩)
  have rt : M.MemberSubset r θ := by
    intro x xr
    rcases (ZF.ordinalAddition_mem_iff Z I ow add).mp xr with xu | ⟨m,mw,xm⟩
    · exact lim.1.transitive u ut x xu
    · exact ZF.oa_finite_bound_l Z I hw lim ut mw xm
  have first : M.mem r Y ∧ ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X r := by
    rcases KP.ordinal_trichotomy_l k lr.1 lim.1 with eq | lt | gt
    · exact eq.symm ▸ And.intro ty (ja_level_number_l Z hw oa lx lim ht ob ly xy)
    · have rx := ((ht r).mp lt).1
      have sub := lr.1.transitive κ kr
      have rel' : M.IsSetRelationOn I A r := ⟨rel.1,fun i j ij =>
        ⟨sub _ (rel.2 i j ij).1,sub _ (rel.2 i j ij).2⟩⟩
      exact ⟨(ja_step_spec_l K step).2.1 _ rx,ja_new_subset_number_l Z hw lr oa lx step rel' rx wy
        (fun x h => sub x (wk x h)) out⟩
    · exact (KP.mem_irrefl_d k θ (rt _ gt)).elim
  obtain_dep ⟨ry,f,fy,inj⟩ := first
  obtain_dep ⟨g,gy,code⟩ := ja_tail_into_l Z hw ob ly lu ry add
  have uy := ja_value_trans_l K ly θ ty u ut
  obtain_dep ⟨p,py,num⟩ := ja_comp_inj_l Z ob ly xy ry uy fy gy inj code
  obtain_dep ⟨j,jy,inc,_⟩ := ja_inclusion_l Z ob ly uy ky (uk.elim
    (fun e => e ▸ fun _ h => h) (fun h => ok.transitive u h))
  exact ja_comp_inj_l Z ob ly xy uy ky py jy num inc

end

theoremₛ ja_bounded_accept_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (step : Ja_step_d A X Y) (rel : M.IsSetRelationOn I A κ) (ky : M.mem κ Y) (ok : M.IsOrdinal κ)
    (wy : M.mem W Y) (wk : M.MemberSubset W κ) (out : ¬ M.mem W X) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X κ := by
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K A b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lx lu)
  have xy := (ja_step_spec_l K step).2.2
  by_cases ne : ∃ x, M.mem x X
  · obtain_dep ⟨x,xx⟩ := ne
    obtain_dep ⟨θ,ty,ht⟩ := ja_ordinal_part_l Z ob lu xy
    have lim := Ra_height_d.nonempty_limit_l Z oa lx (show Ra_height_d θ X from ht) xx
    have easy (sub : M.MemberSubset θ κ) :
        ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X κ := by
      obtain_dep ⟨f,fy,code⟩ := ja_level_number_l Z hw oa lx lim ht ob lu xy
      obtain_dep ⟨g,gy,inc,_⟩ := ja_inclusion_l Z ob lu ty ky sub
      exact ja_comp_inj_l Z ob lu xy ty ky fy gy code inc
    rcases KP.ordinal_trichotomy_l k ok lim.1 with eq | lt | gt
    · exact easy (eq ▸ fun _ h => h)
    · have kw (small : M.mem κ ω) : False :=
        out (rd_finite_mem_l Z hw (ja_value_closed_l K oa lx).1 xx
          ⟨κ,small,ZF.exists_inclusionInjection Z I wk⟩
          (fun y h => (ja_value_trans_l K lx κ ((ht κ).mp lt).1 y (wk y h))))
      exact ja_tail_number_l Z hw oa lx step ob lu lim ht ok lt kw ky ty rel wy wk out
    · exact easy (ok.transitive θ gt)
  · obtain_dep ⟨f,fy,inj,_⟩ := ja_inclusion_l Z ob lu xy ky (fun x hx => (ne ⟨x,hx⟩).elim)
    exact ⟨f,fy,inj⟩

/-- 纯 Jensen 层级的每个宏后继都满足可接受性。 -/
theoremₛ ja_empty_acceptable_l (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x A) (oc : M.IsOrdinal c) :
    Ra_acceptable_d k A c := by
  rintro a ac X Y lx step κ ky ok ⟨W,wy,out,wk⟩
  exact ja_bounded_accept_l Z hw (oc.mem ac) lx step
    ⟨fun x hx => (empty x hx).elim,fun _ _ ⟨p,_,h⟩ => (empty p h).elim⟩ ky ok wy wk out

end YesMetaZFC.SetTheory.InnerModel
