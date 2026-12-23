import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Records

/-! # 活动行测试域的两种高度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X S j d P x a b A V n t h F χ m L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在有内部后继基数时取它的层。在临界点已是顶基数时，所有
较小序数都有内部编号，故整个源层都能充当测试域。 -/
theoremₛ Eg_test_bound_d.layer_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lim : M.IsLimitOrdinal L) (lx : InnerModel.Ja_value_d A L X)
    (ht : Ra_height_d L X) (acc : Ra_acceptable_d k A L)
    (bound : Eg_test_bound_d d L X b) :
    M.IsLimitOrdinal b ∧ ∃ V, InnerModel.Ja_value_d A b V ∧
      Ra_height_d b V ∧ Ra_agree_d d V X := by
  haveₛ⟨db,_,num,h⟩ := bound
  rcases h with rfl | card
  · exact ⟨lim,X,lx,ht,((ht _).mp db).1,(fun _ h => h),
      ja_enumerable_l Z hw lim lx ht db num,(fun _ h _ => h)⟩
  haveₛ⟨_,lb,V,lv,hv,small,cut⟩ := card.successor_level_l Z hw ld lim.1 lx db num acc
  exact ⟨lb,V,lv,hv,cut.agree_l Z hw lb lv hv db small⟩

omit Z in
/-- 已知一个合法支撑命中了一份测试，测试属于导出图的源，
并有相应的正确元数。 -/
theoremₛ Eg_row_at_d.test_l (l : M.Models KP)
    (row : Eg_row_at_d l ω P d L F X A χ)
    (fa : Fn0_d n L a) (hit : Eg_hit_d F a x) :
    M.mem x X ∧ Eg_arity_d d n x := by
  haveₛ⟨_,_,_,_,_,⟨_,_,_,fin,_⟩,_,_,_,fam⟩ := row
  have map := (ra_fin_map_iff_l l).mp fin
  haveₛ⟨U,au,xu⟩ := hit
  haveₛ⟨_,m,S,ga,sp,measure⟩ := (fam.2.2 _ _).mp au
  obtain rfl := fa.domain_eq_l l.1 ga
  haveₛ⟨sub,_,xy,_⟩ := (measure _).mp xu
  exact ⟨map.inject.1.input_mem_of_pairMember xy,fun t h => (sp t).mp (sub _ h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
