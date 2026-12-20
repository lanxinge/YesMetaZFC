import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapProjection

/-! # 首个遗漏层上实际出现的一元可定义子集

先在低层固定平方的编号图，再在宏后继给新关系编号。若编号已在低层，
沿同一图取原像就能恢复原关系。因而测试等级的最小化只需从一元集合开始。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω i R η L a X Y c S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (lev : Ja_value_d R η L) (ht : Ra_height_d η L)
  (ie : M.mem i η) (gap : Ra_first_gap_d R η L a X Y)
include Z hw lev ht ie gap

theoremₛ Ra_first_gap_d.unary_l :
    ∃ u W, M.mem i u ∧ M.mem ω u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧
      M.mem W Y ∧ M.MemberSubset W u ∧ ¬ M.mem W L := by
  have lim := ht.limit_l K lev ⟨i,ie⟩
  obtain_dep ⟨v,ve,T,ty,small,out⟩ := gap.new
  obtain_dep ⟨w,we,lw,iw,vw⟩ := ja_inner_limit_pair_l Z lim lev ht ie ve
  obtain_dep ⟨u,ue,lu,wu⟩ := ja_inner_limit_l Z lim lev ht we
  have ωu := ordinal_down_l k (hw.isOrdinal k) lu.1 (ra_limit_omega_l Z hw lw) wu
  have vu := lu.1.transitive w wu v vw
  have ul := ((ht u).mp ue).1
  obtain_dep ⟨Q,f,_,fl,sq,inj⟩ := ja_square_into_l Z hw lim.1 lev lu ul
  have small' := small.mono_l (lu.1.transitive v vu)
  suffices ∃ W, M.mem W Y ∧ M.MemberSubset W u ∧ ¬ M.mem W L by
    obtain_dep ⟨W,good⟩ := this
    exact ⟨u,W,lu.1.transitive w wu i iw,ωu,ue,lu,good⟩
  rcases (ra_bounded_iff_l sq).mp small' with sub | sub
  · exact ⟨T,ty,sub,out⟩
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨V,lv⟩ := ja_value_exists_l K R b
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ab gap.level lv)
  have ly := fun x h => (ja_step_spec_l K gap.step).2.1 x (ja_value_mono_l K gap.above lev gap.level x h)
  obtain_dep ⟨W,wy,low,read⟩ := ja_compress_subset_l Z ob lv (ly u ul) (ly f fl) inj ty sub
  exact ⟨W,wy,low,fun wl => out (ja_preimage_mem_l Z lim.1 lev fl wl read)⟩

/-- 新集合在 X 外，定义它的程序及所有集合参数都按 X 的内部语言给出。 -/
theoremₛ Ra_first_gap_d.definable_l (rel : M.IsSetRelationOn I R i) (hs : Spred_d I c X R S) :
    ∃ u W, M.mem i u ∧ M.mem ω u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧ M.mem W Y ∧
      M.MemberSubset W u ∧ ¬ M.mem W L ∧ ¬ M.mem W X ∧ Ra_def_subset_d I ω c X u W := by
  obtain_dep ⟨u,W,iu,ωu,ue,lu,wy,wu,wl⟩ := gap.unary_l Z hw lev ht ie
  have ix := ja_value_ordinals_l K gap.ordinal gap.level i (gap.above i ie)
  have rx := (ja_value_closed_l K gap.ordinal gap.level).relation_l k ix rel
  have ux := ja_value_ordinals_l K gap.ordinal gap.level u (gap.above u ue)
  have sub := ja_value_trans_l K gap.level u ux
  have cut := ra_cut_iff_l.mpr (fun z => (and_iff_right_of_imp (hs.2.1 z)).symm)
  have uy := (ja_step_spec_l K gap.step).2.1 u ux
  exact ⟨u,W,iu,ωu,ue,lu,wy,wu,wl,fun wx => wl (gap.old ue wx (.inl wu)),
    (ja_step_def_iff_l Z hw gap.ordinal gap.level rx gap.step hs cut uy sub wu).mp wy⟩

end YesMetaZFC.SetTheory.InnerModel
