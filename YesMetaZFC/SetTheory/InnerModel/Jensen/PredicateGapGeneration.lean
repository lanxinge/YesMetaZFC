import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedCount
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # 首个遗漏层的生成元与层内单射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω η R i v L a X Y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (lim : M.IsLimitOrdinal η) (lev : Ja_value_d R η L) (ht : Ra_height_d η L)
include Z lim lev ht

/-- 若极限层的指标等于其序数高度，则较早层的高度给出共尾的极限序数。 -/
theoremₛ ja_inner_limit_l (ie : M.mem i η) :
    ∃ u, M.mem u η ∧ M.IsLimitOrdinal u ∧ M.mem i u := by
  obtain_dep ⟨b,be,ib⟩ := lim.2.2 i ie
  have ob := lim.1.mem be
  obtain_dep ⟨B,lb⟩ := ja_value_exists_l K R b
  obtain_dep ⟨u,ul,read⟩ := ja_ordinal_part_l Z lim.1 lev (ja_value_mem_l K be lb lev)
  have tr := ja_value_trans_l K lb
  have ou : M.IsOrdinal u := KP.ordinal_of_transitive_l k
    (fun x xu y yx => (read y).mpr ⟨tr x ((read x).mp xu).1 y yx,((read x).mp xu).2.mem yx⟩)
    (fun x xu => ((read x).mp xu).2)
  have iu := (read i).mpr ⟨ja_value_ordinals_l K ob lb i ib,lim.1.mem ie⟩
  refine ⟨u,(ht u).mpr ⟨ul,ou⟩,⟨ou,⟨i,iu⟩,?_⟩,iu⟩
  intro x xu
  obtain_dep ⟨s,os,xs⟩ := KP.ordinal_successor_l k (ou.mem xu)
  exact ⟨s,(read s).mpr ⟨rd_succ_closed_l k (ja_value_closed_l K ob lb).1
    ((read x).mp xu).1 xs,os⟩,xs.predecessor_mem⟩

/-- 极限界可以同时越过两个指定的低序数。 -/
theoremₛ ja_inner_limit_pair_l (ie) (ve : M.mem v η) :
    ∃ u, M.mem u η ∧ M.IsLimitOrdinal u ∧ M.mem i u ∧ M.mem v u := by
  rcases KP.ordinal_trichotomy_l k (lim.1.mem ie) (lim.1.mem ve) with rfl | lt | gt
  · balance via [ja_inner_limit_l Z lim lev ht ve]
  · obtain_dep ⟨u,ue,h,vu⟩ := ja_inner_limit_l Z lim lev ht ve
    exact ⟨u,ue,h,h.1.transitive v vu i lt,vu⟩
  · obtain_dep ⟨u,ue,h,iu⟩ := ja_inner_limit_l Z lim lev ht ie
    exact ⟨u,ue,h,iu,h.1.transitive i iu v gt⟩

/-- 同时越过谓词支撑与新关系的域。每个真后层中都能读出 η 到该界的单射。 -/
theoremₛ Ra_first_gap_d.number_l (hw : M.IsOmega ω) (ie) (rel : M.IsSetRelationOn I R i)
    (gap : Ra_first_gap_d R η L a X Y) :
    ∃ u s x, M.mem i u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧ M.SuccessorOf s u ∧
      M.mem x Y ∧ Ra_bounded_d u x ∧ ¬ M.mem x L ∧ Ra_generated_d k ω R Y s x ∧
      ∀ {c W}, M.IsOrdinal c → Ja_value_d R c W → M.mem Y W →
        ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f η u := by
  obtain_dep ⟨v,ve,x,xy,low,new⟩ := gap.new
  obtain_dep ⟨u,ue,h,iu,vu⟩ := ja_inner_limit_pair_l Z lim lev ht ie ve
  have sub := low.mono_l (h.1.transitive v vu)
  obtain_dep ⟨s,us,gen⟩ := gap.generated_l Z hw lim.1 (h.1.transitive i iu) ue rel xy sub new
  refine ⟨u,s,x,iu,ue,h,us,xy,sub,new,gen,?_⟩
  intro c W oc lw yw
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨T,lt⟩ := ja_value_exists_l K R b
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ab gap.level lt)
  have ey := ja_value_ordinals_l K ob lt η (ordinal_down_l k lim.1 ob gap.above ab.predecessor_mem)
  have uy := ja_value_trans_l K lt η ey u ue
  obtain_dep ⟨f,fw,inj⟩ := gen.number_l Z hw h uy ob lt oc lw yw
    (fun j js => ((us j).mp js).imp_right (Z.1.eq_of_same_members j u))
  have subY := ja_value_trans_l K lw Y yw
  exact ja_restrict_injection_l Z oc lw fw (subY η ey) (subY u uy) inj (ja_value_trans_l K lt η ey)

end YesMetaZFC.SetTheory.InnerModel
