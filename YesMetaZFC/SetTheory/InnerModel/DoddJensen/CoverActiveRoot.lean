import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosedImage

/-! # 缺口的前驱来自迭代根

根以下的低表在迭代图上固定。若首个缺口的层号在像中有偏差，
较早一侧的新低表就会出现在较晚一侧的旧层中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {η B d X U θ T V a W Y b R S f x v : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_leg_d
variable (leg : Dj_leg_d k d X U θ T V f)
include leg

theoremₛ bounded_l (vd : M.mem v d) (bd : Ra_bounded_d v x) :
    (M.mem x X ↔ M.mem x T) ∧ (M.mem x X → Rd_entry_d x x f) := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,run,_,si,sj,m⟩ := leg
  have h := (dj_history0_iff_l k).mp run
  have lim := (h.stages _ _ _ _ _ _ si).1.limit_l
  obtain_dep ⟨H,rank⟩ := ZF.v_exists_l I Z lim.1
  obtainₛ Q,sq := ⟪v ×ₖ v⟫
  have vh := ZF.v_ordinal_mem_l I Z rank vd
  exact h.low_rank_l Z m si sj (.inr rfl) rank x (((ra_bounded_iff_l sq).mp bd).elim
    (v_subset_mem_l I rank vh) (v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim vh vh sq)))

theoremₛ gap_l (ux : M.MemberSubset U X) (ed : M.MemberSubset η d)
    (src : Dj_active_gap_d η B d X U b R S) (dst : Dj_active_gap_d η B θ T V a W Y) :
    Rd_entry_d b a f ∧ Rd_entry_d R W f := by
  obtain ⟨m,_,_,_⟩ := leg.base_l Z ux
  obtain_dep ⟨_,oc,lx⟩ := m.level
  have tx := ja_value_trans_l K lx
  have cl := ja_value_closed_l K oc lx
  have rx := src.inside R (ja_step_spec_l K src.step).2.2
  have bx := ra_index_mem_l K src.ordinal src.level rx tx cl.1
  obtain_dep ⟨i,_,bi⟩ := (m.inject_l Z).1.2.2 b bx
  obtain_dep ⟨Q,_,rq⟩ := (m.inject_l Z).1.2.2 R rx
  obtain_dep ⟨_,_,_,_,sx,sy,map⟩ := m.graph
  have fin := map.fin_map_l k sx sy tx m.trans
  obtain ⟨oi,lq⟩ := map.level_l I Z sx sy tx m.trans cl bi rq src.ordinal src.level
  rcases KP.ordinal_trichotomy_l k oi dst.ordinal with rfl | lt | gt
  · exact ⟨bi,ja_value_unique_l K lq dst.level ▸ rq⟩
  · obtain_dep ⟨v,ve,x,xs,bd,out⟩ := src.new
    have xx := (leg.bounded_l Z (ed _ ve) bd).2 (src.inside _ xs)
    obtain_dep ⟨D,step⟩ := ja_step_exists_l K V Q
    have xd := fin.step_l Z cl tx rq src.step step xx xs
    exact (out (dst.old v ve x ((ja_value_equation_l K dst.level x).mpr ⟨i,lt,Q,lq,D,step,xd⟩) bd)).elim
  · obtain_dep ⟨v,ve,x,xy,bd,out⟩ := dst.new
    have low := leg.bounded_l Z (ed _ ve) bd
    have xx := low.2 (low.1.mpr (dst.inside _ xy))
    have xq := (ja_value_equation_l K lq x).mpr ⟨a,gt,W,dst.level,Y,dst.step,xy⟩
    exact (out (src.old v ve x ((fin.member xx rq).mpr xq) bd)).elim

end Dj_leg_d
end YesMetaZFC.SetTheory.InnerModel
