import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation

/-! # Jensen 规范序只依赖层内的谓词迹

每个点都落在层内某个有序微层中。微层的证书可以把谓词换成同迹谓词，
因而这个点以前的全序也不变。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Ra_ordered_d (A X L : M.Domain) : Prop where
  level : Ra_level_d A X
  order : ∃ α, M.IsOrdinal α ∧ Ra_order_value_d A α X L

theoremₛ Ra_order_value_d.bound_l (K : M.Models KPi) (oa : M.IsOrdinal α)
    (h : Ra_order_value_d A α X L) : Rw_bound_d X L := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨Y,hu,hr,read⟩ := ra_order_value_equation_l K h
  intro p pl
  obtain_dep ⟨W,T,wt,pt⟩ := (rp_union_entry_l hr p).mp pl
  obtain_dep ⟨b,ba,U,R,r,step⟩ := (read W T).mp wt
  have wo := (ra_order_coherence_l K (oa.mem ba) r).2.1
  obtain_dep ⟨x,xw,y,yw,xy⟩ := (ra_order_step_correct_l k wo step).2.2.1 p pt
  exact ⟨x,(rp_union_entry_l hu x).mpr ⟨W,T,wt,xw⟩,y,(rp_union_entry_l hu y).mpr ⟨W,T,wt,yw⟩,xy⟩

namespace Ra_ordered_d
variable (s : Ra_ordered_d A X L)
include s Z

theoremₛ well_l : M.IsSetCodedWellOrder I L X := by
  obtain_dep ⟨_,op,ord⟩ := s.order
  exact (ra_order_coherence_l K op ord).2.1

theoremₛ trans_l : M.TransitiveSet X := by
  obtain_dep ⟨_,_,lx⟩ := s.level
  exact ja_value_trans_l K lx

theoremₛ closed_l : Ra_closed_d A X := by
  obtain_dep ⟨_,oa,lx⟩ := s.level
  exact ja_value_closed_l K oa lx

/-- 两个谓词在同一宏层上相同，规范序图就完全相同。 -/
theoremₛ congr_l (t : Ra_ordered_d B X P) (same : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B)) :
    L = P := by
  obtain_dep ⟨a,oa,lx⟩ := s.level
  obtain_dep ⟨b,ob,ly⟩ := t.level
  obtain_dep ⟨α,op,ord⟩ := s.order
  obtain_dep ⟨β,oq,ord'⟩ := t.order
  apply (s.well_l Z).linear.1.eq_of_pairMember_iff Z.1 (t.well_l Z).linear.1
  intro x y
  by_cases yx : M.mem y X
  · obtain_dep ⟨r,T,tx,R,or',tr,yt⟩ := ja_order_cover_l Z oa lx yx
    have cert := (ja_order_seg_cert_l Z oa lx tx same).mpr ⟨r,or',tr⟩
    obtain_dep ⟨u,ou,tu⟩ := (ja_order_seg_cert_l Z ob ly tx (fun _ _ => Iff.rfl)).mp cert
    exact ((ra_order_inside_l K or' op tr ord tx).2 x y yt).trans
      ((ra_order_inside_l K ou oq tu ord' tx).2 x y yt).symm
  · exact iff_of_false (fun xy => yx ((ord.bound_l K op).entry_l xy).2)
      (fun xy => yx ((ord'.bound_l K oq).entry_l xy).2)

theoremₛ trace_l (cut : Ra_cut_d A X U) : Ra_ordered_d U X L := by
  obtain_dep ⟨a,oa,lx⟩ := s.level
  have lu := ja_value_trace_l K oa lx cut
  obtain_dep ⟨γ,P,og,ord⟩ := ja_order_rep_l Z oa lu
  have t : Ra_ordered_d U X P := ⟨⟨a,oa,lu⟩,γ,og,ord⟩
  exact (s.congr_l Z t fun x hx => ⟨cut.2 x hx,fun h => (cut.1 x h).2⟩).symm ▸ t

end Ra_ordered_d
end YesMetaZFC.SetTheory.InnerModel
