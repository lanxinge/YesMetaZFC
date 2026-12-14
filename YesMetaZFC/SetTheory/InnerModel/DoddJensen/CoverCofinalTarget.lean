import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 一张有界图的共尾值域

从 X 到任意传递集 T 的图，不预设目标是相对 Jensen 层。把 T 限制到
同一张图的所有取值的并，得到真正的传递共尾目标。如果谓词本身已经在
源层，目标谓词是它的像，不用预设全图或整个余域在 K 内。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {X T R V m : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d X T m) (lx : Ra_level_d R X)
include Z s lx

theoremₛ cofinal_target_l :
    ∃ Y, M.MemberSubset Y T ∧ Dj_bounded_map_d X Y m ∧ Ra_cofinal_d Y m ∧
      ∀ y, M.mem y Y ↔ ∃ a b, Rd_entry_d a b m ∧ M.mem y b := by
  obtainₛ Y,sep := ⟪y ∈ T | ∃ a ∈ X, ∃ b ∈ T, rd_entry0_sat_l(a,b,m) ∧ y ∈ b⟫
  have read y : M.mem y Y ↔ ∃ a b, Rd_entry_d a b m ∧ M.mem y b := by
    constructor
    · intro hy
      obtain_dep ⟨_,a,_,b,_,ab,yb⟩ := (sep y).mp hy
      exact ⟨a,b,ab,yb⟩
    · rintro ⟨a,b,ab,yb⟩
      obtain ⟨ax,bt⟩ := s.graph.bound_l ab
      exact (sep y).mpr ⟨s.target b bt y yb,a,ax,b,bt,ab,yb⟩
  obtain_dep ⟨_,_,f⟩ := s.move_trace_l Z R
  obtain_dep ⟨_,_,level⟩ := lx
  have high {a b} (ab : Rd_entry_d a b m) :
      ∃ D F, Rd_entry_d D F m ∧ M.TransitiveSet F ∧ M.mem b F := by
    obtain_dep ⟨D,dx,tr,ad⟩ := ja_transitive_enclosure_l Z level (s.graph.bound_l ab).1
    obtain_dep ⟨F,_,df⟩ := s.graph.2.1 D dx
    exact ⟨D,F,df,f.transitive df tr,(s.member_l ab df).mp ad⟩
  refine ⟨Y,fun y hy => ((sep y).mp hy).1,⟨s.source,?_,?_,s.delta⟩,fun y hy => (read y).mp hy,read⟩
  · intro y hy z zy
    obtain_dep ⟨a,b,ab,yb⟩ := (read y).mp hy
    obtain_dep ⟨D,F,df,tr,bf⟩ := high ab
    exact (read z).mpr ⟨D,F,df,tr y (tr b bf y yb) z zy⟩
  · apply s.graph.retarget_l
    intro a b ab
    obtain_dep ⟨D,F,df,_,bf⟩ := high ab
    exact (read b).mpr ⟨D,F,df,bf⟩

theoremₛ predicate_target_l (rv : Rd_entry_d R V m) :
    ∃ Y, M.MemberSubset Y T ∧ Dj_bounded_map_d X Y m ∧ Ra_cofinal_d Y m ∧
      M.MemberSubset V Y ∧ Ra_fin_map_d k X R Y V m ∧ Ra_level_d V Y := by
  obtain_dep ⟨Y,yt,h,co,_⟩ := s.cofinal_target_l Z lx
  obtain ⟨rx,vy⟩ := h.graph.bound_l rv
  obtain_dep ⟨W,wy,f⟩ := h.move_trace_l Z R
  have eq : W = V := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xw
      obtain_dep ⟨a,b,ab,xb⟩ := co x (wy x xw)
      obtain_dep ⟨D,cut⟩ := ra_cut_exists_l k R a
      obtain_dep ⟨α,oa,level⟩ := lx
      have dx := (ja_value_closed_l K oa level).2 a (s.graph.bound_l ab).1 D cut
      obtain_dep ⟨F,_,df⟩ := h.graph.2.1 D dx
      exact (h.subset_l df rv).mp (fun z zd => (cut.1 z zd).2) x
        ((f.cut ab df cut).2 x xb xw)
    · exact fun xv => ((f.cut rv rv ⟨fun _ u => ⟨u,u⟩,fun _ _ u => u⟩).1 x xv).2
  subst W
  exact ⟨Y,yt,h,co,wy,f,h.move_anchor_level_l Z rx lx f co (s.source R rx) wy⟩

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
