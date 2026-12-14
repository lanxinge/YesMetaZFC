import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPlacement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenability

/-! # 以最大可迭代层承载原层的全部扩张
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j Q : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

/-- 原模型与承载层在 κ 的子集和二元关系上相合。代表的值可以远高于 κ。 -/
structure Dj_ambient_d (l : M.Models KP) (ω κ X U δ Y V j Λ : M.Domain) : Prop where
  host : Dj_host_d κ Λ
  leg : Dj_leg_d l κ X U δ Y V j
  orig : M.MemberSubset U X
  range : M.mem Y Λ
  trace : M.mem V Λ
  index : M.mem κ δ
  wd : M.mem ω δ
  regular : M.IsRegularCardinal (kp_pair_l l) δ
  maximum : ∃ F b W, Oc_club_filter_d δ F ∧ Dj_club_top_d l δ F b Λ W ∧ Ra_cut_d F Y V
  moves : ∃ H S, Fs_layer_d l ω δ Y H S ∧ ∀ ⦃i r f g⦄, Ot_shift_d (kp_pair_l l) δ i r f → Rd_entry_d f g H →
    Dj_base_d l δ Y V δ Y V g ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g

namespace Dj_ambient_d
variable (d : Dj_ambient_d k ω κ X U δ Y V j Λ)
include d

/-- 先把临界点上的低关系凝聚为生成鼠模型。 -/
theoremₛ low_l {R} (hw : M.IsOmega ω) (sq : M.IsCartesianProduct I Q κ κ)
    (rl : M.mem R Λ) (sub : M.MemberSubset R κ ∨ M.MemberSubset R Q) :
    Dj_core_d k ω R := by
  obtain_dep ⟨_,_,_,_,⟨_,_,_,it,_⟩,_⟩ := d.maximum
  obtain_dep ⟨b,B,P,m,_,rb,_⟩ := sub.elim
    (it.ordinal_subset_mouse_l Z hw d.index rl) (fun h => it.relation_gen_l Z hw d.index sq h rl)
  obtain_dep ⟨s,code⟩ := pc_triple_exists_l k b B P
  exact dj_core_of_single_l Z (.inr ⟨s,⟨b,B,P,code,m⟩,
    (Dj_mouse_construct_d.coordinates_l Z code).2.1.transitive_l Z rb⟩)

/-- 任一层内的 κ 自映射均可由其迭代像限制到 κ 恢复。 -/
theoremₛ projection_l {p} (px : M.mem p X) (fn : Fn0_d κ κ p) : M.mem p Λ := by
  obtain ⟨s,_,_,fix⟩ := d.leg.base_l Z d.orig
  obtain_dep ⟨P,py,pp⟩ := (s.inject_l Z).1.2.2 p px
  obtain_dep ⟨_,_,oa,lev⟩ := d.host.2
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  have read x y : φ.denote ρ y x ↔ Rd_entry_d x y P := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨r,rl,fr,pick⟩ := ja_uniform_l Z oa lev d.host.1 d.host.1 φ ρ
    (fun _ => d.host.trans_l Z Y d.range P py) (by
      intro x xk
      obtain_dep ⟨y,yk,xy⟩ := fn.2.1 x xk
      exact ⟨y,yk,(read x y).mpr ((s.edge_l Z (fix x xk) (fix y yk) pp).mp xy)⟩)
  suffices r = p from this ▸ rl
  apply fr.ext_l Z.1 fn
  intro x xk
  obtain_dep ⟨y,yk,xy⟩ := fr.2.1 x xk
  exact ⟨y,xy,(s.edge_l Z (fix x xk) (fix y yk) pp).mpr ((read x y).mp (pick x y xy))⟩

end Dj_ambient_d

variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

/-- 在严格大于原层大小的正则点比较。若没有最大层，则 J[F] 已经给出可测基数。 -/
theoremₛ Dj_iterable_d.ambient_l (hw : M.IsOmega ω) (it : Dj_iterable_d l κ X U)
    (ux : M.MemberSubset U X) (no : ¬ Im_measurable_d z) :
    ∃ δ Y V j Λ, Dj_ambient_d l ω κ X U δ Y V j Λ := by
  obtain_dep ⟨δ,H,F,kd,wd,reg,hh,club,xh⟩ := dj_club_above_l C hw (it.stage_l z).ordinal X
  obtain_dep ⟨μ,md,sm⟩ := ZF.hmem_size_l J z ((hh X).mp xh)
  obtain_dep ⟨Y,V,p,_,cut,a,oa,ly⟩ := it.regular_iterate_l C hw reg wd md sm club
  rcases dj_club_top_or_measurable_l C hw wd reg club it with ⟨b,Λ,W,top⟩ | ⟨cm,_,d,_,meas⟩
  · obtain_dep ⟨j,S,T,leg,sys,root⟩ := p.shift_l z hw wd reg ux
    obtain ⟨_,yl,vl⟩ := top.place_l C hw wd reg club oa ly cut sys
    have kl := ja_value_trans_l (ZF.models_kpi_l z) top.2.1 Y yl κ (sys.trans δ sys.index κ kd)
    exact ⟨δ,Y,V,j,Λ,⟨kl,F,b,top.1,top.2.1⟩,leg,ux,yl,vl,kd,wd,reg,
      ⟨F,b,W,club,top,cut⟩,S,T,sys,root⟩
  · exact (no ⟨ja_model_l z F,Subtype.val,cm,ja_class_l z F,d,meas⟩).elim

end YesMetaZFC.SetTheory.InnerModel
