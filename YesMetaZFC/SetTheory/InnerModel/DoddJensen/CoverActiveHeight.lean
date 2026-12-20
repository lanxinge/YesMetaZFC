import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFixed

/-! # 活动提升保留共同正则点及端点形状

θ 在源层时，它的像恰为 θ。若源层只含 θ 以下的序数，判断商点是否
为序数即可在源端取同样的界，不需要在源层中命名 θ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {θ T V R η L a W N j Ξ E x y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Dj_collapse_m k R η L a W N j Ξ)
  (tw : M.MemberSubset θ W) (st : Dj_stage_d θ T V) (et : M.MemberSubset η θ)
  (sub : M.MemberSubset Ξ T) (ce : Oc_club_d θ E)
  (fix : ∀ i, M.mem i E → Rd_entry_d i i t.g)

theoremₛ dj_ordinal_section_l (k : M.Models KP) (od : M.IsOrdinal θ)
    (tr : M.TransitiveSet W) (dw : M.MemberSubset θ W) (out : ¬ M.mem θ W) : Ra_height_d θ W := by
  intro i
  refine ⟨fun h => ⟨dw _ h,od.mem h⟩,?_⟩
  rintro ⟨iw,oi⟩
  rcases KP.ordinal_trichotomy_l k oi od with rfl | lt | gt
  · exact (out iw).elim
  · exact lt
  · exact (out (tr i iw θ gt)).elim

namespace Dj_collapse_m
include t ce fix

theoremₛ contains_l : M.MemberSubset θ t.U := by
  intro i it
  obtain_dep ⟨u,ue,iu⟩ := ce.2 i it
  exact t.iso.transitive u (t.map.inject.1.output_mem_of_pairMember (fix u ue)) i iu

theoremₛ into_l (ot : M.IsOrdinal θ) (xt : M.mem x θ) (xy : Rd_entry_d x y t.g) : M.mem y θ := by
  obtain_dep ⟨u,ue,xu⟩ := ce.2 x xt
  exact ot.transitive u (ce.1.1 u ue) y (t.mem_l Z xy (fix u ue) xu)

include st sub et

theoremₛ under_l {s : Dj_site_m t} (u : Dj_val_m s) (low : u.on_d fun x => M.mem x θ) :
    M.mem u.val θ := by
  obtain_dep ⟨_,_,lev⟩ := st.level
  obtain ⟨fn,fa⟩ := (s.win.pool u.fn).mp u.member
  have vt := et _ s.low
  obtain_dep ⟨p,pt,clip⟩ := dj_clip_graph_l Z st.level st.index st.limit_l.2.1
    (ja_value_trans_l K lev θ st.index s.v vt) (sub _ fa) fn
  obtain_dep ⟨b,bt,bound⟩ := clip.bound_l Z st vt pt fn
  obtain_dep ⟨i,ie,bi⟩ := ce.2 b bt
  have both := s.win.inter_l Z low (t.at_constant_l Z u (fix i ie))
  obtain_dep ⟨l,lv,small,hit⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) both
  obtain_dep ⟨x,_,lx⟩ := u.row_l lv
  have it := ce.1.1 i ie
  exact st.ordinal.transitive i it u.val ((hit x lx).mp
    ((st.ordinal.mem it).transitive b bi x (bound _ _ lx (small _ lx))))

theoremₛ endpoint_l (inW : M.mem θ W) : Rd_entry_d θ θ t.g := by
  obtain_dep ⟨b,_,tb⟩ := t.map.inject.1.2.2 θ inW
  have le := t.map.ordinal_le_l Z (ja_value_trans_l K t.family.level) tb st.ordinal
  have back : M.MemberSubset b θ := by
    intro z zb
    obtain_dep ⟨s,f,fw,out⟩ := t.onto_l Z
      (t.iso.transitive b (t.map.inject.1.output_mem_of_pairMember tb) z zb)
    let u : Dj_val_m s := ⟨f,z,fw,out⟩
    exact t.under_l Z st et sub ce fix u (u.below_l Z tb zb)
  have eq := Z.1.eq_of_same_members b θ fun z => ⟨back z,le z⟩
  exact eq ▸ tb

include tw in
theoremₛ height_l (out : ¬ M.mem θ W) : Ra_height_d θ t.U := by
  have source := dj_ordinal_section_l k st.ordinal (ja_value_trans_l K t.family.level) tw out
  intro z
  refine ⟨fun zt => ⟨t.contains_l Z ce fix z zt,st.ordinal.mem zt⟩,?_⟩
  rintro ⟨zu,oz⟩
  obtain_dep ⟨s,f,fw,val⟩ := t.onto_l Z zu
  let u : Dj_val_m s := ⟨f,z,fw,val⟩
  have ord := u.delta₁_l Z (φ := KP.ord0_m .newest) (KP.ord0_delta_l ..) (KP.ord0_m_freeClosed _ rfl)
    (P := M.IsOrdinal) (fun _ => KP.ord0_sat_l k ..)
  exact t.under_l Z st et sub ce fix u
    (ord.mono_l fun _ hit x ix => (source x).mpr ⟨u.mem_l ix,(hit x ix).mpr oz⟩)

end Dj_collapse_m
end YesMetaZFC.SetTheory.InnerModel
