import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageTop
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRepeat

/-! # K 内取得的 club 迹与背景 club 滤子的比较

一般而言，背景中的 club 不在 K 中。在同一个可迭代层上，K 中的迹已
决定载体中的每个子集；由背景中两个 club 相交可得反向包含。
只在载体上改变谓词，层号和真实可迭代层均不变。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U Y V R : M.Domain} {Φ : List Lr_formula}

set_predicate Dj_club_positive_d / dj_club_positive_m (κ U) in M :=
  ⟪∀ A ∈ U, ∃ D, Oc_club_d(κ,D) ∧ D ⊆ A⟫

private theoremₛ dj_club_image_l {N : Structure.{u}} (e : N.Domain → M.Domain)
    (inj : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
    {t F v y : N.Domain} (club : Oc_club_filter_d t F) (cut : Ra_cut_d F y v) :
    Dj_club_positive_d (e t) (e v) := by
  intro a av
  obtain_dep ⟨x,xv,rfl⟩ := (full v a).mp av
  obtain_dep ⟨_,H,hc,hx⟩ := (club x).mp (cut.1 x xv).2
  refine ⟨e H,?_,fun z zh => ?_⟩
  · let ρ : Env N 2 := ⟨Fin.cases t (fun _ => H),fun _ => t⟩
    exact (oc_club_sat_l (image_env_l e ρ) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e inj full (oc_club_delta_l (.bound 0 : Term 2) (.bound 1)) ρ).mp
        ((oc_club_sat_l ρ (.bound 0) (.bound 1)).mpr hc))
  · obtain_dep ⟨p,ph,rfl⟩ := (full H z).mp zh
    exact (image_member_l e inj full).mpr (hx p ph)


section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_club_positive_d.cut_l
    (wt : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (ext : Oc_club_filter_d δ R) (st : Dj_stage_d δ Y V)
    (sub : M.MemberSubset V Y) (pos : Dj_club_positive_d δ V) :
    Ra_cut_d R Y V := by
  refine ⟨fun a av => ⟨sub a av,(ext a).mpr ⟨st.ultra.1.1 a av,pos a av⟩⟩,?_⟩
  intro a ay ar
  obtain_dep ⟨at',H,hc,ha⟩ := (ext a).mp ar
  obtain_dep ⟨i,oi,lev⟩ := st.level
  obtain_dep ⟨d,dy,diff⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) oi lev).1.exists_l
    k .diff st.index ay st.index
  rcases st.ultra.decides a d ay at' dy diff with av | dv
  · exact av
  obtain_dep ⟨L,lc,ld⟩ := pos d dv
  obtain_dep ⟨P,pc,both⟩ := oc_inter_club_l I Z hw wt reg hc lc
  obtain_dep ⟨q,qp,_⟩ := pc.2 ω wt
  exact (((diff q).mp (ld q ((both q).mp qp).2)).2 (ha q ((both q).mp qp).1)).elim

theoremₛ dj_core_club_l {t F b y v : D.Domain}
    (wt : M.mem ω t.val) (reg : M.IsRegularCardinal I t.val)
    (club : Oc_club_filter_d t F) (top : Dj_club_top_d l t F b y v)
    (ext : Oc_club_filter_d t.val R) :
    M.IsOrdinal b.val ∧ Ja_value_d R b.val y.val ∧ Ra_cut_d R y.val v.val ∧
    Dj_iterable_d k t.val y.val v.val ∧ Dj_cc_d ω t.val v.val ∧
    Dj_club_positive_d t.val v.val := by
  have im := dj_core_inner_l Z ω
  have it : Dj_iterable_d k t.val y.val v.val := (dj_core_iterable_iff_l Z hw (d := t) (x := y) (u := v)).mp top.2.2.2.1
  have st := it.stage_l Z
  have ob : M.IsOrdinal b.val := (KP.kp_ord_image_l l k e im.inj im.full (a := b)).mp top.1
  have cut : Ra_cut_d F.val y.val v.val := Ra_cut_d.image_l (M := D) (N := M) e im.inj im.full (U := F) (X := y) (A := v) top.2.2.1
  have pos : Dj_club_positive_d t.val v.val := dj_club_image_l (M := M) (N := D) e im.inj im.full (t := t) (F := F) (v := v) (y := y) club top.2.2.1
  have ambient : Ra_cut_d R y.val v.val := Dj_club_positive_d.cut_l C hw wt reg ext st (fun a av => (cut.1 a av).1) pos
  refine ⟨ob,?_,ambient,it,dj_club_cc_l C hw wt reg ext ambient,pos⟩
  exact ja_value_congr_l (ZF.models_kpi_l Z) ob (Ja_value_d.image_l (M := D) (N := M) e im.inj im.full (A := F) (a := b) (Y := y) top.2.1) fun a ay =>
    ⟨fun h => (ambient.1 a (cut.2 a ay h)).2, fun h => (cut.1 a (ambient.2 a ay h)).2⟩

end

end YesMetaZFC.SetTheory.InnerModel
