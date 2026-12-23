import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveDecision

/-! # 商谓词正好是背景 club 滤子的迹

若临界点只是层高，任何含 club 的子集都会在取并后产生端点，
故两端谓词都空。含端点时用一张公共 club 同时判定所有代表值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ F T V R η L a W N j Ξ A E x : M.Domain}

/-- 包含 club 的 θ 子集的并等于 θ。 -/
theoremₛ dj_club_endpoint_l (ot : M.IsOrdinal θ) (club : Oc_club_filter_d θ F)
    (cl : Rd_closed_d W) (xw : M.mem x W) (xf : M.mem x F) : M.mem θ W := by
  haveₛ⟨sub,D,cd,dx⟩ := (club x).mp xf
  apply cl .union x x x xw xw xw θ
  intro i
  constructor
  · intro it
    haveₛ⟨y,yd,iy⟩ := cd.2 i it
    exact ⟨y,dx y yd,iy⟩
  · rintro ⟨y,yx,iy⟩
    balance [ot.transitive, sub]

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
  (club : Oc_club_filter_d θ F) (st : Dj_stage_d θ T V) (cut : Ra_cut_d F T V)
  {t : Dj_collapse_m k R η L a W N j Ξ} (lift : Dj_layer_lift_d t A)
  (old : Ra_cut_d V W R) (inc : M.MemberSubset W T) (et : M.MemberSubset η θ)
  (ce : Oc_club_d θ E) (fix : ∀ z, M.mem z E → Rd_entry_d z z t.g)
include hw wt reg club st cut lift old inc et ce fix

private theoremₛ Dj_layer_lift_d.contains_club_l (tt : Rd_entry_d θ θ t.g) :
    Ra_cut_d F t.U A := by
  apply ra_cut_iff_l.mpr
  intro z
  refine ⟨fun za => ⟨lift.sub z za,?_⟩,?_⟩
  · haveₛ⟨s,f,fw,out⟩ := t.onto_l Z (lift.sub z za)
    let u : Dj_val_m s := ⟨f,z,fw,out⟩
    have low : M.MemberSubset z θ := by
      have both := s.win.inter_l Z (lift.mark s u) (u.subset_l Z tt)
      haveₛ⟨i,iv,mark,sub⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) both
      haveₛ⟨x,_,ix⟩ := u.row_l iv
      have xv := (old.1 x ((mark x ix).mpr za)).2
      exact (sub x ix).mp (st.ultra.base.bounds x xv)
    haveₛ⟨H,ch,read⟩ := lift.decision_l C hw wt reg club st cut old inc et ce fix tt u low
    exact (club z).mpr ⟨low,H,ch,fun i ih => (read i ih).mpr za⟩
  · rintro ⟨zu,zf⟩
    haveₛ⟨s,f,fw,out⟩ := t.onto_l Z zu
    haveₛ⟨low,D,cd,dz⟩ := (club z).mp zf
    let u : Dj_val_m s := ⟨f,z,fw,out⟩
    haveₛ⟨H,ch,read⟩ := lift.decision_l C hw wt reg club st cut old inc et ce fix tt u low
    haveₛ⟨P,cp,both⟩ := oc_inter_club_l I Z hw wt reg cd ch
    haveₛ⟨i,ip,_⟩ := cp.2 ω wt
    obtain ⟨id',ih⟩ := (both i).mp ip
    exact (read i ih).mp (dz i id')

theoremₛ Dj_layer_lift_d.club_l (tw : M.MemberSubset θ W) (sub : M.MemberSubset Ξ T) :
    Ra_cut_d F t.U A ∧ (Rd_entry_d θ θ t.g ∨ (Ra_height_d θ W ∧ Ra_height_d θ t.U)) := by
  by_cases endpoint : M.mem θ W
  · have tt := t.endpoint_l Z st et sub ce fix endpoint
    exact ⟨(fillₛ lift.contains_club_l via []),.inl tt⟩
  haveₛ first := dj_ordinal_section_l via [k, st.ordinal, ja_value_trans_l K t.family.level]
  have last := t.height_l Z tw st et sub ce fix endpoint
  refine ⟨ra_cut_iff_l.mpr fun z => iff_of_false ?_ ?_,.inr ⟨first,last⟩⟩
  · intro za
    haveₛ⟨s,f,fw,out⟩ := t.onto_l Z (lift.sub z za)
    let u : Dj_val_m s := ⟨f,z,fw,out⟩
    haveₛ⟨i,iv,hit⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) (lift.mark s u)
    haveₛ⟨x,xw,ix⟩ := u.row_l iv
    have xf := (cut.1 x (old.1 x ((hit x ix).mpr za)).2).2
    exact endpoint (dj_club_endpoint_l st.ordinal club (ja_value_closed_l K t.family.ordinal t.family.level).1 xw xf)
  · rintro ⟨zu,zf⟩
    haveₛ⟨_,ob,ly⟩ := lift.level
    haveₛ tu := dj_club_endpoint_l via [st.ordinal, (ja_value_closed_l K ob ly).1]
    exact KP.mem_irrefl_d k θ ((last θ).mpr ⟨tu,st.ordinal⟩)

end YesMetaZFC.SetTheory.InnerModel
