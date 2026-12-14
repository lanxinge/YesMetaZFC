import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOD

/-! # Dodd–Jensen 核心模型的序数可定义性

先在背景中用鼠模型良序逐项定义秩切片，再利用 HOD 对带种子的相对构造封闭。
最后在 K 内应用同一论证，取得 K 自己计算的单序数定义码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω r A x : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

variable (p : M.Models KP) in
private set_predicate Dj_od_rel_d / dj_od_rel_m (ω q R) in M using (kp_pair_l p), p, p.1 :=
  ⟪∃ X, Od_eval_d(q,X) ∧ (∀ a ∈ R, ∃ s t, kpair0_sat_l(a,s,t)) ∧
    ∀ s t, rd_entry0_sat_l(s,t,R) ↔ s ∈ X ∧ t ∈ X ∧ Dj_mouse_lt_d(ω,s,t)⟫

theoremₛ Dj_slice_d.hod_l (h : Dj_slice_d k ω r A) : Hod_d A := by
  obtain_dep ⟨V,rank,read⟩ := h
  have ow := hw.isOrdinal k
  have oa : Od_d A := by
    let φ : UnarySchema 2 := ⟨closedₛ dj_slice_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => r),fun _ => ω⟩
    have sat B : φ.denote ρ B ↔ Dj_slice_d k ω r B := readₛ dj_slice_sat_l k ..
    refine od_of_unique_l Z φ ρ (Fin.cases ow (fun _ => v_ordinal_l I rank))
      (fun B => (sat B).trans ⟨?_,fun eq => eq.symm ▸ ⟨V,rank,read⟩⟩)
    rintro ⟨W,vw,cut⟩
    obtain rfl := ZF.v_unique_l I Z rank vw
    exact Z.1.eq_of_same_members B A (fun s => (cut s).trans (read s).symm)
  have mice s (sa : M.mem s A) := ((read s).mp sa).2
  obtain_dep ⟨R,wo,rel⟩ := dj_mouse_wellorder_l C hw mice
  obtain_dep ⟨q,hq⟩ := (od_code_range_l I Z).mp oa
  have or : Od_d R := by
    let φ : UnarySchema 2 := ⟨closedₛ dj_od_rel_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => q),fun _ => ω⟩
    have sat T : φ.denote ρ T ↔ Dj_od_rel_d k ω q T := readₛ dj_od_rel_sat_l k ..
    refine od_of_unique_l Z φ ρ (Fin.cases ow (fun _ => od_eval_ordinal_l I Z hq))
      (fun T => (sat T).trans ⟨?_,fun eq => eq.symm ▸ ⟨A,hq,wo.linear.1,rel⟩⟩)
    rintro ⟨B,hb,tr,edges⟩
    obtain rfl := od_eval_unique_l I Z hb hq
    exact Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (𝕀 := I) tr wo.linear.1
      (fun s t => (edges s t).trans (rel s t).symm)
  apply (hb_ordinal_parameter_l Z ow).mp
  apply ha_of_members_l Z (oa_bracket_l.mpr (ob_of_od_l Z ω oa))
  intro s sa
  obtain_dep ⟨κ,X,U,code,m⟩ := mice s sa
  exact hb_of_hod_l Z ω ((m.2.1.stage_l Z).hod_l Z m.2.2.1 code (od_order_element_l Z oa or wo sa))

theoremₛ Dj_core_d.hod_l (cx : Dj_core_d k ω x) : Hod_d x := by
  obtain_dep ⟨r,A,h,build⟩ := cx
  let N := hb_model_l Z ω
  have full (a : N.Domain) y : M.mem y a.val ↔ ∃ b : N.Domain, N.mem b a ∧ b.val = y :=
    ⟨fun hy => ⟨⟨y,ha_trans_l a.property hy⟩,hy,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩
  let seed : N.Domain := ⟨A,hb_of_hod_l Z ω (h.hod_l C hw)⟩
  obtain_dep ⟨y,rfl⟩ := Dj_mouse_construct_d.enclosed_l Z (hb_model_zf_l Z ω) Subtype.val
    (fun _ _ eq => Subtype.ext eq) full (fun a ha => ⟨⟨a,ha_ordinal_l Z false ω ha⟩,rfl⟩)
    (t := seed) build
  exact (hb_ordinal_parameter_l Z (hw.isOrdinal k)).mp y.property

theoremₛ dj_core_hod_l (a : D.Domain) : Hod_d a := by
  obtainₛ o,ho := ⟪ωₛ[D]⟫ via W
  exact (dj_core_internal_l Z hw ho a).hod_l (dj_core_zfc_l C hw) ho

theoremₛ dj_core_code_l (a : D.Domain) : ∃ q, Od_eval_d J q a :=
  (od_code_range_l J W).mp (hod_od_l (dj_core_hod_l C hw a))

end YesMetaZFC.SetTheory.InnerModel
