import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComplete
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.MeasurableClass

/-! # 在 J[F] 中认出可测基数

只要测度在所有含它和 κ 的层上正规，就能在并类中取得极大性与短交封闭。
κ 在背景中不必是基数，测度也不必对背景的全部序列完备。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {ω κ F U : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "N" => ja_model_l Z F

def Dj_total_d (κ F U : M.Domain) : Prop :=
  Ja_member_d F κ ∧ Ja_member_d F U ∧
    ∀ a Y, M.IsOrdinal a → Ja_value_d F a Y → M.mem κ Y → M.mem U Y → Dj_stage_d κ Y U

private theorem Dj_total_d.ultra_l (h : Dj_total_d κ F U) :
    Maximal_d (ℳ := N) ⟨κ, h.1⟩ ⟨U, h.2.1⟩ := by
  let d : N.Domain := ⟨κ, h.1⟩
  let u : N.Domain := ⟨U, h.2.1⟩
  have base := ja_model_zf_l Z F
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet base d
  obtain_dep ⟨a, Y, oa, lev, inside⟩ := ja_member_finite_l Z (F := F) (n := 3)
    (Fin.cases κ (Fin.cases U (fun _ => P.val))) (Fin.cases h.1 (Fin.cases h.2.1 (fun _ => P.property)))
  have st := h.2.2 a Y oa lev (inside 0) (inside 1)
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have sy {A : N.Domain} (ad : N.MemberSubset A d) : M.mem A.val Y :=
    tr P.val (inside 2) A.val ((power A).mpr ad)
  have sub {A B : N.Domain} (ab : N.MemberSubset A B) : M.MemberSubset A.val B.val :=
    fun x hx => ab ⟨x, A.property.transitive_l Z hx⟩ hx
  apply maximal_of_decides_d (ZF.modelsKP base)
  · refine ⟨fun A au x xa => st.ultra.base.bounds A.val au x.val xa, st.ultra.base.top,
      fun A B au ab bd => st.ultra.upward A.val B.val au (sy bd) (sub bd) (sub ab), ?_⟩
    intro A B au bu
    obtain_dep ⟨C, cu, ca, cb⟩ := st.ultra.base.meet A.val B.val au bu
    exact ⟨⟨C, u.property.transitive_l Z cu⟩, cu, fun x hx => ca x.val hx, fun x hx => cb x.val hx⟩
  · intro A au
    obtain_dep ⟨x, xa⟩ := st.ultra.proper A.val au
    exact ⟨⟨x, A.property.transitive_l Z xa⟩, xa⟩
  · intro A B ad diff
    have bd : N.MemberSubset B d := fun x hx => ((diff x).mp hx).1
    refine st.ultra.decides A.val B.val (sy ad) (sub ad) (sy bd) (fun x => ⟨?_, ?_⟩)
    · exact fun xb => (diff ⟨x, B.property.transitive_l Z xb⟩).mp xb
    · exact fun hx => (diff ⟨x, d.property.transitive_l Z hx.1⟩).mpr hx

private theorem Dj_total_d.complete_l (h : Dj_total_d κ F U) :
    Ed_complete_d (M := N) ⟨κ, h.1⟩ ⟨κ, h.1⟩ ⟨U, h.2.1⟩ := by
  let u : N.Domain := ⟨U, h.2.1⟩
  have l := ZF.modelsKP (ja_model_zf_l Z F)
  have ei : Function.Injective (fun a : N.Domain => a.val) := fun _ _ eq => Subtype.ext eq
  intro μ mk f fn
  have ff : Fn0_d μ.val U f.val := fn0_of_function_l k
    (KP.kp_function_from_to_image_l l k Subtype.val ei (ja_full_l Z F) (fn0_function_l l fn))
  obtain_dep ⟨a, X, oa, lx, hit⟩ := ja_member_finite_l Z (F := F) (n := 3)
    (Fin.cases κ (Fin.cases U (fun _ => f.val))) (Fin.cases h.1 (Fin.cases h.2.1 (fun _ => f.property)))
  have st := h.2.2 a X oa lx (hit 0) (hit 1)
  obtain_dep ⟨B, bx, bu, read⟩ := st.complete_l Z (hit 1) mk (hit 2) ff
  refine ⟨⟨B, a, X, oa, lx, bx⟩, bu, fun x => (read x.val).trans (and_congr_right fun _ => ?_)⟩
  let η : Env N 4 := ⟨fun i => [μ,u,f,x].get i, fun _ => x⟩
  let ψ := ed_all_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have abs := delta0_image_l (M := N) (N := M) Subtype.val ei (ja_full_l Z F) (φ := ψ) (ed_all_delta_l ..) η
  exact (ed_all_sat_l Z.1 (image_env_l (N := M) Subtype.val η) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    (abs.symm.trans (ed_all_sat_l l.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3)))

theorem Dj_total_d.measurable_l (hw : M.IsOmega ω) (wk : M.mem ω κ) (h : Dj_total_d κ F U) :
    Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z F))) ⟨κ, h.1⟩ := by
  let d : N.Domain := ⟨κ, h.1⟩
  let u : N.Domain := ⟨U, h.2.1⟩
  let base := ja_model_zf_l Z F
  let l := ZF.modelsKP base
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  obtain_dep ⟨w, wh⟩ := ZF.exists_omega base
  have eq := KP.kp_omega_image_eq_l l k e ei (ja_full_l Z F) wh hw
  obtain_dep ⟨a, X, oa, lx, hit⟩ := ja_member_finite_l Z (F := F) (n := 2)
    (Fin.cases κ (fun _ => U)) (Fin.cases h.1 (fun _ => h.2.1))
  have st := h.2.2 a X oa lx (hit 0) (hit 1)
  have non : Ed_nonprincipal_d u := by
    intro x s sing su
    have xk := st.ultra.base.bounds s.val su x.val ((sing x).mpr rfl)
    obtain_dep ⟨T, tu, tail⟩ := st.tails x.val xk
    obtain_dep ⟨D, du, ds, dt⟩ := st.ultra.base.meet s.val T su tu
    obtain_dep ⟨y, yd⟩ := st.ultra.proper D du
    let b : N.Domain := ⟨y, s.property.transitive_l Z (ds y yd)⟩
    have yx : y = x.val := congrArg e ((sing b).mp (ds y yd))
    exact KP.mem_irrefl_d k x.val (yx ▸ tail y (dt y yd))
  have od := (KP.kp_ord_image_l l k e ei (ja_full_l Z F) (a := d)).mpr st.ordinal
  have max := h.ultra_l Z
  have cc := h.complete_l Z
  exact ⟨ed_cardinal_l (kp_pair_l l) base od max non cc, w, u, wh,
    show M.mem (e w) κ from eq.symm ▸ wk, max, non, cc⟩

theorem Dj_total_d.inner_l (hw : M.IsOmega ω) (wk : M.mem ω κ) (h : Dj_total_d κ F U) :
    Im_measurable_d Z :=
  ⟨N, Subtype.val, ja_model_zfc_l Z F, ja_class_l Z F, ⟨κ, h.1⟩, h.measurable_l Z hw wk⟩

end YesMetaZFC.SetTheory.InnerModel
