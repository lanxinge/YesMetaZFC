import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreJoin

/-! # 全体鼠模型的有界秩切片

L{鼠模型} 以每个秩段的完整鼠模型集为参数。比较并层先恢复逐个成员，
再用秩与鼠模型性的绝对性恢复整个参数。这一步也给出每个切片的选择公理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (k : M.Models KP) in
set_predicate Dj_slice_d / dj_slice_m (ω r A) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ V, v_sat_l(r,V) ∧ ∀ s, s ∈ A ↔ s ∈ V ∧ Dj_mouse_code_d(ω,s)⟫

variable (k : M.Models KP) in
set_predicate Dj_core_d / dj_core_m (ω x) in M using k :=
  ⟪∃ r A, Dj_slice_d(ω,r,A) ∧ Dj_mouse_construct_d(A,x)⟫

section
variable (Z : M.Models ZF) {ω r A B x s : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
include Z

/-- 若一个含全体序数的传递内模型含种子，就含这个种子的所有相对构造集合。 -/
theorem Dj_mouse_construct_d.enclosed_l (W : N.Models ZF) (e : N.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
    (ord : ∀ a, M.IsOrdinal a → ∃ u, e u = a) {t : N.Domain}
    (h : Dj_mouse_construct_d (e t) x) : ∃ u, e u = x := by
  let l := ZF.modelsKP W
  let K := ZF.models_kpi_l W
  obtain_dep ⟨T, tc, a, Y, ⟨oa, ly⟩, xy⟩ := h
  obtain_dep ⟨S, ts⟩ := ZF.tc_exists_l (kp_pair_l l) W t
  obtain rfl := tc_unique_l Z.1 (ts.image_l K K₀ e ei full) tc
  obtain_dep ⟨b, rfl⟩ := ord a oa
  obtain_dep ⟨X, lx⟩ := Relative.ja_value_exists_l S K b
  obtain rfl := Relative.ja_value_unique_l (e S) K₀ (Relative.ja_value_image_l e ei full lx) ly
  obtain_dep ⟨u, _, eq⟩ := (full X x).mp xy
  exact ⟨u, eq⟩

theorem Dj_mouse_construct_d.of_l_seed_l (hs : L_d s) (hx : Dj_mouse_construct_d s x) : L_d x := by
  let N := l_model_l K₀
  have full (a : N.Domain) y : M.mem y a.val ↔ ∃ b : N.Domain, N.mem b a ∧ b.val = y :=
    ⟨fun hy => ⟨⟨y, l_transitive_l K₀ a.property hy⟩, hy, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  obtain_dep ⟨u, rfl⟩ := Dj_mouse_construct_d.enclosed_l Z (l_model_zf_l Z)
    Subtype.val (fun _ _ eq => Subtype.ext eq) full (fun a ha => ⟨⟨a, l_ordinal_l K₀ ha⟩, rfl⟩)
    (t := ⟨s, hs⟩) hx
  exact u.property

theorem dj_slice_l (ω : M.Domain) (hr : M.IsOrdinal r) : ∃ A, Dj_slice_d k ω r A := by
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l I Z hr
  let η : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : UnarySchema 1 := ⟨closedₛ dj_mouse_code_m (.bound 1) .newest⟩
  have sat s : φ.denote η s ↔ Dj_mouse_code_d k ω s := readₛ dj_mouse_code_sat_l k ..
  obtain_dep ⟨A, sep⟩ := ZF.separation_exists_d Z φ η V
  exact ⟨A, V, rank, fun s => (sep s).trans (and_congr Iff.rfl (sat s))⟩

/-- 同时拥有有界秩内全部鼠模型的相对类，也拥有这一整个集合。 -/
theorem Dj_slice_d.collect_l (hw : M.IsOmega ω) (h : Dj_slice_d k ω r A)
    (all : ∀ s, M.mem s A → Dj_mouse_construct_d B s) : Dj_mouse_construct_d B A := by
  obtain_dep ⟨V, rank, read⟩ := h
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z B
  let N := Relative.la_model_l T K₀
  let W := Relative.la_model_zf_l T Z tc.1
  let l := ZF.modelsKP W
  have full := Relative.la_full_l T K₀ tc.1
  let b : N.Domain := ⟨r, Relative.la_ordinal_l T K₀ tc.1 (v_ordinal_l I rank)⟩
  have ob := (KP.kp_ord_image_l l k Subtype.val (fun _ _ eq => Subtype.ext eq) full
    (a := b)).mpr (v_ordinal_l I rank)
  obtain_dep ⟨w, wo, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l W)
  have eq := KP.kp_omega_image_eq_l l k Subtype.val (fun _ _ eq => Subtype.ext eq) full wo hw
  subst ω
  obtain_dep ⟨D, U, hu, sub⟩ := dj_slice_l W w ob
  have test (s : N.Domain) : N.mem s D ↔ M.mem s.val A :=
    (sub s).trans ((and_congr
      (rk_image_mem_l W Z Subtype.val (fun _ _ eq => Subtype.ext eq) full hu rank s)
      ((Relative.la_inner_l Z tc.1).dj_mouse_l W Z wo hw)).trans (read s.val).symm)
  have same : D.val = A := by
    apply Z.1.eq_of_same_members
    intro s
    constructor
    · intro sd
      obtain_dep ⟨u, ud, rfl⟩ := (full D s).mp sd
      exact (test u).mp ud
    · intro sa
      obtain_dep ⟨S, sc, hS⟩ := all s sa
      exact (test ⟨s, tc_unique_l Z.1 sc tc ▸ hS⟩).mpr sa
  exact ⟨T, tc, same ▸ D.property⟩

theorem Dj_slice_d.initial_l {q : M.Domain} (hw : M.IsOmega ω)
    (a : Dj_slice_d k ω r A) (b : Dj_slice_d k ω q B) (le : M.MemberSubset r q) :
    Dj_mouse_construct_d B A := by
  refine a.collect_l Z hw (fun s sa => (dj_mouse_construct_self_l Z B).transitive_l Z ?_)
  obtain_dep ⟨V, v, ha⟩ := a
  obtain_dep ⟨U, u, hb⟩ := b
  exact (hb s).mpr ((ha s).mp sa |>.imp (fun h => ZF.v_mono_l I Z v u le s h) id)

end
end YesMetaZFC.SetTheory.InnerModel
