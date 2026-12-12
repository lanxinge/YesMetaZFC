import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 单测度后继证书的传递绝对性

超幂只使用源层中已有的函数。沿传递成员嵌入保留这个函数族、规范关系商、
坍塌、测度迹和常值图，也保留原关系商的不良基见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

theorem Dj_raw_d.image_l {D X U R c G p C T : M.Domain} (h : Dj_raw_d D X U R c G p C T) :
    Dj_raw_d (e D) (e X) (e U) (e R) (e c) (e G) (e p) (e C) (e T) := by
  obtain_dep ⟨⟨r, model⟩, rel, pool, raw⟩ := h
  let ρ : Env M 9 := ⟨fun i => [D, X, U, R, c, G, p, C, T].get i, fun _ => X⟩
  let ts : Fin 9 → Term 9 := .bound
  have readSrc (r X R : M.Domain) (h : Smdl0_d r X R) : Smdl0_d (e r) (e X) (e R) := by
    let σ : Env M 3 := ⟨fun i => [r, X, R].get i, fun _ => X⟩
    exact (smdl0_sat_l l.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei full (smdl0_delta_l (.bound 0) (.bound 1) (.bound 2)) σ).mp
        ((smdl0_sat_l k.1 σ (.bound 0) (.bound 1) (.bound 2)).mpr h))
  have fn f : Fn0_d D X f ↔ Fn0_d (e D) (e X) (e f) := by
    let σ : Env M 3 := ⟨fun i => [D, X, f].get i, fun _ => X⟩
    exact (fn0_sat_l k.1 σ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) σ).trans
        (fn0_sat_l l.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)))
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  refine ⟨⟨e r, readSrc r X R model⟩, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full ((smdl0_iff_l k).mp model).2.2.1 x y).mp h
      obtain_dep ⟨ha, hb, h⟩ := (rel a b).mp ab
      exact ⟨mem.mpr ha, mem.mpr hb, mem.mpr h⟩
    · rintro ⟨hx, hy, xy⟩
      obtain_dep ⟨a, ha, rfl⟩ := (full X x).mp hx
      obtain_dep ⟨b, hb, rfl⟩ := (full X y).mp hy
      exact KP.kp_edge_image_l k l e ei full ((rel a b).mpr ⟨ha, hb, mem.mp xy⟩)
  · intro f
    constructor
    · intro hf
      obtain_dep ⟨g, hg, rfl⟩ := (full G f).mp hf
      exact ⟨mem.mpr ((pool g).mp hg).1, (fn g).mp ((pool g).mp hg).2⟩
    · rintro ⟨hf, ff⟩
      obtain_dep ⟨g, hg, rfl⟩ := (full X f).mp hf
      exact mem.mpr ((pool g).mpr ⟨hg, (fn g).mpr ff⟩)
  · exact (rp_model0_sat_l l.1 (image_env_l e ρ) (ts 0) (ts 1) (ts 2) (ts 3) (ts 4) (ts 5) (ts 6) (ts 7) (ts 8)).mp
      ((delta0_image_l e ei full (rp_model0_delta_l (ts 0) (ts 1) (ts 2) (ts 3) (ts 4) (ts 5) (ts 6) (ts 7) (ts 8)) ρ).mp
        ((rp_model0_sat_l k.1 ρ (ts 0) (ts 1) (ts 2) (ts 3) (ts 4) (ts 5) (ts 6) (ts 7) (ts 8)).mpr raw))

theorem Dj_succ_fail_d.image_l {D X U : M.Domain} (h : Dj_succ_fail_d D X U) :
    Dj_succ_fail_d (e D) (e X) (e U) := by
  obtain_dep ⟨R, G, c, p, C, T, raw, bad⟩ := h
  exact ⟨e R, e G, e c, e p, e C, e T, raw.image_l k l e ei full,
    fun wf => bad (image_wf_reflect_l e full wf)⟩

theorem Dj_succ_d.image_l {D X U b Y V j : M.Domain} (h : Dj_succ_d D X U b Y V j) :
    Dj_succ_d (e D) (e X) (e U) (e b) (e Y) (e V) (e j) := by
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, pred, fn, db, arrow⟩ := h
  let ρ : Env M 4 := ⟨fun i => [C, T, Y, F].get i, fun _ => X⟩
  have iso' : Wc_iso_d (e C) (e T) (e Y) (e F) :=
    (wc_iso_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei full (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
        ((wc_iso_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  have entry (a b g : M.Domain) : Rd_entry_d a b g ↔ Rd_entry_d (e a) (e b) (e g) := by
    balance [image_entry_iff_l, KP.exists_pair, l.1]
  have pp := ((rp_model0_iff_l k).mp raw.2.2.2).map.projection.1.1
  have ff := (fn0_function_l k iso.function).1.1
  have jj := fn0_function_l k fn
  have mark f : Dj_mark_rep_d U f ↔ Dj_mark_rep_d (e U) (e f) := by
    constructor
    · rintro ⟨B, hB, mark⟩
      refine ⟨e B, mem.mpr hB, fun x hx => ?_⟩
      obtain_dep ⟨i, hi, rfl⟩ := (full B x).mp hx
      obtain_dep ⟨a, ha, ia⟩ := mark i hi
      exact ⟨e a, mem.mpr ha, (entry i a f).mp ia⟩
    · rintro ⟨B, hB, mark⟩
      obtain_dep ⟨A, hA, rfl⟩ := (full U B).mp hB
      refine ⟨A, hA, fun i hi => ?_⟩
      obtain_dep ⟨y, hy, iy⟩ := mark (e i) (mem.mpr hi)
      obtain_dep ⟨a, ha, rfl⟩ := (full U y).mp hy
      exact ⟨a, ha, (entry i a f).mpr iy⟩
  have mark_class B : Dj_mark_class_d U p B ↔ Dj_mark_class_d (e U) (e p) (e B) := by
    refine ⟨fun ⟨f, fp, h⟩ => ⟨e f, (entry f B p).mp fp, (mark f).mp h⟩, ?_⟩
    rintro ⟨g, gp, h⟩
    obtain_dep ⟨f, B₀, fp, rfl, eq⟩ := (image_entries_l e full pp _ _).mp gp
    exact ⟨f, ei eq ▸ fp, (mark f).mpr h⟩
  have const x B : Dj_const_class_d D p x B ↔ Dj_const_class_d (e D) (e p) (e x) (e B) := by
    constructor
    · rintro ⟨f, fp, constant⟩
      refine ⟨e f, (entry f B p).mp fp, fun i hi => ?_⟩
      obtain_dep ⟨j, hj, rfl⟩ := (full D i).mp hi
      exact (entry j x f).mp (constant j hj)
    · rintro ⟨g, gp, constant⟩
      obtain_dep ⟨f, B₀, fp, rfl, eq⟩ := (image_entries_l e full pp _ _).mp gp
      exact ⟨f, ei eq ▸ fp, fun i hi => (entry i x f).mpr (constant (e i) (mem.mpr hi))⟩
  refine ⟨e R, e G, e c, e p, e C, e T, e F, raw.image_l k l e ei full, iso', ?_,
    fn0_of_function_l l (KP.kp_function_from_to_image_l k l e ei full jj), (entry D b j).mp db, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain_dep ⟨x, hx, rfl⟩ := (full V y).mp hy
      obtain_dep ⟨xY, B, bx, hB⟩ := (pred x).mp hx
      exact ⟨mem.mpr xY, e B, (entry B x F).mp bx, (mark_class B).mp hB⟩
    · rintro ⟨yY, B, by', hb⟩
      obtain_dep ⟨A, x, ax, rfl, rfl⟩ := (image_entries_l e full ff _ _).mp by'
      exact mem.mpr ((pred x).mpr ⟨mem.mp yY, A, ax, (mark_class A).mpr hb⟩)
  · intro x y
    constructor
    · intro xy
      obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full jj.1.1 _ _).mp xy
      obtain_dep ⟨ha, B, hB, Bb⟩ := (arrow a b).mp ab
      exact ⟨mem.mpr ha, e B, (const a B).mp hB, (entry B b F).mp Bb⟩
    · rintro ⟨hx, B, hB, by'⟩
      obtain_dep ⟨a, ha, rfl⟩ := (full X x).mp hx
      obtain_dep ⟨A, b, ab, rfl, rfl⟩ := (image_entries_l e full ff _ _).mp by'
      exact (entry a b j).mp ((arrow a b).mpr ⟨ha, A, (const a A).mpr hB, ab⟩)

end YesMetaZFC.SetTheory.InnerModel
