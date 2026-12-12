import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCode
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemImage

/-! # 单测度极限的传递绝对性

原商、坍塌及全部投影沿原历史上传。不良基时，旧集合中的坏子集仍是坏子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

theorem Dj_limit_raw_d.image_l {α L Q G A p H R q c C S E : M.Domain}
    (h : Dj_limit_raw_d α L Q G A p H R q c C S E) :
    Dj_limit_raw_d (e α) (e L) (e Q) (e G) (e A) (e p) (e H) (e R) (e q) (e c) (e C) (e S) (e E) := by
  obtain_dep ⟨sys, lim, classes, model, mem, ext⟩ := h
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => E), fun _ => C⟩
  have ext' := (wc_ext_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mp
    ((delta0_image_l e ei full (wc_ext_delta_l (.bound 0) (.bound 1)) ρ).mp
      ((wc_ext_sat_l k.1 ρ (.bound 0) (.bound 1)).mpr ext))
  exact ⟨sys.image_l k l e ei full, lim.image_l k l e ei full, classes.image_l k l e ei full lim,
    (smdl0_iff_l l).mpr (image_smdl_l e ei full k l ((smdl0_iff_l k).mp model)), mem.image_l k l e ei full, ext'⟩

private theorem dj_lim_rep_image_l {q F : M.Domain} {i x y : N.Domain} :
    Dj_lim_rep_d (e q) (e F) i x y ↔ ∃ a b c, Dj_lim_rep_d q F a b c ∧ e a = i ∧ e b = x ∧ e c = y := by
  have read (a b P : M.Domain) : Rd_entry_d a b P ↔ Rd_entry_d (e a) (e b) (e P) := by
    balance [image_entry_iff_l, KP.exists_pair, l.1]
  constructor
  · rintro ⟨u, B, t, uB, By⟩
    obtain_dep ⟨u₀, B₀, uB₀, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full uB
    obtain_dep ⟨a, b, tag, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full t
    obtain_dep ⟨_, c, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full By
    exact ⟨a, b, c, ⟨u₀, B₀, tag, uB₀, (read B₀ c F).mpr By⟩, rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, ⟨u, B, t, uB, By⟩, rfl, rfl, rfl⟩
    exact ⟨e u, e B, image_kpair_l e full t, (read u B q).mp uB, (read B c F).mp By⟩

theorem Dj_lim_proj_d.image_l {α q F P : M.Domain} (h : Dj_lim_proj_d α q F P) :
    Dj_lim_proj_d (e α) (e q) (e F) (e P) := by
  have read (a b g : M.Domain) : Rd_entry_d a b g ↔ Rd_entry_d (e a) (e b) (e g) := by
    balance [image_entry_iff_l, KP.exists_pair, l.1]
  have f : M.IsSetFunction (kp_pair_l k) P := ⟨h.1, h.2.1⟩
  have f' := KP.kp_function_image_l k l e ei full f
  refine ⟨f'.1, f'.2, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      obtain_dep ⟨a, ha, rfl⟩ := (full α i).mp hi
      obtain_dep ⟨g, ag⟩ := (h.2.2.1 a).mp ha
      exact ⟨e g, (read a g P).mp ag⟩
    · rintro ⟨g, ig⟩
      obtain_dep ⟨a, b, ab, rfl, _⟩ := (image_entries_l e full h.1 _ _).mp ig
      exact (image_member_l e ei full).mpr ((h.2.2.1 a).mpr ⟨b, ab⟩)
  · intro i g ig
    obtain_dep ⟨a, g₀, ag, rfl, rfl⟩ := (image_entries_l e full h.1 _ _).mp ig
    obtain_dep ⟨rel, law⟩ := h.2.2.2 a g₀ ag
    refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
    · intro u hu
      obtain_dep ⟨v, hv, rfl⟩ := (full g₀ u).mp hu
      obtain_dep ⟨x, y, t⟩ := rel v hv
      exact ⟨e x, e y, image_kpair_l e full t⟩
    · intro xy
      obtain_dep ⟨b, c, bc, rfl, rfl⟩ := (image_entries_l e full rel _ _).mp xy
      exact (dj_lim_rep_image_l k l e ei full).mpr ⟨a, b, c, (law b c).mp bc, rfl, rfl, rfl⟩
    · intro xy
      obtain_dep ⟨a', b, c, h, eq, rfl, rfl⟩ := (dj_lim_rep_image_l k l e ei full).mp xy
      exact (read b c g₀).mp ((law b c).mpr (ei eq ▸ h))

theorem Dj_limit_succ_d.image_l {α L Q G K b Y V P : M.Domain} (h : Dj_limit_succ_d α L Q G K b Y V P) :
    Dj_limit_succ_d (e α) (e L) (e Q) (e G) (e K) (e b) (e Y) (e V) (e P) := by
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, F, raw, iso, mark, proj, ne, crit⟩ := h
  let ρ : Env M 4 := ⟨fun i => [C, E, Y, F].get i, fun _ => C⟩
  have iso' : Wc_iso_d (e C) (e E) (e Y) (e F) :=
    (wc_iso_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei full (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
        ((wc_iso_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  have read {x y P : M.Domain} : Rd_entry_d x y P ↔ Rd_entry_d (e x) (e y) (e P) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y P
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  refine ⟨e A, e p, e H, e R, e q, e c, e C, e S, e E, e F, raw.image_l k l e ei full, iso', ?_,
    proj.image_l k l e ei full, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain_dep ⟨x, hx, rfl⟩ := (full V y).mp hy
      obtain_dep ⟨hY, B, Bx, hx⟩ := (mark x).mp hx
      exact ⟨mem.mpr hY, e B, read.mp Bx, read.mp hx⟩
    · rintro ⟨hy, B, By, hS⟩
      obtain_dep ⟨D, x, Dx, rfl, rfl⟩ := (image_entries_l e full (fn0_function_l k iso.function).1.1 _ _).mp By
      exact mem.mpr ((mark x).mpr ⟨mem.mp hy, D, Dx, read.mpr hS⟩)
  · obtain_dep ⟨i, hi, a, ia⟩ := ne
    exact ⟨e i, mem.mpr hi, e a, read.mp ia⟩
  · intro i a f ia if'
    obtain_dep ⟨j, a₀, ja, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full ia
    obtain_dep ⟨_, f₀, _, _, rfl⟩ := (image_entries_l e full proj.1 _ _).mp if'
    exact read.mp (crit j a₀ f₀ ja (read.mpr if'))

theorem Dj_limit_fail_d.image_l {α L Q G : M.Domain} (h : Dj_limit_fail_d α L Q G) :
    Dj_limit_fail_d (e α) (e L) (e Q) (e G) := by
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, raw, bad⟩ := h
  exact ⟨e A, e p, e H, e R, e q, e c, e C, e S, e E, raw.image_l k l e ei full,
    fun wf => bad (image_wf_reflect_l e full wf)⟩

end YesMetaZFC.SetTheory.InnerModel
