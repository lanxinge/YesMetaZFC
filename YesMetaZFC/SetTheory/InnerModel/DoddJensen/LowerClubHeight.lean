import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubSlice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion

/-! # 固定临界点的 club 层高二分

层号有界时取所有可迭代层的并，得到最大层。无界时先收集 club 滤子在
整个相对构造类上的迹。这个集合本身出现在某一层，之后的层使用同一测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_club_top_d / dj_club_top_m (κ F b B W) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(b) ∧ Ja_value_d(F,b,B) ∧ Ra_cut_d(F,B,W) ∧ Dj_iterable_d(κ,B,W) ∧
    ∀ a, Dj_club_wit_d(κ,F,κ,a) → a ⊆ b⟫

variable (k : M.Models KP) in
set_predicate Dj_club_class_d / dj_club_class_m (κ F U) in M using k, k.1 :=
  ⟪Ja_member_d(F,κ) ∧ Ja_member_d(F,U) ∧ (∀ x, x ∈ U ↔ x ∈ F ∧ Ja_member_d(F,x)) ∧
    ∀ a Y, KP.ord0_sat_l(a) → (Ja_value_d(F,a,Y) ↔ Ja_value_d(U,a,Y)) ∧
      (Ja_value_d(F,a,Y) → κ ∈ Y → U ∈ Y → Dj_iterable_d(κ,Y,U))⟫

theorem dj_club_height_l (Z : M.Models ZFC) {ω κ F D X U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    (∃ b B W, Dj_club_top_d k κ F b B W) ∨ ∃ W, Dj_club_class_d k κ F W := by
  classical
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let K := ZF.models_kpi_l z
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l (kp_pair_l k) z reg.isCardinal
  obtain_dep ⟨a₀, X₀, U₀, oa₀, lev₀, cut₀, it₀, _⟩ := dj_lower_h_stage_l Z hw wk reg club hh it
  have first : Dj_club_wit_d k κ F κ a₀ := ⟨oa₀, X₀, U₀, it₀, cut₀, lev₀, (it₀.stage_l z).index⟩
  by_cases bound : ∃ δ, ∀ a, Dj_club_wit_d k κ F κ a → M.mem a δ
  · left
    obtain_dep ⟨δ, all⟩ := bound
    let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => F), fun _ => F⟩
    let φ : UnarySchema 2 := ⟨closedₛ dj_club_wit_m (.bound 1) (.bound 2) (.bound 1) .newest⟩
    obtain_dep ⟨J, sep⟩ := ZF.separation_exists_d z φ ρ δ
    have row a : M.mem a J ↔ Dj_club_wit_d k κ F κ a := by
      have sat : φ.denote ρ a ↔ Dj_club_wit_d k κ F κ a := readₛ dj_club_wit_sat_l k ..
      exact (sep a).trans ⟨fun h => sat.mp h.2, fun h => ⟨all a h, sat.mpr h⟩⟩
    obtain_dep ⟨b, un⟩ := KP.exists_union k J
    have ob := Structure.IsOrdinal.of_union k un (fun a ha => ((row a).mp ha).1)
    obtain_dep ⟨B, lev⟩ := ja_value_exists_l K F b
    obtain_dep ⟨W, cut, st, _⟩ := dj_stage_sup_l z (D := κ) ⟨a₀, (row a₀).mpr first⟩ un lev (by
      intro a ha
      obtain_dep ⟨oa, Y, V, iy, cy, ly, _⟩ := (row a).mp ha
      exact ⟨oa, Y, V, ly, cy, iy⟩)
    exact ⟨b, B, W, ob, lev, cut, dj_club_iterable_l Z hw wk reg club cut st,
      fun a ha i hi => (un i).mpr ⟨a, (row a).mpr ha, hi⟩⟩
  · right
    obtain_dep ⟨W, wf, read, same⟩ := ja_union_trace_l z F
    refine ⟨W, ⟨a₀, X₀, oa₀, lev₀, (it₀.stage_l z).index⟩, wf, read, fun a Y oa => ⟨same a Y oa, ?_⟩⟩
    intro lev ky wy
    have cut : Ra_cut_d F Y W := ⟨fun x xw =>
      ⟨ja_value_trans_l K lev W wy x xw, ((read x).mp xw).1⟩,
      fun x xy xf => (read x).mpr ⟨xf, a, Y, oa, lev, xy⟩⟩
    obtain_dep ⟨b, wit, ab⟩ : ∃ b, Dj_club_wit_d k κ F κ b ∧ M.mem a b := by
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨s, succ⟩ := KP.exists_successor k a
      apply bound
      refine ⟨s, fun b hb => (succ b).mpr ?_⟩
      rcases KP.ordinal_trichotomy_l k hb.1 oa with rfl | ba | ab
      · exact .inr (fun _ => Iff.rfl)
      · exact .inl ba
      · exact (no ⟨b, hb, ab⟩).elim
    obtain_dep ⟨ob, B, V, ib, cb, lb, _⟩ := wit
    exact ib.initial_l z (dj_initial_of_cut_l z oa ob (ob.transitive a ab) lev lb cut cb) ky

/-- 每个可迭代的同谓词层都是最大层的初段。 -/
theorem Dj_club_top_d.initial_l (Z : M.Models ZF) {κ F b B W a A U : M.Domain}
    (top : Dj_club_top_d (ZF.modelsKP Z) κ F b B W) (oa : M.IsOrdinal a)
    (lev : Ja_value_d F a A) (cut : Ra_cut_d F A U) (it : Dj_iterable_d (ZF.modelsKP Z) κ A U) :
    Dj_initial_d A U B W := by
  obtain_dep ⟨ob, lb, cb, _, all⟩ := top
  exact dj_initial_of_cut_l Z oa ob (all a ⟨oa, A, U, it, cut, lev, (it.stage_l Z).index⟩) lev lb cut cb

theorem Dj_club_top_d.unique_l (Z : M.Models ZF) {κ F b B W a A U : M.Domain}
    (p : Dj_club_top_d (ZF.modelsKP Z) κ F b B W) (q : Dj_club_top_d (ZF.modelsKP Z) κ F a A U) :
    b = a ∧ B = A ∧ W = U := by
  obtain_dep ⟨ob, lb, cb, ib, top⟩ := p
  obtain_dep ⟨oa, la, ca, ia, top'⟩ := q
  have ab := top a ⟨oa, A, U, ia, ca, la, (ia.stage_l Z).index⟩
  have ba := top' b ⟨ob, B, W, ib, cb, lb, (ib.stage_l Z).index⟩
  have eq := Z.1.eq_of_same_members b a fun x => ⟨ba x, ab x⟩
  subst a
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z) lb la
  exact ⟨rfl, rfl, ra_cut_unique_l Z.1 cb ca⟩

/-- 最大层自动包含 κ 以下全部遗传小的低部对象。 -/
theorem Dj_club_top_d.hereditary_l (Z : M.Models ZFC) {ω κ F b B W x : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) (top : Dj_club_top_d (ZF.modelsKP (ZFC.models_zf_l Z)) κ F b B W)
    (hx : Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ x) :
    M.mem x B ↔ Dj_lower_d (ZF.modelsKP (ZFC.models_zf_l Z)) x := by
  let z := ZFC.models_zf_l Z
  obtain_dep ⟨ob, lb, cb, ib, all⟩ := top
  refine Iff.trans ?_ (dj_lower_club_l Z hw wk reg club ib hx).symm
  refine ⟨fun xb => ⟨b, ob, B, W, ib, cb, lb, xb⟩, ?_⟩
  rintro ⟨a, oa, A, U, ia, ca, la, xa⟩
  have ab := all a ⟨oa, A, U, ia, ca, la, (ia.stage_l z).index⟩
  exact ja_value_mono_l (ZF.models_kpi_l z) ab la lb x xa

end YesMetaZFC.SetTheory.InnerModel
