import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseDecode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerSmallMouse

/-! # 有界生成判据的可靠性

上层内的有界历史决定一个真实初段。用其可迭代性读回坍塌，并将
生成界扩至给定界下的后继序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ r F E a ρ q s : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_origin_d.short_l {Y V γ σ} (or' : M.IsOrdinal r)
    (m : Dj_mouse_code_d k ω s) (h : Dj_origin_d k ω θ Y V ρ q s)
    (step : M.SuccessorOf σ γ) (sr : M.mem σ r) (rs : M.MemberSubset ρ σ) :
    Dj_short_d k ω r s := by
  obtain_dep ⟨d, X, U, p, _, code, st, _, gen, _⟩ := h
  obtain_dep ⟨_, _, _, code', mouse⟩ := m
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code code'
  have oρ := st.ordinal.mem gen.1
  rcases KP.ordinal_trichotomy_l k oρ (or'.mem sr) with eq | lt | gt
  · subst σ
    exact ⟨d, X, U, γ, ρ, p, code, mouse, sr, step, gen⟩
  · obtain_dep ⟨τ, _, next⟩ := KP.ordinal_successor_l k oρ
    have low := dj_successor_le_l k oρ (or'.mem sr) next lt
    have tr := low.elim (fun eq => eq.symm ▸ sr) (or'.transitive σ sr τ)
    have td := oc_succ_in_lim_l k st.limit_l gen.1 next
    exact ⟨d, X, U, ρ, τ, p, code, mouse, tr, next,
      gen.enlarge_l K st (fun i hi => (next i).mpr (.inl hi)) td⟩
  · exact (KP.mem_irrefl_d k σ (rs σ gt)).elim

theoremₛ Dj_decode_d.sound_l {κ b B W}
    (hw : M.IsOmega ω) (wt : M.mem ω θ) (rr : M.IsOrdinal r) (rt : M.mem r θ)
    (level : Dj_high_level_d k κ θ F b B W) (eb : M.MemberSubset E B)
    (h : Dj_decode_d k ω θ r F E a ρ q s) :
    Dj_short_d k ω r s ∧ ∃ Y V, M.IsOrdinal a ∧ Ja_value_d F a Y ∧ Ra_cut_d F Y V ∧
      Dj_iterable_d k θ Y V ∧ M.mem ρ θ ∧ Finite_d I ω q ∧
      (∀ i, M.mem i q → M.IsOrdinal i) ∧ Dj_origin_d k ω θ Y V ρ q s := by
  obtain_dep ⟨pr, ⟨γ, _, σ, sr, step, rs⟩, ⟨n, nw, f, _, idx⟩, ord,
    Y, ye, V, _, J, _, H, _, hist, cut, ty, qy, hc, mc⟩ := h
  have ly := (ra_history_sound_l Z hist).1
  have lev := ja_value_congr_l K hist.1 ly (fun x xy =>
    ⟨fun xv => (cut.1 x xv).2, cut.2 x xy⟩)
  have yb := eb Y ye
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k hist.1 level.limit.1 with eq | lt | gt
    · have eq' := ja_value_unique_l K (eq ▸ lev) level.level
      exact (KP.mem_irrefl_d k B (eq' ▸ yb)).elim
    · exact lt
    · have by' := ja_value_mem_l K gt level.level lev
      exact (KP.mem_irrefl_d k Y (ja_value_trans_l K ly B by' Y yb)).elim
  have init := dj_initial_of_cut_l Z hist.1 level.limit.1 (level.limit.1.transitive a ab)
    lev level.level cut level.cut
  have it := level.iterable.initial_l Z init ty
  have st := it.stage_l Z
  have pt := st.ordinal.transitive r rt ρ pr
  have high := ja_value_trans_l K ly θ ty
  obtain_dep ⟨α, L, T, oa, order, seed, hull⟩ := hc.read_l Z hw hist.1 ly
    (fun i hi => high i (st.ordinal.transitive ω wt i hi)) (fun i hi => high i (st.ordinal.transitive ρ pt i hi)) qy
  obtain_dep ⟨result, d, X, U, code, rd⟩ := mc.result_l
  have fin : Finite_d I ω q := ⟨n, nw, idx.bound_l k⟩
  obtain ⟨m, orig⟩ := result.origin_l Z hw it (fun i hi => (cut.1 i hi).1) pt qy fin ord oa order seed hull code rd
  exact ⟨orig.short_l Z rr m step sr rs, Y, V, hist.1, lev, cut, it, pt, fin, ord, orig⟩

/-- 只要外层谓词在所有候选载体上相同，核验结果保持。 -/
theoremₛ Dj_decode_d.congr_l {G}
    (same : ∀ Y, M.mem Y E → ∀ x, M.mem x Y → (M.mem x F ↔ M.mem x G))
    (h) : Dj_decode_d k ω θ r G E a ρ q s := by
  obtain_dep ⟨pr, lim, idx, ord, Y, ye, V, ve, J, je, H, he, hist, cut, rest⟩ := h
  refine ⟨pr, lim, idx, ord, Y, ye, V, ve, J, je, H, he, hist, ?_, rest⟩
  exact ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp cut) x).trans (and_congr_right (same Y ye x))

end YesMetaZFC.SetTheory.InnerModel
