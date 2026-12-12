import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeParameters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeOrdinal

/-! # 稳定初段中的最小构造参数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 极限的最小叶参数集连同一份推导已在某个实际稳定初段中，且在该初段仍最小。 -/
theorem Ra_liminf_d.least_pc_param_l (Z : M.Models ZF) {θ F δ Y P ω x : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) (lim : M.IsLimitOrdinal δ) (hw : M.IsOmega ω) (hx : M.mem x Y) :
    let k := ZF.modelsKP Z
    ∃ p β X A, Ra_stable_d θ F β X A ∧ Ra_pc_param_d k ω P Y x p ∧ Ra_pc_param_d k ω A X x p ∧
      ∀ q, (Ra_pc_param_d k ω P Y x q ∨ Ra_pc_param_d k ω A X x q) → p = q ∨ Op_lt_d p q := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨p, hp, least⟩ := ra_pc_param_least_l Z hw h.1 h.2.1 hx
  obtain_dep ⟨hpY, c, T, hTY, G, gT, n, nT, cert, fin, val, leaves⟩ := hp
  have source : Ra_pc_param_d k ω P Y x p := ⟨hpY, c, T, hTY, G, gT, n, nT, cert, fin, val, leaves⟩
  obtain_dep ⟨b, hb, U, hU, pU⟩ := (ja_limit_l K lim h.2.1 p).mp hpY
  obtain_dep ⟨d, hd, V, hV, tV⟩ := (ja_limit_l K lim h.2.1 T).mp hTY
  obtain_dep ⟨β, hβ, X, hX, hpX, hTX⟩ :
      ∃ β, M.mem β δ ∧ ∃ X, Ja_value_d P β X ∧ M.mem p X ∧ M.mem T X := by
    rcases lim.1.compare_eq_l Z.1 hb hd with eq | lt | lt
    · subst d
      exact ⟨b, hb, U, hU, pU, ja_value_mono_l K (fun _ h => h) hV hU T tV⟩
    · exact ⟨d, hd, V, hV, ja_value_mono_l K ((lim.1.mem hd).transitive b lt) hU hV p pU, tV⟩
    · exact ⟨b, hb, U, hU, pU, ja_value_mono_l K ((lim.1.mem hb).transitive d lt) hV hU T tV⟩
  obtain_dep ⟨A, cut⟩ := ra_cut_exists_l k P X
  have tr := ja_value_trans_l K hX
  have eq t (ht : M.mem t X) : M.mem t A ↔ M.mem t P :=
    ((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht)
  have down : Ra_pc_param_d k ω A X x p :=
    ⟨hpX, c, T, hTX, G, gT, n, nT, ra_pc_congr_l Z cert (fun t ht => (eq t (tr T hTX t ht)).symm), fin, val, leaves⟩
  have sub := ja_value_mono_l K (lim.1.transitive β hβ) hX h.2.1
  have up q (hq : Ra_pc_param_d k ω A X x q) : Ra_pc_param_d k ω P Y x q := by
    obtain_dep ⟨hq, c, U, hU, G, gU, n, nU, hf, fin, val, leaves⟩ := hq
    exact ⟨sub q hq, c, U, sub U hU, G, gU, n, nU, ra_pc_congr_l Z hf (fun t ht => eq t (tr U hU t ht)), fin, val, leaves⟩
  exact ⟨p, β, X, A, (h.2.2.1 β X A).mpr ⟨hβ, hX, cut⟩, source, down, fun q hq => least q (hq.elim id (up q))⟩

/-- 极限元素的完整有限序数参数及两份核验界已同时出现在一个真实稳定初段。 -/
theorem Ra_liminf_d.ordinal_name_l (Z : M.Models ZF) {θ F δ Y P ω x : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) (lim : M.IsLimitOrdinal δ) (hw : M.IsOmega ω) (hx : M.mem x Y) :
    ∃ p β X A T W, Ra_stable_d θ F β X A ∧ M.mem p X ∧
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      M.mem T X ∧ M.mem W X ∧ Ra_si_name_d P T W p x ∧ Ra_si_name_d A T W p x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨p, pY, fin, ord, T, tY, W, wY, name⟩ := ra_si_name_cover_l Z hw h.1 h.2.1 hx
  have cl := (ja_value_closed_l K h.1 h.2.1).1
  obtain_dep ⟨E, eY, _, _, contains⟩ := rd_finite_enclosed_l k cl tY name.output_l.1 [p, T, W] (by
    intro a ha
    apply ja_transitive_enclosure_l Z h.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact pY
    · exact tY
    · exact wY)
  obtain_dep ⟨β, hβ, X, hX, eX⟩ := (ja_limit_l K lim h.2.1 E).mp eY
  have tr := ja_value_trans_l K hX
  have pX := tr E eX p (contains p (by simp))
  have tX := tr E eX T (contains T (by simp))
  have wX := tr E eX W (contains W (by simp))
  obtain_dep ⟨A, cut⟩ := ra_cut_exists_l k P X
  exact ⟨p, β, X, A, T, W, (h.2.2.1 β X A).mpr ⟨hβ, hX, cut⟩, pX, fin, ord, tX, wX, name,
    name.congr_l Z (fun y hy => (((ra_cut_iff_l.mp cut) y).trans (and_iff_right (tr T tX y hy))).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
