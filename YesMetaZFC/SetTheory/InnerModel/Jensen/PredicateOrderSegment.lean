import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderHistoryLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 规范有序微层的 Σ₁ 识别

只在证书的传递界上取谓词迹。对整个局部递归历史验证后，所得良序必为
原层规范良序的初段，因而可在该初段内检验某个候选之前的全部见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_osc_d / ra_osc_m (D b p T U S) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(b) ∧ kpair0_sat_l(p, U, S) ∧ Ra_order_wit_d(D, b, p, T)⟫

theorem ra_osc_delta_l {n} (D b p T U S : Term n) : (ra_osc_m D b p T U S).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (kpair0_delta_l ..) (ra_order_wit_delta_l ..))

noncomputable def pr_osc_m {n} (D b p T U S : Term n) : Formula 1 n :=
  .conj (pr_cut_m T D) (pr_base_m (ra_osc_m D b p T U S))

derive_free_closed pr_osc_m

theorem pr_osc_delta_l {n} (D b p T U S : Term n) : Pr_delta_d (pr_osc_m D b p T U S) :=
  .conj (.cut ..) (.pure (ra_osc_delta_l ..))

set_option backward.isDefEq.respectTransparency false in
theorem pr_osc_sat_l (k : M.Models KP) {c C B R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C B R) (tr : M.TransitiveSet C) {n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n) (D b p T U S : Term n) :
    Formula.satisfies ρ (pr_osc_m D b p T U S) ↔ Ra_cut_d B (T.eval ρ).val (D.eval ρ).val ∧
      Ra_osc_d (D.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val (U.eval ρ).val (S.eval ρ).val := by
  rw [pr_osc_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l _ k hs tr,
    pr_base_sat_l _ k hs tr _ _ (ra_osc_delta_l ..)]
  exact and_congr Iff.rfl (by simpa only [pr_eval_l] using
    (ra_osc_sat_l k (pr_env_l _ (hs := hs) ρ) D b p T U S))

/-- 前两个槽依次为微层载体和它的规范良序。 -/
noncomputable def pr_order_seg_m : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (pr_osc_m .newest (.bound 3) (.bound 2) (.bound 1) (.bound 4) (.bound 5)))))

theorem pr_order_seg_closed_l : pr_order_seg_m.FreeClosed :=
  pr_osc_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

theorem pr_order_seg_sigma1_l : Pr_sigma1_d pr_order_seg_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .bounded (pr_osc_delta_l ..)

theorem ja_order_seg_cert_l (Z : M.Models ZF) {A B α C U S : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (uC : M.mem U C)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x B))
    : (∃ b p T D : {x // M.mem x C}, Ra_cut_d B T.val D.val ∧ Ra_osc_d D.val b.val p.val T.val U S) ↔
        ∃ b, M.IsOrdinal b ∧ Ra_order_value_d A b U S := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  have cut {T D} (tC : M.mem T C) : Ra_cut_d A T D ↔ Ra_cut_d B T D := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx => same x (tr T tC x hx))
  have trace {T D b p} (tC : M.mem T C) (h : Ra_cut_d B T D) :
      Ra_order_wit_d A b p T ↔ Ra_order_wit_d D b p T :=
    (ra_order_wit_read_l (ra_order_env_l A) b p T).trans
      ((ra_order_history_trace_l k (ra_order_env_l A) (ra_order_env_l D) (fun x hx =>
        (((ra_cut_iff_l.mp ((cut tC).mpr h)) x).trans (and_iff_right hx)).symm)).trans
        (ra_order_wit_read_l (ra_order_env_l D) b p T).symm)
  constructor
  · rintro ⟨b, p, T, D, h, ob, tag, verify⟩
    let η := ra_order_env_l A
    have mat := (ra_order_wit_read_l η b.val p.val T.val).mp ((trace T.property h).mpr verify)
    obtain_dep ⟨F, G, cert, hb, hp⟩ := (rc_matrix_sat_l k.1 ra_order_op_s η b.val p.val T.val).mp mat
    exact ⟨b.val, ob, p.val, (ra_order_rec_read_l k η b.val p.val).mp ⟨T.val, F, G, cert, hb, hp⟩, tag⟩
  · rintro ⟨b, ob, p, hp, tag⟩
    let η := ra_order_env_l A
    have hist : Si_cert_d C (rc_value_s ra_order_op_s) η b p := by balance [ra_order_history_in_l]
    obtain ⟨T, tC, tt, hpT, mat⟩ := hist
    obtain ⟨D, hD⟩ := ra_cut_exists_l k A T
    obtain ⟨F, _, cert, hb, _⟩ := (rc_matrix_sat_l k.1 ra_order_op_s η b p T).mp mat
    have bC := tr T tC b (tt F cert.domain b hb)
    have hD' := (cut tC).mp hD
    exact ⟨⟨b, bC⟩, ⟨p, tr T tC p hpT⟩, ⟨T, tC⟩, ⟨D, cl.2 T tC D hD⟩,
      hD', ob, tag, (trace tC hD').mp ((ra_order_wit_read_l η b p T).mpr mat)⟩

theorem pr_order_seg_read_l (Z : M.Models ZF) {A B α c C R : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2)
    : Formula.satisfies ρ pr_order_seg_m ↔
        ∃ b, M.IsOrdinal b ∧ Ra_order_value_d A b (ρ.bound 0).val (ρ.bound 1).val := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  simp only [pr_order_seg_m, Formula.satisfies_exists_iff, pr_osc_sat_l (ZF.modelsKP Z) hs tr]
  balance [ja_order_seg_cert_l, (ρ.bound 0).property]

end YesMetaZFC.SetTheory.InnerModel
