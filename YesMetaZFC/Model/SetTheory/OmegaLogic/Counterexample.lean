import YesMetaZFC.Model.SetTheory.OmegaLogic.Generic

/-! # Ω 反例的集合力迫见证

同一滤子中的两个条件分别力迫理论成立、结论失败。记录它们的共同正加强，
即可在可数模型中用一个实际泛型重新读出反例。此见证可在秩模型中解释。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private theorem ol_failure_body_closed_l : (Definitional.Formula.neg ol_sentence_body_m).FreeClosed := ol_sentence_body_closed_l

private theorem ol_force_failure_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z p ω α a : Term n) :
    Formula.satisfies ρ (ol_force_m (.neg ol_sentence_body_m) B R z p ω α a) ↔
      Ol_force_d (.neg ol_sentence_body_m) (B.eval ρ) (R.eval ρ) (z.eval ρ) (p.eval ρ)
        (ω.eval ρ) (α.eval ρ) (a.eval ρ) :=
  ol_force_sat_l (.neg ol_sentence_body_m) ol_failure_body_closed_l hE ρ B R z p ω α a

@[simp] private theorem ol_force_failure_closed_l {n} (B R z p ω α a : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hp : p.freeSupport = [])
    (hw : ω.freeSupport = []) (hα : α.freeSupport = []) (ha : a.freeSupport = []) :
    (ol_force_m (.neg ol_sentence_body_m) B R z p ω α a).FreeClosed := by
  apply ol_force_m_freeClosed <;> first | exact ol_failure_body_closed_l | assumption

set_predicate Ol_counterexample_d / ol_counterexample_m (ω T a) in M :=
  ⟪∃ B R z p q r α, cond_order_sat_l(B, R, z) ∧ Formula.satisfies_isOrdinal_iff(α) ∧
    r ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(r, z) ∧ p ∈ B ∧ q ∈ B ∧
    entry_sat_l(r, p, R) ∧ entry_sat_l(r, q, R) ∧ ol_force_rank_sat_l(B, R, z, p, ω, α, T) ∧
    ol_force_failure_sat_l(B, R, z, q, ω, α, a)⟫

noncomputable def Ol_bad_generic_d (Z : M.Models ZF) (ω T a : M.Domain) : Prop :=
  ∃ (B R z : M.Domain) (O : Cond_order_d M B R z) (G : M.Domain → Prop)
    (g : Generic_d M B R z G) (b : M.Domain) (_gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain),
    (∀ x t, Check_d M b x t → Qval_d M B R z G t (j x)) ∧
    ∃ α, M.IsOrdinal α ∧ Ol_rank_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j ω) (j α) (j T) ∧
      ¬ Ol_sentence_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j ω) (j α) (j a)

theorem ol_counterexample_of_generic_l (Z : M.Models ZF) {ω T a : M.Domain}
    (bad : Ol_bad_generic_d Z ω T a) : Ol_counterexample_d ω T a := by
  obtain_dep ⟨B,R,z,O,G,g,b,gb,j,c,α,o,hT,ha⟩ := bad
  let E := preserves_zf_l O Z g
  let I := kp_pair_l (ZF.modelsKP E)
  obtain_dep ⟨p,gp,fp⟩ := (ol_force_truth_l O Z g gb j c ol_rank_body_m ol_rank_body_closed_l ω α T).mpr
    ((ol_rank_sat_l I E.1 _ (.bound 2) (.bound 1) .newest).mpr hT)
  obtain_dep ⟨q,gq,fq⟩ := (ol_force_truth_l O Z g gb j c (.neg ol_sentence_body_m) ol_failure_body_closed_l ω α a).mpr
    ((Formula.satisfies_neg_iff _ _).mpr (fun h => ha ((ol_sentence_sat_l I E.1 _ (.bound 2) (.bound 1) .newest).mp h)))
  obtain_dep ⟨r,gr,rp,rq⟩ := g.directed p q gp gq
  exact_pack ⟨B,R,z,p,q,r,α,O,o,(g.proper r gr).1,(g.proper r gr).2,
    (g.proper p gp).1,(g.proper q gq).1,rp,rq,fp,fq⟩

theorem ol_counterexample_read_l (Z : M.Models ZF) {ω T a α B R z : M.Domain}
    (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G) {b} (gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain)
    (c : ∀ x t, Check_d M b x t → Qval_d M B R z G t (j x))
    {p q} (gp : G p) (gq : G q) (fp : Ol_force_d ol_rank_body_m B R z p ω α T)
    (fq : Ol_force_d (.neg ol_sentence_body_m) B R z q ω α a) :
    let I := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    Ol_rank_d I (j ω) (j α) (j T) ∧ ¬ Ol_sentence_d I (j ω) (j α) (j a) := by
  let E := preserves_zf_l O Z g
  let I := kp_pair_l (ZF.modelsKP E)
  have hT := (ol_force_truth_l O Z g gb j c ol_rank_body_m ol_rank_body_closed_l ω α T).mp ⟨p,gp,fp⟩
  have ha := (ol_force_truth_l O Z g gb j c (.neg ol_sentence_body_m) ol_failure_body_closed_l ω α a).mp ⟨q,gq,fq⟩
  exact ⟨(ol_rank_sat_l I E.1 _ (.bound 2) (.bound 1) .newest).mp hT,
    fun h => (Formula.satisfies_neg_iff _ _).mp ha ((ol_sentence_sat_l I E.1 _ (.bound 2) (.bound 1) .newest).mpr h)⟩

theorem ol_invalid_generic_l (Z : M.Models ZF) (d : Nat → M.Domain) (onto : Function.Surjective d)
    {ω T a : M.Domain} (bad : ¬ Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a) : Ol_bad_generic_d Z ω T a := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply ol_generic_valid_l Z d onto
  intro B R z O G g b gb _ _ j c α o hT
  exact Classical.byContradiction (fun ha => h ⟨B,R,z,O,G,g,b,gb,j,c,α,o,hT,ha⟩)

end YesMetaZFC.SetTheory.OmegaLogic
