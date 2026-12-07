import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor
import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals

/-! # §7.3c 可闭不可达层处的 `NS` 预稠密性与上下力迫传递

将 `Lcoll(ω₁, < η)` 与截断层 `Lcoll(ω₁, < δ)` 的因子分解（`lcoll_factor_agree_l`）和
尾部可数闭强迫的平稳保持（`lcoll_tail_stationary_l`）结合，证明：
1. 对下层好子集名称 `σ`，`B_δ` 内力迫 `σ` 平稳则 `B_η` 内亦然（`lcoll_force_stat_up_l`）；
2. 对下层好子集名称 `σ, τ`，`B_η` 内力迫 `σ ∩ τ` 含平稳子集则 `B_δ` 内亦然（`lcoll_force_inter_down_l`）；
3. 若不可达基数 `δ ∈ η`（`κ ∈ δ`）对阵列闭包函数 `F_arr` 与第二类预算函数 `F₂` 同时封闭，
   则在任意 `B_δ`-泛型扩张中，由 `lcoll_factor_nice_family_l` 截出的每行名称 `A_{n,δ}` 均实际为
   `NS_{e_δ(κ)}⁺` 预稠密族（`ns_predense_at_closed_inacc_l`）。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.InnerModel
universe u

section PredenseHelpers

private noncomputable def bp_term2 {d} (t₀ t₁ : Term d) : Fin 2 → Term d :=
  fun i => match i.1 with | 0 => t₀ | _ => t₁

private noncomputable def bp_term3 {d} (t₀ t₁ t₂ : Term d) : Fin 3 → Term d :=
  fun i => match i.1 with | 0 => t₀ | 1 => t₁ | _ => t₂

private theorem bp_term2_closed_l {d} {t₀ t₁ : Term d}
    (h0 : t₀.freeSupport = []) (h1 : t₁.freeSupport = []) :
    ∀ i, (bp_term2 t₀ t₁ i).freeSupport = [] := fun ⟨k, _⟩ => by
  match k with | 0 => exact h0 | _ + 1 => exact h1

private theorem bp_term3_closed_l {d} {t₀ t₁ t₂ : Term d}
    (h0 : t₀.freeSupport = []) (h1 : t₁.freeSupport = []) (h2 : t₂.freeSupport = []) :
    ∀ i, (bp_term3 t₀ t₁ t₂ i).freeSupport = [] := fun ⟨k, _⟩ => by
  match k with | 0 => exact h0 | 1 => exact h1 | _ + 2 => exact h2

private noncomputable def bp_env2 {M : Structure.{u}} (a b : M.Domain) (f : Nat → M.Domain) : Env M 2 :=
  ⟨fun i => match i.1 with | 0 => a | _ => b, f⟩

private noncomputable def bp_env3 {M : Structure.{u}} (a b c : M.Domain) (f : Nat → M.Domain) : Env M 3 :=
  ⟨fun i => match i.1 with | 0 => a | 1 => b | _ => c, f⟩

private theorem bp_fs_w1 {d} {t : Term d} (h : t.freeSupport = []) : t.weaken.freeSupport = [] := by
  cases t <;> exact h

private theorem bp_eq_closed {d} {s t : Term d}
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (Formula.extensionalEq s t).FreeClosed := by
  dsimp only [Formula.extensionalEq]
  exact fun ⟨k, _⟩ => by match k with | 0 => exact hs | 1 => exact ht

private theorem bp_subset_closed {d} {s t : Term d}
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (Formula.subset s t).FreeClosed := by
  dsimp only [Formula.subset]
  exact fun ⟨k, _⟩ => by match k with | 0 => exact hs | 1 => exact ht

private theorem bp_eval_bound_five_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 5)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 5) = Definitional.Term.eval ρ (.bound 4) := rfl

private theorem bp_eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem bp_eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private theorem bp_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (p a b : M.Domain) :
    I.Codes p a b ↔ KPair_d M p a b := by
  let σ : Env M 3 := ((⟨fun _ => p, fun _ => p⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem bp_forces_neg_witness_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {B R z : M.Domain} {n : Nat} {φ : Formula 1 n} {ρ : Env M n} {p : M.Domain}
    (hReg : Regular_d M B R z (Forces_d M B R z φ ρ))
    (hpB : M.mem p B) (hpz : p ≠ z)
    (hNo : ¬ Forces_d M B R z φ ρ p) :
    ∃ q, Below_d M B R z q p ∧ Forces_d M B R z (.neg φ) ρ q := by
  apply Classical.byContradiction
  intro hNot
  apply hNo
  refine hReg.2 p hpB hpz fun q hqp => Classical.byContradiction fun hNoR => hNot ⟨q, hqp, ?_⟩
  rw [forces_neg_l hZFC.1]
  exact fun r hrq hr => hNoR ⟨r, hrq, hr⟩

private theorem bp_lcoll_nice_sub_mono_l {M : Structure.{u}} (hKP : M.Models KP)
    {e₀ κ B₁ B₂ τ : M.Domain} (hSub : M.MemberSubset B₁ B₂)
    (hNice : Lcoll_nice_sub_d M e₀ κ B₁ τ) : Lcoll_nice_sub_d M e₀ κ B₂ τ := by
  intro w hw
  obtain_dep ⟨α, s, q, hακ, hs, hqB₁, _, hKp⟩ := hNice w hw
  have hqB₂ : M.mem q B₂ := hSub q hqB₁
  exact_pack ⟨α, s, q, hακ, hs, hqB₂, fun hEq => KP.mem_irrefl_d hKP B₂ (hEq ▸ hqB₂), hKp⟩

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate bp_hartogs_native_d / bp_hartogs_m (κ ω) in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies bp_hartogs_native_sat_l :=
  ⟪Formula.satisfies_isOrdinal_iff(κ) ∧ ∀ x2, Formula.satisfies_isOrdinal_iff(x2) → (x2 ∈ κ ↔ Formula.satisfies_cardinalLessOrEqual_iff(x2, ω))⟫

end

private theorem bp_hartogs_closed_l {d} (κ ω : Term d)
    (hκ : κ.freeSupport = []) (hω : ω.freeSupport = []) :
    (bp_hartogs_m κ ω).FreeClosed := by
  dsimp only [bp_hartogs_m]
  exact ⟨Formula.isOrdinal_freeClosed _ hκ,
    Formula.isOrdinal_freeClosed _ rfl,
    ⟨⟨rfl, bp_fs_w1 hκ⟩, Formula.cardinalLessOrEqual_freeClosed _ _ _ rfl (bp_fs_w1 hω)⟩⟩

private theorem bp_hartogs_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) {d} (ρ : Env K d)
    (κ ω : Term d) :
    Formula.satisfies ρ (bp_hartogs_m κ ω) ↔
      K.IsHartogsNumber (kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ))))
        (κ.eval ρ) (ω.eval ρ) := by
  let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
  rw [bp_hartogs_m, Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff]
  refine and_congr Iff.rfl ?_
  rw [Formula.satisfies_forall_iff]
  refine forall_congr' fun α => ?_
  simp only [Formula.satisfies_imp_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_cardinalLessOrEqual_iff IK hKZ.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

end PredenseHelpers

section ForceTransferUp

-- `lcoll_force_stat_up_l` 13 元参数编号：
-- `ω(12) κ(11) δ(10) η(9) e₀(8) B_δ(7) R_δ(6) B_η(5) R_η(4) c_κ(3) σ(2) p(1) q(0)`

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fup_p1_native_d / fup_p1_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fup_p1_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(v12) ∧ bp_hartogs_sat_l(v11, v12) ∧ v10 ⊆ v9 ∧ Formula.satisfies_isOrdinal_iff(v10)⟫

end

private theorem fup_p1_closed_l : fup_p1_m.FreeClosed := by
  dsimp only [fup_p1_m]
  exact ⟨Formula.isOmega_freeClosed _ rfl, bp_hartogs_closed_l _ _ rfl rfl,
    bp_subset_closed rfl rfl, Formula.isOrdinal_freeClosed _ rfl⟩

private theorem fup_p1_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 13) :
    Formula.satisfies ηK fup_p1_m ↔
      K.IsOmega (ηK.bound 12) ∧
      K.IsHartogsNumber (kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ))))
        (ηK.bound 11) (ηK.bound 12) ∧
      K.MemberSubset (ηK.bound 10) (ηK.bound 9) ∧
      K.IsOrdinal (ηK.bound 10) := by
  rw [fup_p1_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [Formula.satisfies_isOmega_iff]; rfl
  · exact bp_hartogs_sat_l hKZ ηK _ _
  · rw [Formula.satisfies_subset_iff]; rfl
  · rw [Formula.satisfies_isOrdinal_iff]; rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fup_p2_native_d / fup_p2_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fup_p2_native_sat_l :=
  ⟪lcoll_on_sat_l(v12, v11, v10, v7, v6) ∧ lcoll_on_sat_l(v12, v11, v9, v5, v4) ∧
    cond_order_sat_l(v7, v6, v7) ∧ cond_order_sat_l(v5, v4, v5)⟫

end

private theorem fup_p2_closed_l : fup_p2_m.FreeClosed := by
  dsimp only [fup_p2_m]
  exact ⟨lcoll_on_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    lcoll_on_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    cond_order_m_freeClosed _ _ _ rfl rfl rfl,
    cond_order_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem fup_p2_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 13) :
    Formula.satisfies ηK fup_p2_m ↔
      let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
      Lcoll_on_d IK (ηK.bound 12) (ηK.bound 11) (ηK.bound 10) (ηK.bound 7) (ηK.bound 6) ∧
      Lcoll_on_d IK (ηK.bound 12) (ηK.bound 11) (ηK.bound 9) (ηK.bound 5) (ηK.bound 4) ∧
      Cond_order_d K (ηK.bound 7) (ηK.bound 6) (ηK.bound 7) ∧
      Cond_order_d K (ηK.bound 5) (ηK.bound 4) (ηK.bound 5) := by
  let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
  rw [fup_p2_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact lcoll_on_sat_l hKZ.1 IK ηK _ _ _ _ _
  · exact lcoll_on_sat_l hKZ.1 IK ηK _ _ _ _ _
  · rw [cond_order_sat_l hKZ.1]; rfl
  · rw [cond_order_sat_l hKZ.1]; rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fup_p3_native_d / fup_p3_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fup_p3_native_sat_l :=
  ⟪(∀ x13, ¬ x13 ∈ v8) ∧ v8 ∈ v7 ∧ (∀ x14 ∈ v5, entry_sat_l(x14, v8, v4)) ∧ check_sat_l(v8, v11, v3)⟫

end

private theorem fup_p3_closed_l : fup_p3_m.FreeClosed := by
  dsimp only [fup_p3_m]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨rfl, rfl⟩, entry_m_freeClosed _ _ _ rfl rfl rfl⟩,
    check_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem fup_p3_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 13) :
    Formula.satisfies ηK fup_p3_m ↔
      (∀ x, ¬ K.mem x (ηK.bound 8)) ∧
      K.mem (ηK.bound 8) (ηK.bound 7) ∧
      (∀ x, K.mem x (ηK.bound 5) → Entry_d K x (ηK.bound 8) (ηK.bound 4)) ∧
      Check_d K (ηK.bound 8) (ηK.bound 11) (ηK.bound 3) := by
  rw [fup_p3_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest]
    rfl
  · rw [Formula.satisfies_mem_iff]; rfl
  · simp only [Formula.satisfies_forallMem_iff, entry_sat_l K hKZ.1, Definitional.Term.eval_newest]
    rfl
  · rw [check_sat_l K hKZ.1]; rfl

section
variable {M : Structure.{u}}

private set_predicate fup_p4_native_d / fup_p4_m (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12) bound in M satisfies fup_p4_shape_l :=
  ⟪lcoll_nice_sub_sat_l(p8, p11, p7, p2) ∧ p1 ∈ p7 ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p1, p7) ∧
    below_sat_l(p5, p4, p5, p0, p1) ∧ force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩] (consₛ(p3, constₛ(1, p2)), p7, p6, p7, p1, p3) ∧ force_closed_read_l[⟨(.neg (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩] (consₛ(p3, constₛ(1, p2)), p5, p4, p5, p0, p3)⟫

end

private theorem fup_p4_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 13) :
    Formula.satisfies ηK fup_p4_m ↔
      let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
      let eEnv := bp_env2 (ηK.bound 3) (ηK.bound 2) (fun _ => ηK.bound 3)
      Lcoll_nice_sub_d K (ηK.bound 8) (ηK.bound 11) (ηK.bound 7) (ηK.bound 2) ∧
      K.mem (ηK.bound 1) (ηK.bound 7) ∧
      ηK.bound 1 ≠ ηK.bound 7 ∧
      Below_d K (ηK.bound 5) (ηK.bound 4) (ηK.bound 5) (ηK.bound 0) (ηK.bound 1) ∧
      Forces_d K (ηK.bound 7) (ηK.bound 6) (ηK.bound 7) φStat eEnv (ηK.bound 1) ∧
      Forces_d K (ηK.bound 5) (ηK.bound 4) (ηK.bound 5) (.neg φStat) eEnv (ηK.bound 0) := by
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let eEnv := bp_env2 (ηK.bound 3) (ηK.bound 2) (fun _ => ηK.bound 3)
  rw [fup_p4_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · rw [lcoll_nice_sub_sat_l hKZ.1]; rfl
  · rw [Formula.satisfies_mem_iff]; rfl
  · rw [Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hKZ.1]; rfl
  · rw [below_sat_l K hKZ.1]; rfl
  · rw [force_at_sat_l]
    exact forces_env_l hKZ.1 φStat hS _ eEnv (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) _
  · rw [force_at_sat_l]
    exact forces_env_l hKZ.1 (.neg φStat) hS _ eEnv (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) _

private theorem fup_eval_stat_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_δ R_δ c_κ σ p : N.Domain} {G_δ : N.Domain → Prop}
    (O_δ : Cond_order_d N B_δ R_δ B_δ) (hGδ : Generic_d N B_δ R_δ B_δ G_δ)
    {κ_E σ_E : (extension_l N (ZFC.models_zf_l hNZ) B_δ R_δ B_δ G_δ).Domain}
    (hcκV : Qval_d N B_δ R_δ B_δ G_δ c_κ κ_E) (hσV : Qval_d N B_δ R_δ B_δ G_δ σ σ_E)
    (hpG : G_δ p)
    (hF : Forces_d N B_δ R_δ B_δ (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      (bp_env2 c_κ σ (fun _ => c_κ)) p) :
    Oc_stationary_d κ_E σ_E := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_δ R_δ B_δ G_δ
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρM : Env N 2 := bp_env2 c_κ σ (fun _ => c_κ)
  let ηE : Env E 2 := bp_env2 κ_E σ_E (fun _ => κ_E)
  have hEnv : Env_val_d hNZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hcκV
    | bound i => match i with | ⟨0, _⟩ => exact hcκV | ⟨1, _⟩ => exact hσV
  exact (oc_stationary_sat_l ηE (.bound 0) (.bound 1)).mp
    ((forcing_truth_l O_δ hNZF hGδ φStat hS ρM ηE hEnv).mp ⟨p, hpG, hF⟩)

private theorem fup_refute_neg_stat_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ σ q : N.Domain} {G_η : N.Domain → Prop}
    (O_η : Cond_order_d N B_η R_η B_η) (hGη : Generic_d N B_η R_η B_η G_η)
    {κ_E σ_E : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G_η).Domain}
    (hcκV : Qval_d N B_η R_η B_η G_η c_κ κ_E) (hσV : Qval_d N B_η R_η B_η G_η σ σ_E)
    (hqG : G_η q)
    (hF : Forces_d N B_η R_η B_η (.neg (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2))
      (bp_env2 c_κ σ (fun _ => c_κ)) q)
    (hStat : Oc_stationary_d κ_E σ_E) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_η R_η B_η G_η
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρM : Env N 2 := bp_env2 c_κ σ (fun _ => c_κ)
  let ηE : Env E 2 := bp_env2 κ_E σ_E (fun _ => κ_E)
  have hEnv : Env_val_d hNZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hcκV
    | bound i => match i with | ⟨0, _⟩ => exact hcκV | ⟨1, _⟩ => exact hσV
  have hSatNeg := (forcing_truth_l O_η hNZF hGη (.neg φStat) hS ρM ηE hEnv).mp ⟨q, hqG, hF⟩
  rw [Formula.satisfies_neg_iff] at hSatNeg
  exact hSatNeg ((oc_stationary_sat_l ηE (.bound 0) (.bound 1)).mpr hStat)

private theorem fup_reflect_contradict_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ p q : N.Domain}
    (hω : N.IsOmega ω)
    (hκ : N.IsHartogsNumber (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) κ ω)
    (hSub : N.MemberSubset δ η) (_hOrdδ : N.IsOrdinal δ)
    (hColδ : Lcoll_on_d (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) ω κ δ B_δ R_δ)
    (hColη : Lcoll_on_d (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) ω κ η B_η R_η)
    (O_δ : Cond_order_d N B_δ R_δ B_δ) (O_η : Cond_order_d N B_η R_η B_η)
    (_he₀ : ∀ x, ¬ N.mem x e₀) (he₀δ : N.mem e₀ B_δ)
    (hTopη : ∀ x, N.mem x B_η → Entry_d N x e₀ R_η)
    (hcκ : Check_d N e₀ κ c_κ)
    (hσNice : Lcoll_nice_sub_d N e₀ κ B_δ σ)
    (hpδ : N.mem p B_δ) (_hpne : p ≠ B_δ)
    (hqp : Below_d N B_η R_η B_η q p)
    (hForceδ : Forces_d N B_δ R_δ B_δ (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      (bp_env2 c_κ σ (fun _ => c_κ)) p)
    (hForceNeg : Forces_d N B_η R_η B_η (.neg (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2))
      (bp_env2 c_κ σ (fun _ => c_κ)) q) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let hNKP := ZF.modelsKP hNZF
  obtain_dep ⟨G_η, hGη, hqGη, _, _, _⟩ := countable_extension_l hNZ O_η enumN hEnumN hqp.1 hqp.2.1
  have hSubB := lcoll_on_sub_l hNKP hSub hColδ hColη
  have hpη : N.mem p B_η := hSubB.1 p hpδ
  have hpGη : G_η p := hGη.upward q p hqGη hpη hqp.2.2
  have he₀η : N.mem e₀ B_η := hSubB.1 e₀ he₀δ
  have he₀Gη : G_η e₀ := hGη.upward p e₀ hpGη he₀η (hTopη p hpη)
  obtain_dep ⟨J_tail, hJtail⟩ := KP.difference_exists_d hNKP δ η
  obtain_dep ⟨B_tail, R_tail, hColT⟩ := lcoll_on_exists_l hNZF ω κ J_tail
  obtain_dep ⟨G_δ, hGδ, b_δ, hbδ, e_δ, hi_δ, he_δ, hv_δ, O_T, H_tail, hHtail, _, hClT, _, _,
      b_η, hbη, e_η, hv_η, he_η, hi_η, b_T, hbT, e_T, hv_T, he_T, hi_T,
      φ, φ_mem, _φ_inj, φ_surj, φ_grd, hAgree⟩ :=
    lcoll_factor_agree_l hNZ hω hSub hJtail hColη hColδ hColT hGη
  have hpGδ : G_δ p := (hAgree p hpδ).mpr hpGη
  have he₀Gδ : G_δ e₀ := (hAgree e₀ he₀δ).mpr he₀Gη
  have hv_δ₀ := check_map_change_l O_δ hNZF hGδ hbδ he₀Gδ e_δ hv_δ
  have hv_η₀ := check_map_change_l O_η hNZF hGη hbη he₀Gη e_η hv_η
  have hσNameδ := lcoll_nice_sub_name_l hNZF he₀δ hσNice
  have hσNameη : Name_d N B_η σ := hSubB.2.2.2.2 σ hσNameδ
  obtain ⟨S_δ, hSδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hσNameδ
  obtain ⟨S_η, hSη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) hσNameη
  have hStatδ : Oc_stationary_d (e_δ κ) S_δ :=
    fup_eval_stat_l hNZ O_δ hGδ (hv_δ₀ κ c_κ hcκ) hSδ hpGδ hForceδ
  have hExtT : Extensional _ :=
    extension_ext_l O_T (ZFC.models_zf_l (preserves_zfc_l O_δ hNZ hGδ)) hHtail
  have hMatch := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hσNice hSη hSδ
  have hStatEquiv := lcoll_tail_stationary_l hNZ hω hκ hColη hColδ O_η hGη hbη e_η hv_η
    hGδ hbδ e_δ hi_δ he_δ hv_δ O_T hHtail hClT hbη e_η hv_η hbT e_T hi_T he_T hv_T
    φ φ_mem φ_surj φ_grd hMatch
  exact fup_refute_neg_stat_l hNZ O_η hGη (hv_η₀ κ c_κ hcκ) hSη hqGη hForceNeg (hStatEquiv.mpr hStatδ)

/-- 若 `σ` 仅为下层 `B_δ` 的好子集名称且 `p ∈ B_δ` 在 `B_δ` 中力迫 `σ` 平稳，
    则同一个条件 `p` 在 `B_η` 中亦力迫 `σ` 平稳。 -/
theorem lcoll_force_stat_up_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ p : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hSub : M.MemberSubset δ η) (hOrdδ : M.IsOrdinal δ)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O_δ : Cond_order_d M B_δ R_δ B_δ)
    (O_η : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀)
    (he₀δ : M.mem e₀ B_δ)
    (hTopη : ∀ q, M.mem q B_η → Entry_d M q e₀ R_η)
    (hcκ : Check_d M e₀ κ c_κ)
    (hpδ : M.mem p B_δ) (hpne : p ≠ B_δ)
    (hσNice : Lcoll_nice_sub_d M e₀ κ B_δ σ)
    (hForce : Forces_d M B_δ R_δ B_δ (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_δ⟩ p) :
    Forces_d M B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρM := bp_env2 c_κ σ (fun _ => c_κ)
  have hSubB := lcoll_on_sub_l hKP hSub hColδ hColη
  have hcκName : Name_d M B_η c_κ :=
    hSubB.2.2.2.2 c_κ (check_name_l M (check_range_l M hZF) he₀δ hcκ)
  have hσName : Name_d M B_η σ :=
    hSubB.2.2.2.2 σ (lcoll_nice_sub_name_l hZF he₀δ hσNice)
  have hNames : ∀ t : Term 2, Name_d M B_η (t.eval ρM) := fun t => by
    cases t with
    | free _ => exact hcκName
    | bound i => match i with | ⟨0, _⟩ => exact hcκName | ⟨1, _⟩ => exact hσName
  have hReg := forces_regular_l O_η hZF φStat ρM hNames
  have hForce' : Forces_d M B_δ R_δ B_δ φStat ρM p :=
    (forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1 φStat hS
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_δ⟩ ρM
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) p).mp hForce
  apply Classical.byContradiction
  intro hNo
  have hNo' : ¬ Forces_d M B_η R_η B_η φStat ρM p := fun h =>
    hNo ((forces_env_l (B := B_η) (R := R_η) (z := B_η) hZFC.1 φStat hS ρM
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) p).mp h)
  have hpη : M.mem p B_η := hSubB.1 p hpδ
  have hpneη : p ≠ B_η := fun h => KP.mem_irrefl_d hKP B_η (h ▸ hpη)
  obtain_dep ⟨q, hqp, hqNeg⟩ := bp_forces_neg_witness_l hZFC hReg hpη hpneη hNo'
  let ρ : Env M 13 :=
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ |>.push δ |>.push η |>.push e₀ |>.push B_δ |>.push R_δ |>.push B_η |>.push R_η |>.push c_κ |>.push σ |>.push p |>.push q
  let φ : Formula 1 13 := .conj fup_p1_m (.conj fup_p2_m (.conj fup_p3_m fup_p4_m))
  have hφ : φ.FreeClosed := ⟨fup_p1_closed_l, fup_p2_closed_l, fup_p3_closed_l, fup_p4_m_freeClosed⟩
  have hPhi : Formula.satisfies ρ φ := by
    rw [show φ = .conj fup_p1_m (.conj fup_p2_m (.conj fup_p3_m fup_p4_m)) from rfl]
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
      fup_p1_sat_l hZFC ρ, fup_p2_sat_l hZFC ρ, fup_p3_sat_l hZFC ρ, fup_p4_sat_l hZFC ρ]
    exact ⟨⟨hω, hκ, hSub, hOrdδ⟩, ⟨hColδ, hColη, O_δ, O_η⟩,
      ⟨he₀, he₀δ, hTopη, hcκ⟩, ⟨hσNice, hpδ, hpne, hqp, hForce', hqNeg⟩⟩
  refine FirstOrderSemantics.countable_consequence_l φ .falsum hφ trivial ?_ hZFC ρ hPhi
  intro N hNZ enumN hEnumN ηN hPhiN
  rw [show φ = .conj fup_p1_m (.conj fup_p2_m (.conj fup_p3_m fup_p4_m)) from rfl,
    Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    fup_p1_sat_l hNZ ηN, fup_p2_sat_l hNZ ηN, fup_p3_sat_l hNZ ηN, fup_p4_sat_l hNZ ηN] at hPhiN
  obtain_dep ⟨⟨hωN, hκN, hSubN, hOrdδN⟩, ⟨hColδN, hColηN, O_δN, O_ηN⟩,
    ⟨he₀N, he₀δN, hTopηN, hcκN⟩, ⟨hσNiceN, hpδN, hpneN, hqpN, hForceδN, hForceNegN⟩⟩ := hPhiN
  exact fup_reflect_contradict_l hNZ enumN hEnumN hωN hκN hSubN hOrdδN hColδN hColηN O_δN O_ηN
    he₀N he₀δN hTopηN hcκN hσNiceN hpδN hpneN hqpN hForceδN hForceNegN

end ForceTransferUp

section ForceTransferDown

-- `lcoll_force_inter_down_l` 14 元参数编号：
-- `ω(13) κ(12) δ(11) η(10) e₀(9) B_δ(8) R_δ(7) B_η(6) R_η(5) c_κ(4) σ(3) τ(2) p(1) q(0)`

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fdown_p1_native_d / fdown_p1_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fdown_p1_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(v13) ∧ bp_hartogs_sat_l(v12, v13) ∧ v11 ⊆ v10 ∧ Formula.satisfies_isOrdinal_iff(v11)⟫

end

private theorem fdown_p1_closed_l : fdown_p1_m.FreeClosed := by
  dsimp only [fdown_p1_m]
  exact ⟨Formula.isOmega_freeClosed _ rfl, bp_hartogs_closed_l _ _ rfl rfl,
    bp_subset_closed rfl rfl, Formula.isOrdinal_freeClosed _ rfl⟩

private theorem fdown_p1_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 14) :
    Formula.satisfies ηK fdown_p1_m ↔
      K.IsOmega (ηK.bound 13) ∧
      K.IsHartogsNumber (kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ))))
        (ηK.bound 12) (ηK.bound 13) ∧
      K.MemberSubset (ηK.bound 11) (ηK.bound 10) ∧
      K.IsOrdinal (ηK.bound 11) := by
  rw [fdown_p1_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [Formula.satisfies_isOmega_iff]; rfl
  · exact bp_hartogs_sat_l hKZ ηK _ _
  · rw [Formula.satisfies_subset_iff]; rfl
  · rw [Formula.satisfies_isOrdinal_iff]; rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fdown_p2_native_d / fdown_p2_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fdown_p2_native_sat_l :=
  ⟪lcoll_on_sat_l(v13, v12, v11, v8, v7) ∧ lcoll_on_sat_l(v13, v12, v10, v6, v5) ∧
    cond_order_sat_l(v8, v7, v8) ∧ cond_order_sat_l(v6, v5, v6)⟫

end

private theorem fdown_p2_closed_l : fdown_p2_m.FreeClosed := by
  dsimp only [fdown_p2_m]
  exact ⟨lcoll_on_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    lcoll_on_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    cond_order_m_freeClosed _ _ _ rfl rfl rfl,
    cond_order_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem fdown_p2_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 14) :
    Formula.satisfies ηK fdown_p2_m ↔
      let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
      Lcoll_on_d IK (ηK.bound 13) (ηK.bound 12) (ηK.bound 11) (ηK.bound 8) (ηK.bound 7) ∧
      Lcoll_on_d IK (ηK.bound 13) (ηK.bound 12) (ηK.bound 10) (ηK.bound 6) (ηK.bound 5) ∧
      Cond_order_d K (ηK.bound 8) (ηK.bound 7) (ηK.bound 8) ∧
      Cond_order_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) := by
  let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
  rw [fdown_p2_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact lcoll_on_sat_l hKZ.1 IK ηK _ _ _ _ _
  · exact lcoll_on_sat_l hKZ.1 IK ηK _ _ _ _ _
  · rw [cond_order_sat_l hKZ.1]; rfl
  · rw [cond_order_sat_l hKZ.1]; rfl

private theorem bp_eval_bound_ten_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 10) = Definitional.Term.eval ρ (.bound 9) := rfl

private theorem bp_eval_bound_six_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 6)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 6) = Definitional.Term.eval ρ (.bound 5) := rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate fdown_p3_native_d / fdown_p3_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13) bound in K using hKZ, hKZ.1, (ZFC.models_zf_l hKZ), (ZF.modelsKP (ZFC.models_zf_l hKZ)), (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hKZ))) satisfies fdown_p3_native_sat_l :=
  ⟪(∀ x14, ¬ x14 ∈ v9) ∧ v9 ∈ v8 ∧ (∀ x15 ∈ v6, entry_sat_l(x15, v9, v5)) ∧ check_sat_l(v9, v12, v4)⟫

end

private theorem fdown_p3_closed_l : fdown_p3_m.FreeClosed := by
  dsimp only [fdown_p3_m]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨rfl, rfl⟩, entry_m_freeClosed _ _ _ rfl rfl rfl⟩,
    check_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem fdown_p3_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 14) :
    Formula.satisfies ηK fdown_p3_m ↔
      (∀ x, ¬ K.mem x (ηK.bound 9)) ∧
      K.mem (ηK.bound 9) (ηK.bound 8) ∧
      (∀ x, K.mem x (ηK.bound 6) → Entry_d K x (ηK.bound 9) (ηK.bound 5)) ∧
      Check_d K (ηK.bound 9) (ηK.bound 12) (ηK.bound 4) := by
  rw [fdown_p3_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest]
    rfl
  · rw [Formula.satisfies_mem_iff]; rfl
  · simp only [Formula.satisfies_forallMem_iff, entry_sat_l K hKZ.1, Definitional.Term.eval_newest]
    rfl
  · rw [check_sat_l K hKZ.1]; rfl

section
variable {M : Structure.{u}}

private set_predicate fdown_p4_native_d / fdown_p4_m (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13) bound in M satisfies fdown_p4_shape_l :=
  ⟪lcoll_nice_sub_sat_l(p9, p12, p8, p3) ∧ lcoll_nice_sub_sat_l(p9, p12, p8, p2) ∧ p1 ∈ p8 ∧ below_sat_l(p8,
    p7, p8, p0, p1) ∧ force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_m_freeClosed _ _ _ rfl rfl rfl⟩]
    (consₛ(p4, consₛ(p3, constₛ(1, p2))), p6, p5, p6, p1, p4) ∧ force_closed_read_l[⟨(.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3) : Formula 1 3), ns_inter_stat_m_freeClosed _ _ _ rfl rfl rfl⟩] (consₛ(p4, consₛ(p3, constₛ(1, p2))), p8,
    p7, p8, p0, p4)⟫

end

private theorem fdown_p4_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 14) :
    Formula.satisfies ηK fdown_p4_m ↔
      let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
      let eEnv := bp_env3 (ηK.bound 4) (ηK.bound 3) (ηK.bound 2) (fun _ => ηK.bound 4)
      Lcoll_nice_sub_d K (ηK.bound 9) (ηK.bound 12) (ηK.bound 8) (ηK.bound 3) ∧
      Lcoll_nice_sub_d K (ηK.bound 9) (ηK.bound 12) (ηK.bound 8) (ηK.bound 2) ∧
      K.mem (ηK.bound 1) (ηK.bound 8) ∧
      Below_d K (ηK.bound 8) (ηK.bound 7) (ηK.bound 8) (ηK.bound 0) (ηK.bound 1) ∧
      Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) φInter eEnv (ηK.bound 1) ∧
      Forces_d K (ηK.bound 8) (ηK.bound 7) (ηK.bound 8) (.neg φInter) eEnv (ηK.bound 0) := by
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let eEnv := bp_env3 (ηK.bound 4) (ηK.bound 3) (ηK.bound 2) (fun _ => ηK.bound 4)
  rw [fdown_p4_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · rw [lcoll_nice_sub_sat_l hKZ.1]; rfl
  · rw [lcoll_nice_sub_sat_l hKZ.1]; rfl
  · rw [Formula.satisfies_mem_iff]; rfl
  · rw [below_sat_l K hKZ.1]; rfl
  · rw [force_at_sat_l]
    exact forces_env_l hKZ.1 φInter hI _ eEnv (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) _
  · rw [force_at_sat_l]
    exact forces_env_l hKZ.1 (.neg φInter) hI _ eEnv (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) _

private theorem fdown_eval_inter_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ σ τ p : N.Domain} {G_η : N.Domain → Prop}
    (O_η : Cond_order_d N B_η R_η B_η) (hGη : Generic_d N B_η R_η B_η G_η)
    {κ_E S_η T_η : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G_η).Domain}
    (hcκV : Qval_d N B_η R_η B_η G_η c_κ κ_E)
    (hSV : Qval_d N B_η R_η B_η G_η σ S_η) (hTV : Qval_d N B_η R_η B_η G_η τ T_η)
    (hpG : G_η p)
    (hF : Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      (bp_env3 c_κ σ τ (fun _ => c_κ)) p) :
    let E := extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G_η
    ∃ Z, Oc_stationary_d κ_E Z ∧ E.MemberSubset Z S_η ∧ E.MemberSubset Z T_η := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_η R_η B_η G_η
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρM : Env N 3 := bp_env3 c_κ σ τ (fun _ => c_κ)
  let ηE : Env E 3 := bp_env3 κ_E S_η T_η (fun _ => κ_E)
  have hEnv : Env_val_d hNZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hcκV
    | bound i => match i with | ⟨0, _⟩ => exact hcκV | ⟨1, _⟩ => exact hSV | ⟨2, _⟩ => exact hTV
  exact (ns_inter_stat_sat_l ηE (.bound 0) (.bound 1) (.bound 2)).mp
    ((forcing_truth_l O_η hNZF hGη φInter hI ρM ηE hEnv).mp ⟨p, hpG, hF⟩)

private theorem fdown_refute_neg_inter_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_δ R_δ c_κ σ τ q : N.Domain} {G_δ : N.Domain → Prop}
    (O_δ : Cond_order_d N B_δ R_δ B_δ) (hGδ : Generic_d N B_δ R_δ B_δ G_δ)
    {κ_E S_δ T_δ Z_δ : (extension_l N (ZFC.models_zf_l hNZ) B_δ R_δ B_δ G_δ).Domain}
    (hcκV : Qval_d N B_δ R_δ B_δ G_δ c_κ κ_E)
    (hSV : Qval_d N B_δ R_δ B_δ G_δ σ S_δ) (hTV : Qval_d N B_δ R_δ B_δ G_δ τ T_δ)
    (hqG : G_δ q)
    (hF : Forces_d N B_δ R_δ B_δ (.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3))
      (bp_env3 c_κ σ τ (fun _ => c_κ)) q)
    (hZstat : Oc_stationary_d κ_E Z_δ)
    (hZS : (extension_l N (ZFC.models_zf_l hNZ) B_δ R_δ B_δ G_δ).MemberSubset Z_δ S_δ)
    (hZT : (extension_l N (ZFC.models_zf_l hNZ) B_δ R_δ B_δ G_δ).MemberSubset Z_δ T_δ) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_δ R_δ B_δ G_δ
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρM : Env N 3 := bp_env3 c_κ σ τ (fun _ => c_κ)
  let ηE : Env E 3 := bp_env3 κ_E S_δ T_δ (fun _ => κ_E)
  have hEnv : Env_val_d hNZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hcκV
    | bound i => match i with | ⟨0, _⟩ => exact hcκV | ⟨1, _⟩ => exact hSV | ⟨2, _⟩ => exact hTV
  have hSatNeg := (forcing_truth_l O_δ hNZF hGδ (.neg φInter) hI ρM ηE hEnv).mp ⟨q, hqG, hF⟩
  rw [Formula.satisfies_neg_iff] at hSatNeg
  exact hSatNeg ((ns_inter_stat_sat_l ηE (.bound 0) (.bound 1) (.bound 2)).mpr ⟨Z_δ, hZstat, hZS, hZT⟩)

private theorem fdown_reflect_contradict_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ τ p q : N.Domain}
    (hω : N.IsOmega ω)
    (hκ : N.IsHartogsNumber (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) κ ω)
    (hSub : N.MemberSubset δ η) (_hOrdδ : N.IsOrdinal δ)
    (hColδ : Lcoll_on_d (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) ω κ δ B_δ R_δ)
    (hColη : Lcoll_on_d (kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))) ω κ η B_η R_η)
    (O_δ : Cond_order_d N B_δ R_δ B_δ) (O_η : Cond_order_d N B_η R_η B_η)
    (_he₀ : ∀ x, ¬ N.mem x e₀) (he₀δ : N.mem e₀ B_δ)
    (hTopη : ∀ x, N.mem x B_η → Entry_d N x e₀ R_η)
    (hcκ : Check_d N e₀ κ c_κ)
    (hσNice : Lcoll_nice_sub_d N e₀ κ B_δ σ) (hτNice : Lcoll_nice_sub_d N e₀ κ B_δ τ)
    (hpδ : N.mem p B_δ)
    (hqp : Below_d N B_δ R_δ B_δ q p)
    (hForceη : Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      (bp_env3 c_κ σ τ (fun _ => c_κ)) p)
    (hForceNeg : Forces_d N B_δ R_δ B_δ (.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3))
      (bp_env3 c_κ σ τ (fun _ => c_κ)) q) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let hNKP := ZF.modelsKP hNZF
  have hSubB := lcoll_on_sub_l hNKP hSub hColδ hColη
  have hqη : N.mem q B_η := hSubB.1 q hqp.1
  have hqneη : q ≠ B_η := fun h => KP.mem_irrefl_d hNKP B_η (h ▸ hqη)
  obtain_dep ⟨G_η, hGη, hqGη, _, _, _⟩ := countable_extension_l hNZ O_η enumN hEnumN hqη hqneη
  have hqpη : Below_d N B_η R_η B_η q p := hSubB.2.2.1 p q hqp
  have hpη : N.mem p B_η := hSubB.1 p hpδ
  have hpGη : G_η p := hGη.upward q p hqGη hpη hqpη.2.2
  have he₀η : N.mem e₀ B_η := hSubB.1 e₀ he₀δ
  have he₀Gη : G_η e₀ := hGη.upward p e₀ hpGη he₀η (hTopη p hpη)
  obtain_dep ⟨J_tail, hJtail⟩ := KP.difference_exists_d hNKP δ η
  obtain_dep ⟨B_tail, R_tail, hColT⟩ := lcoll_on_exists_l hNZF ω κ J_tail
  obtain_dep ⟨G_δ, hGδ, b_δ, hbδ, e_δ, hi_δ, he_δ, hv_δ, O_T, H_tail, hHtail, _, hClT, _, _,
      b_η, hbη, e_η, hv_η, he_η, hi_η, b_T, hbT, e_T, hv_T, he_T, hi_T,
      φ, φ_mem, _φ_inj, φ_surj, φ_grd, hAgree⟩ :=
    lcoll_factor_agree_l hNZ hω hSub hJtail hColη hColδ hColT hGη
  have hqGδ : G_δ q := (hAgree q hqp.1).mpr hqGη
  have he₀Gδ : G_δ e₀ := (hAgree e₀ he₀δ).mpr he₀Gη
  have hv_δ₀ := check_map_change_l O_δ hNZF hGδ hbδ he₀Gδ e_δ hv_δ
  have hv_η₀ := check_map_change_l O_η hNZF hGη hbη he₀Gη e_η hv_η
  have hσNameδ := lcoll_nice_sub_name_l hNZF he₀δ hσNice
  have hτNameδ := lcoll_nice_sub_name_l hNZF he₀δ hτNice
  have hσNameη : Name_d N B_η σ := hSubB.2.2.2.2 σ hσNameδ
  have hτNameη : Name_d N B_η τ := hSubB.2.2.2.2 τ hτNameδ
  obtain ⟨S_δ, hSδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hσNameδ
  obtain ⟨T_δ, hTδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hτNameδ
  obtain ⟨S_η, hSη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) hσNameη
  obtain ⟨T_η, hTη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) hτNameη
  obtain_dep ⟨Z_η, hZstat, hZS, hZT⟩ :=
    fdown_eval_inter_l hNZ O_η hGη (hv_η₀ κ c_κ hcκ) hSη hTη hpGη hForceη
  have hEηZF := preserves_zf_l O_η hNZF hGη
  have hEδZF := preserves_zf_l O_δ hNZF hGδ
  have hExtT := extension_ext_l O_T (ZFC.models_zf_l (preserves_zfc_l O_δ hNZ hGδ)) hHtail
  obtain ⟨W_η, hWη⟩ := KP.intersection_exists_d (ZF.modelsKP hEηZF) S_η T_η
  obtain ⟨W_δ, hWδ⟩ := KP.intersection_exists_d (ZF.modelsKP hEδZF) S_δ T_δ
  have hσNiceη := bp_lcoll_nice_sub_mono_l hNKP hSubB.1 hσNice
  have hSηSub := (lcoll_nice_sub_val_l O_η hNZF hGη e_η hi_η he_η hv_η₀ hσNiceη hSη).1
  have hWηStat : Oc_stationary_d (e_η κ) W_η := by
    refine ⟨fun x hx => hSηSub x ((hWη x).mp hx).1, fun C hC => ?_⟩
    obtain_dep ⟨x, hxZ, hxC⟩ := hZstat.2 C hC
    exact ⟨x, (hWη x).mpr ⟨hZS x hxZ, hZT x hxZ⟩, hxC⟩
  have hMatchS := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hσNice hSη hSδ
  have hMatchT := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hτNice hTη hTδ
  have hMatchW : φ W_η = e_T W_δ := by
    apply hExtT.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨y₀, rfl⟩ := φ_surj y
      have hy₀ := (hWη y₀).mp ((φ_mem y₀ W_η).mpr hy)
      have hyS : (extension_l _ hEδZF (e_δ B_tail) (e_δ R_tail) (e_δ B_tail) H_tail).mem (φ y₀) (e_T S_δ) :=
        hMatchS ▸ (φ_mem y₀ S_η).mp hy₀.1
      obtain_dep ⟨x, hxS, hxe⟩ := (he_T S_δ (φ y₀)).mp hyS
      have hyT : (extension_l _ hEδZF (e_δ B_tail) (e_δ R_tail) (e_δ B_tail) H_tail).mem (e_T x) (e_T T_δ) :=
        hxe.symm ▸ (hMatchT ▸ (φ_mem y₀ T_η).mp hy₀.2)
      have hxT : (extension_l N hNZF B_δ R_δ B_δ G_δ).mem x T_δ := by
        obtain_dep ⟨x', hx', hxe'⟩ := (he_T T_δ (e_T x)).mp hyT
        exact hi_T hxe' ▸ hx'
      exact (he_T W_δ (φ y₀)).mpr ⟨x, (hWδ x).mpr ⟨hxS, hxT⟩, hxe⟩
    · intro hy
      obtain ⟨x, hxW, rfl⟩ := (he_T W_δ y).mp hy
      have hx := (hWδ x).mp hxW
      obtain ⟨y₀, hy₀⟩ := φ_surj (e_T x)
      have hS := (φ_mem y₀ S_η).mpr (hy₀.symm ▸ hMatchS ▸ (he_T S_δ (e_T x)).mpr ⟨x, hx.1, rfl⟩)
      have hT := (φ_mem y₀ T_η).mpr (hy₀.symm ▸ hMatchT ▸ (he_T T_δ (e_T x)).mpr ⟨x, hx.2, rfl⟩)
      exact hy₀.symm ▸ (φ_mem y₀ W_η).mp ((hWη y₀).mpr ⟨hS, hT⟩)
  have hStatEquiv := lcoll_tail_stationary_l hNZ hω hκ hColη hColδ O_η hGη hbη e_η hv_η
    hGδ hbδ e_δ hi_δ he_δ hv_δ O_T hHtail hClT hbη e_η hv_η hbT e_T hi_T he_T hv_T
    φ φ_mem φ_surj φ_grd hMatchW
  have hWδStat : Oc_stationary_d (e_δ κ) W_δ := hStatEquiv.mp hWηStat
  have hWδSubS : (extension_l N hNZF B_δ R_δ B_δ G_δ).MemberSubset W_δ S_δ :=
    fun x hx => ((hWδ x).mp hx).1
  have hWδSubT : (extension_l N hNZF B_δ R_δ B_δ G_δ).MemberSubset W_δ T_δ :=
    fun x hx => ((hWδ x).mp hx).2
  exact fdown_refute_neg_inter_l hNZ O_δ hGδ (hv_δ₀ κ c_κ hcκ) hSδ hTδ hqGδ hForceNeg
    hWδStat hWδSubS hWδSubT

/-- 若 `σ, τ` 均为下层 `B_δ` 的好子集名称且 `p ∈ B_δ` 在上层 `B_η` 中力迫 `σ ∩ τ` 含平稳子集，
    则同一个条件 `p` 在 `B_δ` 中亦力迫 `σ ∩ τ` 含平稳子集。 -/
theorem lcoll_force_inter_down_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ τ p : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hSub : M.MemberSubset δ η) (hOrdδ : M.IsOrdinal δ)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O_δ : Cond_order_d M B_δ R_δ B_δ)
    (O_η : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀)
    (he₀δ : M.mem e₀ B_δ)
    (hTopη : ∀ q, M.mem q B_η → Entry_d M q e₀ R_η)
    (hcκ : Check_d M e₀ κ c_κ)
    (hpδ : M.mem p B_δ) (hpne : p ≠ B_δ)
    (hσNice : Lcoll_nice_sub_d M e₀ κ B_δ σ) (hτNice : Lcoll_nice_sub_d M e₀ κ B_δ τ)
    (hForce : Forces_d M B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ p) :
    Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_δ⟩ p := by
  let hZF := ZFC.models_zf_l hZFC
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρM := bp_env3 c_κ σ τ (fun _ => c_κ)
  have hcκName : Name_d M B_δ c_κ := check_name_l M (check_range_l M hZF) he₀δ hcκ
  have hσName : Name_d M B_δ σ := lcoll_nice_sub_name_l hZF he₀δ hσNice
  have hτName : Name_d M B_δ τ := lcoll_nice_sub_name_l hZF he₀δ hτNice
  have hNames : ∀ t : Term 3, Name_d M B_δ (t.eval ρM) := fun t => by
    cases t with
    | free _ => exact hcκName
    | bound i => match i with | ⟨0, _⟩ => exact hcκName | ⟨1, _⟩ => exact hσName | ⟨2, _⟩ => exact hτName
  have hReg := forces_regular_l O_δ hZF φInter ρM hNames
  have hForce' : Forces_d M B_η R_η B_η φInter ρM p :=
    (forces_env_l (B := B_η) (R := R_η) (z := B_η) hZFC.1 φInter hI
      ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ ρM
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) p).mp hForce
  apply Classical.byContradiction
  intro hNo
  have hNo' : ¬ Forces_d M B_δ R_δ B_δ φInter ρM p := fun h =>
    hNo ((forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1 φInter hI ρM
      ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_δ⟩
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) p).mp h)
  obtain_dep ⟨q, hqp, hqNeg⟩ := bp_forces_neg_witness_l hZFC hReg hpδ hpne hNo'
  let ρ : Env M 14 :=
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ |>.push δ |>.push η |>.push e₀ |>.push B_δ |>.push R_δ |>.push B_η |>.push R_η |>.push c_κ |>.push σ |>.push τ |>.push p |>.push q
  let φ : Formula 1 14 := .conj fdown_p1_m (.conj fdown_p2_m (.conj fdown_p3_m fdown_p4_m))
  have hφ : φ.FreeClosed := ⟨fdown_p1_closed_l, fdown_p2_closed_l, fdown_p3_closed_l, fdown_p4_m_freeClosed⟩
  have hPhi : Formula.satisfies ρ φ := by
    rw [show φ = .conj fdown_p1_m (.conj fdown_p2_m (.conj fdown_p3_m fdown_p4_m)) from rfl]
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
      fdown_p1_sat_l hZFC ρ, fdown_p2_sat_l hZFC ρ, fdown_p3_sat_l hZFC ρ, fdown_p4_sat_l hZFC ρ]
    exact ⟨⟨hω, hκ, hSub, hOrdδ⟩, ⟨hColδ, hColη, O_δ, O_η⟩,
      ⟨he₀, he₀δ, hTopη, hcκ⟩, ⟨hσNice, hτNice, hpδ, hqp, hForce', hqNeg⟩⟩
  refine FirstOrderSemantics.countable_consequence_l φ .falsum hφ trivial ?_ hZFC ρ hPhi
  intro N hNZ enumN hEnumN ηN hPhiN
  rw [show φ = .conj fdown_p1_m (.conj fdown_p2_m (.conj fdown_p3_m fdown_p4_m)) from rfl,
    Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    fdown_p1_sat_l hNZ ηN, fdown_p2_sat_l hNZ ηN, fdown_p3_sat_l hNZ ηN, fdown_p4_sat_l hNZ ηN] at hPhiN
  obtain_dep ⟨⟨hωN, hκN, hSubN, hOrdδN⟩, ⟨hColδN, hColηN, O_δN, O_ηN⟩,
    ⟨he₀N, he₀δN, hTopηN, hcκN⟩, ⟨hσNiceN, hτNiceN, hpδN, hqpN, hForceηN, hForceNegN⟩⟩ := hPhiN
  exact fdown_reflect_contradict_l hNZ enumN hEnumN hωN hκN hSubN hOrdδN hColδN hColηN O_δN O_ηN
    he₀N he₀δN hTopηN hcκN hσNiceN hτNiceN hpδN hqpN hForceηN hForceNegN

end ForceTransferDown

section PredenseAtClosedInacc

private noncomputable def bp_dense_hit_s : UnarySchema 6 where
  code := closedₛ[by
    have hI : (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3).FreeClosed :=
      ns_inter_stat_closed_l _ _ _ rfl rfl rfl
    have he : ∀ i, (bp_term3 (.bound 7 : Term 9) (.bound 8) .newest i).freeSupport = [] :=
      bp_term3_closed_l rfl rfl rfl
    exact ⟨⟨rfl, rfl⟩,
      Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
      force_at_closed_l _ _ _ _ _ _ hI he rfl rfl rfl rfl⟩] (
    let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
    let eInter : Fin 3 → Term 9 := bp_term3 (.bound 7) (.bound 8) .newest
    .existsE (.existsE
      (.conj (.mem (.bound 1) (.bound 3))
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4))
        (force_at_m φInter eInter (.bound 5) (.bound 6) (.bound 5) (.bound 2))))))

private theorem bp_dense_hit_sat_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {δ F_n B_δ R_δ c_κ σ r : M.Domain} :
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
    let ρ : Env M 6 := (⟨fun i => match i.1 with
      | 0 => δ | 1 => F_n | 2 => B_δ | 3 => R_δ | 4 => c_κ | _ => σ, fun _ => B_δ⟩)
    bp_dense_hit_s.denote ρ r ↔
      ∃ β τ, M.mem β δ ∧ M.PairMember I β τ F_n ∧
        Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
          (bp_env3 c_κ σ τ (fun _ => c_κ)) r := by
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  simp only [schema_eval, bp_dense_hit_s, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
    force_at_sat_l, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
    Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push]
  refine exists_congr fun β => exists_congr fun τ =>
    and_congr (by rfl) (and_congr (by rfl) ?_)
  exact forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1 φInter hI _
    (bp_env3 c_κ σ τ (fun _ => c_κ)) (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) r

private theorem bp_pull_stat_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B_δ R_δ e₀ κ c_κ σ : M.Domain} {G_δ : M.Domain → Prop}
    (O_δ : Cond_order_d M B_δ R_δ B_δ) (hGδ : Generic_d M B_δ R_δ B_δ G_δ)
    (e_δ : M.Domain → (extension_l M hZF B_δ R_δ B_δ G_δ).Domain)
    (hv_δ : ∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a))
    (hcκ : Check_d M e₀ κ c_κ)
    {S' : (extension_l M hZF B_δ R_δ B_δ G_δ).Domain}
    (hσV : Qval_d M B_δ R_δ B_δ G_δ σ S') (hStat : Oc_stationary_d (e_δ κ) S') :
    ∃ p, G_δ p ∧ Forces_d M B_δ R_δ B_δ (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      (bp_env2 c_κ σ (fun _ => c_κ)) p := by
  let E := extension_l M hZF B_δ R_δ B_δ G_δ
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρM : Env M 2 := bp_env2 c_κ σ (fun _ => c_κ)
  let ηE : Env E 2 := bp_env2 (e_δ κ) S' (fun _ => e_δ κ)
  have hEnv : Env_val_d hZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hv_δ κ c_κ hcκ
    | bound i => match i with | ⟨0, _⟩ => exact hv_δ κ c_κ hcκ | ⟨1, _⟩ => exact hσV
  have hSat : Formula.satisfies ηE φStat := (oc_stationary_sat_l ηE (.bound 0) (.bound 1)).mpr hStat
  exact (forcing_truth_l O_δ hZF hGδ φStat hS ρM ηE hEnv).mpr hSat

private theorem bp_pull_inter_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B_δ R_δ e₀ κ c_κ σ τ r : M.Domain} {G_δ : M.Domain → Prop}
    (O_δ : Cond_order_d M B_δ R_δ B_δ) (hGδ : Generic_d M B_δ R_δ B_δ G_δ)
    (e_δ : M.Domain → (extension_l M hZF B_δ R_δ B_δ G_δ).Domain)
    (hv_δ : ∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a))
    (hcκ : Check_d M e₀ κ c_κ)
    {S' B_mem : (extension_l M hZF B_δ R_δ B_δ G_δ).Domain}
    (hσV : Qval_d M B_δ R_δ B_δ G_δ σ S') (hτV : Qval_d M B_δ R_δ B_δ G_δ τ B_mem)
    (hrG : G_δ r)
    (hF : Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      (bp_env3 c_κ σ τ (fun _ => c_κ)) r) :
    let E := extension_l M hZF B_δ R_δ B_δ G_δ
    ∃ Z, Oc_stationary_d (e_δ κ) Z ∧ E.MemberSubset Z S' ∧ E.MemberSubset Z B_mem := by
  let E := extension_l M hZF B_δ R_δ B_δ G_δ
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρM : Env M 3 := bp_env3 c_κ σ τ (fun _ => c_κ)
  let ηE : Env E 3 := bp_env3 (e_δ κ) S' B_mem (fun _ => e_δ κ)
  have hEnv : Env_val_d hZF ρM ηE := fun t => by
    cases t with
    | free _ => exact hv_δ κ c_κ hcκ
    | bound i => match i with | ⟨0, _⟩ => exact hv_δ κ c_κ hcκ | ⟨1, _⟩ => exact hσV | ⟨2, _⟩ => exact hτV
  exact (ns_inter_stat_sat_l ηE (.bound 0) (.bound 1) (.bound 2)).mp
    ((forcing_truth_l O_δ hZF hGδ φInter hI ρM ηE hEnv).mp ⟨r, hrG, hF⟩)

/-- 在对阵列闭包函数 `F_arr` 与第二类预稠密预算函数 `F₂` 同时封闭的不可达基数 `δ ∈ η` 处，
    任何 `B_δ`-泛型扩张中由 `lcoll_factor_nice_family_l` 截出的行名称 `A_{n,δ}` 均为
    `NS_{e_δ(κ)}⁺` 预稠密族。 -/
theorem ns_predense_at_closed_inacc_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ η V_η B_η R_η V_δ B_δ R_δ e₀ T_arr F_arr F₂ c_κ : M.Domain}
    (hω : M.IsOmega ω) (hωδ : M.mem ω δ) (_hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκδ : M.mem κ δ) (_hκη : M.mem κ η)
    (hδη : M.mem δ η)
    (hRegδ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hStrδ : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (_hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (_hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hVδ : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ V_δ)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (O_η : Cond_order_d M B_η R_η B_η) (O_δ : Cond_order_d M B_δ R_δ B_δ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀δ : M.mem e₀ B_δ)
    (hTopη : ∀ p, M.mem p B_η → Entry_d M p e₀ R_η)
    (hcκ : Check_d M e₀ κ c_κ)
    (_hArr : Ns_nice_array_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω κ η V_η e₀ B_η R_η T_arr)
    (hF₀Fun : M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F_arr η η)
    (hF₀Spec : ∀ ξ y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ y F_arr →
      M.mem κ y ∧ M.mem ξ y ∧
      ∀ n F_n β τ, M.mem n ω →
        M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n F_n T_arr →
        M.mem β ξ →
        M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) β τ F_n →
        ∀ V_y B_y R_y,
          V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) y V_y →
          Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ y B_y R_y →
          M.mem τ V_y ∧ Lcoll_nice_sub_d M e₀ κ B_y τ ∧ Name_d M B_y τ)
    (hF₀Closed : ∀ ξ y, M.mem ξ δ →
      M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ y F_arr → M.mem y δ)
    (hF₂Fun : M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F₂ η η)
    (hF₂Spec : ∀ ξ y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ y F₂ →
      M.mem ξ y ∧ M.mem κ y ∧
      ∀ V_ξ B_ξ R_ξ n F_n p σ,
        V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ V_ξ →
        Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ ξ B_ξ R_ξ →
        M.mem n ω →
        M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n F_n T_arr →
        M.mem p B_ξ → M.mem σ V_ξ → Lcoll_nice_sub_d M e₀ κ B_ξ σ →
        Forces_d M B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
          ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p →
        ∃ q β τ B_y R_y,
          M.mem β y ∧
          M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) β τ F_n ∧
          Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ y B_y R_y ∧
          M.mem q B_y ∧ Below_d M B_η R_η B_η q p ∧
          Forces_d M B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
            ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q)
    (hF₂Closed : ∀ ξ y, M.mem ξ δ →
      M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ y F₂ → M.mem y δ)
    {n F_n : M.Domain}
    (hnω : M.mem n ω)
    (hnFn : M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n F_n T_arr) :
    let hZF := ZFC.models_zf_l hZFC
    ∃ A_n, Ns_nice_fam_name_d M e₀ δ F_n A_n ∧ Name_d M B_δ A_n ∧
      (∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_δ τ) ∧
      (∀ {G_δ : M.Domain → Prop}, Generic_d M B_δ R_δ B_δ G_δ → G_δ e₀ →
        let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
        ∀ (e_δ : M.Domain → E_δ.Domain), Function.Injective e_δ →
          (∀ a y, E_δ.mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y) →
          (∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a)) →
          ∀ A_val, Qval_d M B_δ R_δ B_δ G_δ A_n A_val → Ns_predense_fam_d (e_δ κ) A_val) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hOrdη := hRegη.isCardinal.1
  have hOrdδ := hRegδ.isCardinal.1
  have hLimδ := hRegδ.isLimitOrdinal
  have hSubδη : M.MemberSubset δ η := hOrdη.transitive.memberSubset hδη
  have hSubBδ := lcoll_on_sub_l hKP hSubδη hColδ hColη
  have hFnNiceδ : ∀ β τ, M.mem β δ → Entry_d M β τ F_n → Lcoll_nice_sub_d M e₀ κ B_δ τ := by
    intro β τ hβδ hβτ
    obtain_dep ⟨ξ, hξδ, hβξ⟩ := hLimδ.2.2 β hβδ
    obtain_dep ⟨y, _hyη, hy⟩ := hF₀Fun.2.2 ξ (hSubδη ξ hξδ)
    have hyδ := hF₀Closed ξ y hξδ hy
    obtain_dep ⟨_, _, hSpec⟩ := hF₀Spec ξ y hy
    obtain_dep ⟨V_y, hVy⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hyδ)
    obtain_dep ⟨B_y, R_y, hColy⟩ := lcoll_on_exists_l hZF ω κ y
    obtain_dep ⟨u, hKu, hu⟩ := hβτ
    have hβτ_pm : M.PairMember I β τ F_n := ⟨u, (bp_kpair_iff_l hZFC.1 I u β τ).mpr hKu, hu⟩
    obtain_dep ⟨_, hNice_y, _⟩ := hSpec n F_n β τ hnω hnFn hβξ hβτ_pm V_y B_y R_y hVy hColy
    exact bp_lcoll_nice_sub_mono_l hKP (lcoll_on_sub_l hKP (hOrdδ.transitive.memberSubset hyδ) hColy hColδ).1 hNice_y
  obtain_dep ⟨A_n, hFamδ, hNameδ, _⟩ :=
    lcoll_factor_nice_family_l hZFC hSubδη hColη hColδ he₀δ hFnNiceδ
  refine ⟨A_n, hFamδ, hNameδ, hFnNiceδ, fun {G_δ} hGδ he₀Gδ e_δ hi_δ he_δ hv_δ A_val hAval => ?_⟩
  let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
  refine ⟨fun B_mem hB => ?_, fun S' hSubS' hStatS' => ?_⟩
  · obtain_dep ⟨β, τ, hβδ, hβτ, hτVal⟩ :=
      (ns_nice_fam_name_val_l O_δ hZF hGδ he₀Gδ hFamδ hAval B_mem).mp hB
    exact (lcoll_nice_sub_val_l O_δ hZF hGδ e_δ hi_δ he_δ hv_δ (hFnNiceδ β τ hβδ hβτ) hτVal).1
  · obtain_dep ⟨σ, hσNice, hσVδ, hσVal⟩ :=
      lcoll_nice_sub_from_ext_l hZFC hω hωδ hκ hκδ hRegδ hStrδ hVδ hColδ O_δ he₀ he₀δ hGδ he₀Gδ he₀Gδ
        e_δ hi_δ he_δ hv_δ hSubS'
    have hσNameδ := lcoll_nice_sub_name_l hZF he₀δ hσNice
    have hcκNameδ := check_name_l M (check_range_l M hZF) he₀δ hcκ
    obtain_dep ⟨p, hpG, hpForce⟩ := bp_pull_stat_l hZF O_δ hGδ e_δ hv_δ hcκ hσVal hStatS'
    let ρD : Env M 6 := ⟨fun i => match i.1 with
      | 0 => δ | 1 => F_n | 2 => B_δ | 3 => R_δ | 4 => c_κ | _ => σ, fun _ => B_δ⟩
    obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF bp_dense_hit_s ρD B_δ
    have hDense : Dense_d M B_δ R_δ B_δ (fun r => M.mem r D) p := by
      intro q hqp
      let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
      have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
      let ρStatM : Env M 2 := bp_env2 c_κ σ (fun _ => c_κ)
      have hStatNames : ∀ t : Term 2, Name_d M B_δ (t.eval ρStatM) := fun t => by
        cases t with
        | free _ => exact hcκNameδ
        | bound i => match i with | ⟨0, _⟩ => exact hcκNameδ | ⟨1, _⟩ => exact hσNameδ
      have hpProp := hGδ.proper p hpG
      have hqForce : Forces_d M B_δ R_δ B_δ φStat ρStatM q :=
        (forces_regular_l O_δ hZF φStat ρStatM hStatNames).1 p q hpProp.1 hqp hpForce
      have hqForceFin : Forces_d M B_δ R_δ B_δ φStat ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_δ⟩ q :=
        (forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1 φStat hS ρStatM
          ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_δ⟩
          (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) q).mp hqForce
      obtain_dep ⟨ξ, hξδ, _hκξ, hDrop⟩ :=
        lcoll_nice_sub_drop_l hZFC hω hωδ hRegδ hStrδ hVδ hColδ hκδ hσVδ hσNice hqp.1
      obtain_dep ⟨y, _hyη, hy⟩ := hF₂Fun.2.2 ξ (hSubδη ξ hξδ)
      have hyδ := hF₂Closed ξ y hξδ hy
      obtain_dep ⟨_, _, hF₂y⟩ := hF₂Spec ξ y hy
      obtain ⟨V_ξ, hVξ⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξδ)
      obtain_dep ⟨B_ξ, R_ξ, hColξ⟩ := lcoll_on_exists_l hZF ω κ ξ
      obtain_dep ⟨hqBξ, hσVξ, hσNiceξ⟩ := hDrop V_ξ B_ξ R_ξ hVξ hColξ
      have hqForceη := lcoll_force_stat_up_l hZFC hω hκ hSubδη hOrdδ hColδ hColη O_δ O_η
        he₀ he₀δ hTopη hcκ hqp.1 hqp.2.1 hσNice hqForceFin
      obtain_dep ⟨r, β, τ, B_y, R_y, hβy, hβτ_pm, hColy, hrBy, hrqη, hrForceη⟩ :=
        hF₂y V_ξ B_ξ R_ξ n F_n q σ hVξ hColξ hnω hnFn hqBξ hσVξ hσNiceξ hqForceη
      have hSubBy := lcoll_on_sub_l hKP (hOrdδ.transitive.memberSubset hyδ) hColy hColδ
      have hrBδ : M.mem r B_δ := hSubBy.1 r hrBy
      have hrneδ : r ≠ B_δ := fun h => KP.mem_irrefl_d hKP B_δ (h ▸ hrBδ)
      have hrqδ : Below_d M B_δ R_δ B_δ r q :=
        ⟨hrBδ, hrneδ, (hSubBδ.2.1 r q).mpr ⟨hrBδ, hqp.1, hrqη.2.2⟩⟩
      have hβδ : M.mem β δ := hOrdδ.transitive y hyδ β hβy
      have hβτ_ent : Entry_d M β τ F_n := by
        obtain_dep ⟨u, hKu, hu⟩ := hβτ_pm
        exact ⟨u, (bp_kpair_iff_l hZFC.1 I u β τ).mp hKu, hu⟩
      have hτNiceδ : Lcoll_nice_sub_d M e₀ κ B_δ τ := hFnNiceδ β τ hβδ hβτ_ent
      have hrForceδ := lcoll_force_inter_down_l hZFC hω hκ hSubδη hOrdδ hColδ hColη O_δ O_η
        he₀ he₀δ hTopη hcκ hrBδ hrneδ hσNice hτNiceδ hrForceη
      have hrForce' : Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
          (bp_env3 c_κ σ τ (fun _ => c_κ)) r :=
        (forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1
          (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
          (ns_inter_stat_closed_l _ _ _ rfl rfl rfl)
          ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_δ⟩
          (bp_env3 c_κ σ τ (fun _ => c_κ))
          (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) r).mp hrForceδ
      exact ⟨r, hrqδ, (hD r).mpr ⟨hrBδ, (bp_dense_hit_sat_l hZFC).mpr ⟨β, τ, hβδ, hβτ_pm, hrForce'⟩⟩⟩
    obtain_dep ⟨r, hrG, hrD⟩ := hGδ.meets p hpG D hDense
    obtain_dep ⟨β, τ, hβδ, hβτ_pm, hrForce⟩ := (bp_dense_hit_sat_l hZFC).mp ((hD r).mp hrD).2
    have hβτ_ent : Entry_d M β τ F_n := by
      obtain_dep ⟨u, hKu, hu⟩ := hβτ_pm
      exact ⟨u, (bp_kpair_iff_l hZFC.1 I u β τ).mp hKu, hu⟩
    have hτNameδ := lcoll_nice_sub_name_l hZF he₀δ (hFnNiceδ β τ hβδ hβτ_ent)
    obtain ⟨B_mem, hτVal⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hτNameδ
    have hBmemIn : E_δ.mem B_mem A_val :=
      (ns_nice_fam_name_val_l O_δ hZF hGδ he₀Gδ hFamδ hAval B_mem).mpr ⟨β, τ, hβδ, hβτ_ent, hτVal⟩
    obtain_dep ⟨Z_E, hZstat, hZS, hZB⟩ :=
      bp_pull_inter_l hZF O_δ hGδ e_δ hv_δ hcκ hσVal hτVal hrG hrForce
    exact_pack ⟨B_mem, Z_E, hBmemIn, hZstat, hZS, hZB⟩

end PredenseAtClosedInacc

end YesMetaZFC.SetTheory.Pmax.Prep

