import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor
import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.Continuum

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

private noncomputable def bp_env2 {M : Structure.{u}} (a b : M.Domain) (f : Nat → M.Domain) : Env M 2 :=
  ⟨Fin.cases a (fun _ => b), f⟩

private noncomputable def bp_env3 {M : Structure.{u}} (a b c : M.Domain) (f : Nat → M.Domain) : Env M 3 :=
  ⟨Fin.cases a (Fin.cases b (fun _ => c)), f⟩

private theorem bp_forces_sp2_l {M : Structure.{u}} (hE : Extensional M)
    {B R z a b p : M.Domain} (φ : Formula 1 2) (hφ : φ.FreeClosed) {f g : Nat → M.Domain} :
    Forces_d M B R z φ ⟨Surface.sp_cons a (fun _ : Fin 1 => b), f⟩ p ↔
      Forces_d M B R z φ (bp_env2 a b g) p :=
  forces_env_l hE φ hφ _ _ (Fin.cases rfl (fun _ => rfl)) p

private theorem bp_forces_sp3_l {M : Structure.{u}} (hE : Extensional M)
    {B R z a b c p : M.Domain} (φ : Formula 1 3) (hφ : φ.FreeClosed) {f g : Nat → M.Domain} :
    Forces_d M B R z φ ⟨Surface.sp_cons a (Surface.sp_cons b (fun _ : Fin 1 => c)), f⟩ p ↔
      Forces_d M B R z φ (bp_env3 a b c g) p :=
  forces_env_l hE φ hφ _ _ (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) p

private theorem bp_env2_val_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z : M.Domain} {U : M.Domain → Prop}
    {a0 a1 : M.Domain} {b0 b1 : (extension_l M hZF B R z U).Domain}
    (h0 : Qval_d M B R z U a0 b0) (h1 : Qval_d M B R z U a1 b1) :
    Env_val_d (R := R) (z := z) (U := U) hZF (bp_env2 a0 a1 (fun _ => a0)) (bp_env2 b0 b1 (fun _ => b0)) := fun t => by
  cases t with
  | free _ => exact h0
  | bound i => exact Fin.cases h0 (fun _ => h1) i

private theorem bp_env3_val_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z : M.Domain} {U : M.Domain → Prop}
    {a0 a1 a2 : M.Domain} {b0 b1 b2 : (extension_l M hZF B R z U).Domain}
    (h0 : Qval_d M B R z U a0 b0) (h1 : Qval_d M B R z U a1 b1) (h2 : Qval_d M B R z U a2 b2) :
    Env_val_d (R := R) (z := z) (U := U) hZF
      (bp_env3 a0 a1 a2 (fun _ => a0)) (bp_env3 b0 b1 b2 (fun _ => b0)) := fun t => by
  cases t with
  | free _ => exact h0
  | bound i => exact Fin.cases h0 (Fin.cases h1 (fun _ => h2)) i

private theoremₛ bp_forces_neg_witness_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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

private theorem bp_stat_sat_of_forces_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B R c_κ σ p : N.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N B R B) (hG : Generic_d N B R B G)
    {κ_E σ_E : (extension_l N (ZFC.models_zf_l hNZ) B R B G).Domain}
    (hcκV : Qval_d N B R B G c_κ κ_E) (hσV : Qval_d N B R B G σ σ_E)
    (hpG : G p)
    (hF : Forces_d N B R B (oc_stationary_m (.bound 0) (.bound 1)) (bp_env2 c_κ σ (fun _ => c_κ)) p) :
    Oc_stationary_d κ_E σ_E :=
  (oc_stationary_sat_l (bp_env2 κ_E σ_E (fun _ => κ_E)) (.bound 0) (.bound 1)).mp
    ((forcing_truth_l O (ZFC.models_zf_l hNZ) hG _ (oc_stationary_m_freeClosed _ _ rfl rfl)
      (bp_env2 c_κ σ (fun _ => c_κ)) _ (bp_env2_val_l (ZFC.models_zf_l hNZ) hcκV hσV)).mp ⟨p, hpG, hF⟩)

private theorem bp_forces_of_stat_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R e₀ κ c_κ σ : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R B) (hG : Generic_d M B R B G)
    (e : M.Domain → (extension_l M hZF B R B G).Domain)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R B G s (e a))
    (hcκ : Check_d M e₀ κ c_κ)
    {S' : (extension_l M hZF B R B G).Domain}
    (hσV : Qval_d M B R B G σ S') (hStat : Oc_stationary_d (e κ) S') :
    ∃ p, G p ∧ Forces_d M B R B (oc_stationary_m (.bound 0) (.bound 1)) (bp_env2 c_κ σ (fun _ => c_κ)) p :=
  (forcing_truth_l O hZF hG _ (oc_stationary_m_freeClosed _ _ rfl rfl)
    (bp_env2 c_κ σ (fun _ => c_κ)) _ (bp_env2_val_l hZF (hv κ c_κ hcκ) hσV)).mpr
    ((oc_stationary_sat_l (bp_env2 (e κ) S' (fun _ => e κ)) (.bound 0) (.bound 1)).mpr hStat)

private theorem bp_refute_neg_stat_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B R c_κ σ q : N.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N B R B) (hG : Generic_d N B R B G)
    {κ_E σ_E : (extension_l N (ZFC.models_zf_l hNZ) B R B G).Domain}
    (hcκV : Qval_d N B R B G c_κ κ_E) (hσV : Qval_d N B R B G σ σ_E)
    (hqG : G q)
    (hF : Forces_d N B R B (.neg (oc_stationary_m (.bound 0) (.bound 1))) (bp_env2 c_κ σ (fun _ => c_κ)) q)
    (hStat : Oc_stationary_d κ_E σ_E) : False := by
  let φ : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hFree : (Definitional.Formula.neg φ).FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  have hSatNeg := (forcing_truth_l O (ZFC.models_zf_l hNZ) hG (.neg φ) hFree
    (bp_env2 c_κ σ (fun _ => c_κ)) _ (bp_env2_val_l (ZFC.models_zf_l hNZ) hcκV hσV)).mp ⟨q, hqG, hF⟩
  exact ((Formula.satisfies_neg_iff _ _).mp hSatNeg)
    ((oc_stationary_sat_l (bp_env2 κ_E σ_E (fun _ => κ_E)) (.bound 0) (.bound 1)).mpr hStat)

private theorem bp_inter_of_forces_l {N : Structure.{u}} (hZF : N.Models ZF)
    {B R c_κ σ τ p : N.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N B R B) (hG : Generic_d N B R B G)
    {κ_E S_E T_E : (extension_l N hZF B R B G).Domain}
    (hcκV : Qval_d N B R B G c_κ κ_E) (hSV : Qval_d N B R B G σ S_E) (hTV : Qval_d N B R B G τ T_E)
    (hpG : G p)
    (hF : Forces_d N B R B (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)) (bp_env3 c_κ σ τ (fun _ => c_κ)) p) :
    let E := extension_l N hZF B R B G
    ∃ Z, Oc_stationary_d κ_E Z ∧ E.MemberSubset Z S_E ∧ E.MemberSubset Z T_E :=
  (ns_inter_stat_sat_l (bp_env3 κ_E S_E T_E (fun _ => κ_E)) (.bound 0) (.bound 1) (.bound 2)).mp
    ((forcing_truth_l O hZF hG _ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl)
      (bp_env3 c_κ σ τ (fun _ => c_κ)) _ (bp_env3_val_l hZF hcκV hSV hTV)).mp ⟨p, hpG, hF⟩)

private theorem bp_refute_neg_inter_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B R c_κ σ τ q : N.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N B R B) (hG : Generic_d N B R B G)
    {κ_E S_E T_E Z_E : (extension_l N (ZFC.models_zf_l hNZ) B R B G).Domain}
    (hcκV : Qval_d N B R B G c_κ κ_E) (hSV : Qval_d N B R B G σ S_E) (hTV : Qval_d N B R B G τ T_E)
    (hqG : G q)
    (hF : Forces_d N B R B (.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)))
      (bp_env3 c_κ σ τ (fun _ => c_κ)) q)
    (hZstat : Oc_stationary_d κ_E Z_E)
    (hZS : (extension_l N (ZFC.models_zf_l hNZ) B R B G).MemberSubset Z_E S_E)
    (hZT : (extension_l N (ZFC.models_zf_l hNZ) B R B G).MemberSubset Z_E T_E) : False := by
  let φ : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hFree : (Definitional.Formula.neg φ).FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  have hSatNeg := (forcing_truth_l O (ZFC.models_zf_l hNZ) hG (.neg φ) hFree
    (bp_env3 c_κ σ τ (fun _ => c_κ)) _ (bp_env3_val_l (ZFC.models_zf_l hNZ) hcκV hSV hTV)).mp ⟨q, hqG, hF⟩
  exact ((Formula.satisfies_neg_iff _ _).mp hSatNeg)
    ((ns_inter_stat_sat_l (bp_env3 κ_E S_E T_E (fun _ => κ_E)) (.bound 0) (.bound 1) (.bound 2)).mpr
      ⟨Z_E, hZstat, hZS, hZT⟩)

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

private set_predicate Bp_fup_d / bp_fup_m
    (q p σ c_κ R_η B_η R_δ B_δ e₀ η δ κ ω) bound in M using I, hE :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ, ω) ∧ δ ⊆ η ∧ Formula.satisfies_isOrdinal_iff(δ) ∧
    lcoll_on_sat_l(ω, κ, δ, B_δ, R_δ) ∧ lcoll_on_sat_l(ω, κ, η, B_η, R_η) ∧
    cond_order_sat_l(B_δ, R_δ, B_δ) ∧ cond_order_sat_l(B_η, R_η, B_η) ∧
    (∀ x, ¬ x ∈ e₀) ∧ e₀ ∈ B_δ ∧ (∀ x ∈ B_η, entry_sat_l(x, e₀, R_η)) ∧ check_sat_l(e₀, κ, c_κ) ∧
    lcoll_nice_sub_sat_l(e₀, κ, B_δ, σ) ∧ p ∈ B_δ ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, B_δ) ∧
    below_sat_l(B_η, R_η, B_η, q, p) ∧
    force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(c_κ, constₛ(1, σ)), B_δ, R_δ, B_δ, p, c_κ) ∧
    force_closed_read_l[⟨(.neg (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(c_κ, constₛ(1, σ)), B_η, R_η, B_η, q, c_κ)⟫

private set_predicate Bp_fdown_d / bp_fdown_m
    (q p τ σ c_κ R_η B_η R_δ B_δ e₀ η δ κ ω) bound in M using I, hE :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ, ω) ∧ δ ⊆ η ∧ Formula.satisfies_isOrdinal_iff(δ) ∧
    lcoll_on_sat_l(ω, κ, δ, B_δ, R_δ) ∧ lcoll_on_sat_l(ω, κ, η, B_η, R_η) ∧
    cond_order_sat_l(B_δ, R_δ, B_δ) ∧ cond_order_sat_l(B_η, R_η, B_η) ∧
    (∀ x, ¬ x ∈ e₀) ∧ e₀ ∈ B_δ ∧ (∀ x ∈ B_η, entry_sat_l(x, e₀, R_η)) ∧ check_sat_l(e₀, κ, c_κ) ∧
    lcoll_nice_sub_sat_l(e₀, κ, B_δ, σ) ∧ lcoll_nice_sub_sat_l(e₀, κ, B_δ, τ) ∧
    p ∈ B_δ ∧ below_sat_l(B_δ, R_δ, B_δ, q, p) ∧
    force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
      (consₛ(c_κ, consₛ(σ, constₛ(1, τ))), B_η, R_η, B_η, p, c_κ) ∧
    force_closed_read_l[⟨(.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
      (consₛ(c_κ, consₛ(σ, constₛ(1, τ))), B_δ, R_δ, B_δ, q, c_κ)⟫

private set_predicate Bp_dense_hit_d / bp_dense_hit_m
    (r σ c_κ R_δ B_δ F_n δ) bound in M using I, hE :=
  ⟪∃ β τ, β ∈ δ ∧ Formula.satisfies_orderedPairMem_iff(β, τ, F_n) ∧
    force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
      (consₛ(c_κ, consₛ(σ, constₛ(1, τ))), B_δ, R_δ, B_δ, r, c_κ)⟫

end

end PredenseHelpers

section ForceTransferUp

private theorem fup_reflect_contradict_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ p q}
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
    (hForceδ : Forces_d N B_δ R_δ B_δ (oc_stationary_m (.bound 0) (.bound 1))
      (bp_env2 c_κ σ (fun _ => c_κ)) p)
    (hForceNeg : Forces_d N B_η R_η B_η (.neg (oc_stationary_m (.bound 0) (.bound 1)))
      (bp_env2 c_κ σ (fun _ => c_κ)) q) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let hNKP := ZF.modelsKP hNZF
  obtain_dep ⟨G_η, hGη, hqGη, _, _, _⟩ := countable_extension_l hNZ O_η enumN hEnumN hqp.1 hqp.2.1
  have hSubB := lcoll_on_sub_l hNKP hSub hColδ hColη
  have hpGη : G_η p := hGη.upward q p hqGη (hSubB.1 p hpδ) hqp.2.2
  have he₀η : N.mem e₀ B_η := hSubB.1 e₀ he₀δ
  have he₀Gη : G_η e₀ := hGη.upward q e₀ hqGη he₀η (hTopη q hqp.1)
  letₛ J_tail := ⟪z ∈ η | z ∉ δ⟫
  obtain_dep ⟨B_tail, R_tail, hColT⟩ := lcoll_on_exists_l hNZF ω κ J_tail
  obtain_dep ⟨G_δ, hGδ, b_δ, hbδ, e_δ, hi_δ, he_δ, hv_δ, O_T, H_tail, hHtail, _, hClT, _, _,
      b_η, hbη, e_η, hv_η, he_η, hi_η, b_T, hbT, e_T, hv_T, he_T, hi_T,
      φ, φ_mem, _φ_inj, φ_surj, φ_grd, hAgree⟩ :=
    lcoll_factor_agree_l hNZ hω hSub hJ_tail hColη hColδ hColT hGη
  have hpGδ : G_δ p := (hAgree p hpδ).mpr hpGη
  have he₀Gδ : G_δ e₀ := (hAgree e₀ he₀δ).mpr he₀Gη
  have hv_δ₀ := check_map_change_l O_δ hNZF hGδ hbδ he₀Gδ e_δ hv_δ
  have hv_η₀ := check_map_change_l O_η hNZF hGη hbη he₀Gη e_η hv_η
  have hσNameδ := lcoll_nice_sub_name_l hNZF he₀δ hσNice
  have hσNameη : Name_d N B_η σ := hSubB.2.2.2.2 σ hσNameδ
  obtain ⟨S_δ, hSδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hσNameδ
  obtain ⟨S_η, hSη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) hσNameη
  have hStatδ := bp_stat_sat_of_forces_l hNZ O_δ hGδ (hv_δ₀ κ c_κ hcκ) hSδ hpGδ hForceδ
  have hExtT := extension_ext_l O_T (ZFC.models_zf_l (preserves_zfc_l O_δ hNZ hGδ)) hHtail
  have hMatch := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hσNice hSη hSδ
  have hStatEquiv := lcoll_tail_stationary_l hNZ hω hκ hColη hColδ O_η hGη hbη e_η hv_η
    hGδ hbδ e_δ hi_δ he_δ hv_δ O_T hHtail hClT hbη e_η hv_η hbT e_T hi_T he_T hv_T
    φ φ_mem φ_surj φ_grd hMatch
  exact bp_refute_neg_stat_l hNZ O_η hGη (hv_η₀ κ c_κ hcκ) hSη hqGη hForceNeg (hStatEquiv.mpr hStatδ)

/-- 若 `σ` 仅为下层 `B_δ` 的好子集名称且 `p ∈ B_δ` 在 `B_δ` 中力迫 `σ` 平稳，
    则同一个条件 `p` 在 `B_η` 中亦力迫 `σ` 平稳。 -/
theoremₛ lcoll_force_stat_up_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hS : φStat.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρM := bp_env2 c_κ σ (fun _ => c_κ)
  have hSubB := lcoll_on_sub_l hKP hSub hColδ hColη
  have hcκName : Name_d M B_η c_κ := by balance [hSubB.2.2.2.2, check_name_l, check_range_l]
  have hσName : Name_d M B_η σ := by balance [hSubB.2.2.2.2, lcoll_nice_sub_name_l]
  have hNames : ∀ t : Term 2, Name_d M B_η (t.eval ρM) := fun t => by
    cases t with
    | free _ => exact hcκName
    | bound i => exact Fin.cases hcκName (fun _ => hσName) i
  have hReg := forces_regular_l O_η hZF φStat ρM hNames
  have hForce' : Forces_d M B_δ R_δ B_δ φStat ρM p :=
    (bp_forces_sp2_l hZFC.1 φStat hS).mp hForce
  apply Classical.byContradiction
  intro hNo
  have hNo' : ¬ Forces_d M B_η R_η B_η φStat ρM p := fun h =>
    hNo ((bp_forces_sp2_l hZFC.1 φStat hS).mpr h)
  have hpη := hSubB.1 p hpδ
  obtain_dep ⟨q, hqp, hqNeg⟩ := bp_forces_neg_witness_l hZFC hReg hpη (fun h => KP.mem_irrefl_d hKP B_η (h ▸ hpη)) hNo'
  let ρ : Env M 13 :=
    (((((((((((((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push κ).push δ).push η).push e₀).push B_δ).push R_δ).push B_η).push R_η).push c_κ).push σ).push p).push q
  have hSat : Formula.satisfies ρ bp_fup_m := by
    rw [bp_fup_sat_l I hZFC.1 ρ]
    exact ⟨hω, hκ, hSub, hOrdδ, hColδ, hColη, O_δ, O_η, he₀, he₀δ, hTopη, hcκ, hσNice, hpδ, hpne, hqp,
      (bp_forces_sp2_l hZFC.1 φStat hS).mpr hForce', (bp_forces_sp2_l hZFC.1 (.neg φStat) hS).mpr hqNeg⟩
  refine FirstOrderSemantics.countable_consequence_l bp_fup_m .falsum bp_fup_m_freeClosed trivial ?_ hZFC ρ hSat
  intro N hNZ enumN hEnumN ηN hPhiN
  let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))
  obtain_dep ⟨hωN, hκN, hSubN, hOrdδN, hColδN, hColηN, O_δN, O_ηN, he₀N, he₀δN, hTopηN, hcκN,
    hσNiceN, hpδN, hpneN, hqpN, hForceδN, hForceNegN⟩ := (bp_fup_sat_l IN hNZ.1 ηN).mp hPhiN
  exact fup_reflect_contradict_l hNZ enumN hEnumN hωN hκN hSubN hOrdδN hColδN hColηN
    O_δN O_ηN he₀N he₀δN hTopηN hcκN hσNiceN hpδN hpneN hqpN
    ((bp_forces_sp2_l hNZ.1 φStat hS).mp hForceδN)
    ((bp_forces_sp2_l hNZ.1 (.neg φStat) hS).mp hForceNegN)

end ForceTransferUp

section ForceTransferDown

private theorem fdown_reflect_contradict_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ δ η e₀ B_δ R_δ B_η R_η c_κ σ τ p q}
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
    (hpδ : N.mem p B_δ) (hqp : Below_d N B_δ R_δ B_δ q p)
    (hForceη : Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
      (bp_env3 c_κ σ τ (fun _ => c_κ)) p)
    (hForceNeg : Forces_d N B_δ R_δ B_δ (.neg (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)))
      (bp_env3 c_κ σ τ (fun _ => c_κ)) q) : False := by
  let hNZF := ZFC.models_zf_l hNZ
  let hNKP := ZF.modelsKP hNZF
  have hSubB := lcoll_on_sub_l hNKP hSub hColδ hColη
  have hqη := hSubB.1 q hqp.1
  obtain_dep ⟨G_η, hGη, hqGη, _, _, _⟩ := countable_extension_l hNZ O_η enumN hEnumN hqη
    (fun h => KP.mem_irrefl_d hNKP B_η (h ▸ hqη))
  have hpGη : G_η p := hGη.upward q p hqGη (hSubB.1 p hpδ) (hSubB.2.2.1 p q hqp).2.2
  have he₀η : N.mem e₀ B_η := hSubB.1 e₀ he₀δ
  have he₀Gη : G_η e₀ := hGη.upward q e₀ hqGη he₀η (hTopη q hqη)
  letₛ J_tail := ⟪z ∈ η | z ∉ δ⟫
  obtain_dep ⟨B_tail, R_tail, hColT⟩ := lcoll_on_exists_l hNZF ω κ J_tail
  obtain_dep ⟨G_δ, hGδ, b_δ, hbδ, e_δ, hi_δ, he_δ, hv_δ, O_T, H_tail, hHtail, _, hClT, _, _,
      b_η, hbη, e_η, hv_η, he_η, hi_η, b_T, hbT, e_T, hv_T, he_T, hi_T,
      φ, φ_mem, _φ_inj, φ_surj, φ_grd, hAgree⟩ :=
    lcoll_factor_agree_l hNZ hω hSub hJ_tail hColη hColδ hColT hGη
  have hqGδ : G_δ q := (hAgree q hqp.1).mpr hqGη
  have he₀Gδ : G_δ e₀ := (hAgree e₀ he₀δ).mpr he₀Gη
  have hv_δ₀ := check_map_change_l O_δ hNZF hGδ hbδ he₀Gδ e_δ hv_δ
  have hv_η₀ := check_map_change_l O_η hNZF hGη hbη he₀Gη e_η hv_η
  have hσNameδ := lcoll_nice_sub_name_l hNZF he₀δ hσNice
  have hτNameδ := lcoll_nice_sub_name_l hNZF he₀δ hτNice
  obtain ⟨S_δ, hSδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hσNameδ
  obtain ⟨T_δ, hTδ⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ) hτNameδ
  obtain ⟨S_η, hSη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) (hSubB.2.2.2.2 σ hσNameδ)
  obtain ⟨T_η, hTη⟩ := name_value_l (R := R_η) (z := B_η) (U := G_η) (hSubB.2.2.2.2 τ hτNameδ)
  obtain_dep ⟨Z_η, hZstat, hZS, hZT⟩ :=
    bp_inter_of_forces_l hNZF O_η hGη (hv_η₀ κ c_κ hcκ) hSη hTη hpGη hForceη
  have hExtT := extension_ext_l O_T (ZFC.models_zf_l (preserves_zfc_l O_δ hNZ hGδ)) hHtail
  have _hEηZF := preserves_zf_l O_η hNZF hGη
  have _hEδZF := preserves_zf_l O_δ hNZF hGδ
  obtainₛ W_η, hW_η := ⟪z ∈ S_η | z ∈ T_η⟫
  obtainₛ W_δ, hW_δ := ⟪z ∈ S_δ | z ∈ T_δ⟫
  have hSηSub := (lcoll_nice_sub_val_l O_η hNZF hGη e_η hi_η he_η hv_η₀
    (lcoll_on_sub_nice_l hNKP hSubB.1 hσNice) hSη).1
  have hWηStat : Oc_stationary_d (e_η κ) W_η :=
    ⟨fun x hx => hSηSub x ((hW_η x).mp hx).1, fun C hC =>
      let ⟨x, hxZ, hxC⟩ := hZstat.2 C hC; ⟨x, (hW_η x).mpr ⟨hZS x hxZ, hZT x hxZ⟩, hxC⟩⟩
  have hMatchS := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hσNice hSη hSδ
  have hMatchT := lcoll_nice_sub_factor_l hNZ O_η O_δ hGη hGδ hExtT φ φ_mem φ_surj
    e_η hi_η he_η hv_η₀ e_δ hi_δ he_δ hv_δ₀ e_T he_T φ_grd hAgree hSubB.1 hτNice hTη hTδ
  have hMatchW : φ W_η = e_T W_δ := hExtT.eq_of_same_members _ _ fun y => by
    have hTrans {X_η X_δ} (hM : φ X_η = e_T X_δ) y₀ :
        (extension_l N hNZF B_η R_η B_η G_η).mem y₀ X_η ↔
          ∃ x, (extension_l N hNZF B_δ R_δ B_δ G_δ).mem x X_δ ∧ e_T x = φ y₀ :=
      (φ_mem y₀ X_η).trans (hM ▸ (he_T X_δ (φ y₀)))
    constructor
    · intro hy
      obtain ⟨y₀, rfl⟩ := φ_surj y
      have hy₀ := (hW_η y₀).mp ((φ_mem y₀ W_η).mpr hy)
      obtain_dep ⟨x, hxS, hxe⟩ := (hTrans hMatchS y₀).mp hy₀.1
      obtain_dep ⟨x', hx', hxe'⟩ := (hTrans hMatchT y₀).mp hy₀.2
      exact (he_T W_δ (φ y₀)).mpr ⟨x, (hW_δ x).mpr ⟨hxS, hi_T (hxe'.trans hxe.symm) ▸ hx'⟩, hxe⟩
    · intro hy
      obtain ⟨x, hxW, rfl⟩ := (he_T W_δ y).mp hy
      obtain ⟨y₀, hy₀⟩ := φ_surj (e_T x)
      have hS := (hTrans hMatchS y₀).mpr ⟨x, ((hW_δ x).mp hxW).1, hy₀.symm⟩
      have hT := (hTrans hMatchT y₀).mpr ⟨x, ((hW_δ x).mp hxW).2, hy₀.symm⟩
      exact hy₀.symm ▸ (φ_mem y₀ W_η).mp ((hW_η y₀).mpr ⟨hS, hT⟩)
  have hStatEquiv := lcoll_tail_stationary_l hNZ hω hκ hColη hColδ O_η hGη hbη e_η hv_η
    hGδ hbδ e_δ hi_δ he_δ hv_δ O_T hHtail hClT hbη e_η hv_η hbT e_T hi_T he_T hv_T
    φ φ_mem φ_surj φ_grd hMatchW
  exact bp_refute_neg_inter_l hNZ O_δ hGδ (hv_δ₀ κ c_κ hcκ) hSδ hTδ hqGδ hForceNeg
    (hStatEquiv.mp hWηStat) (fun x hx => ((hW_δ x).mp hx).1) (fun x hx => ((hW_δ x).mp hx).2)

/-- 若 `σ, τ` 均为下层 `B_δ` 的好子集名称且 `p ∈ B_δ` 在上层 `B_η` 中力迫 `σ ∩ τ` 含平稳子集，
    则同一个条件 `p` 在 `B_δ` 中亦力迫 `σ ∩ τ` 含平稳子集。 -/
theoremₛ lcoll_force_inter_down_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  let φInter : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hI : φInter.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρM := bp_env3 c_κ σ τ (fun _ => c_κ)
  have hcκName : Name_d M B_δ c_κ := by balance [check_name_l, check_range_l]
  have hσName : Name_d M B_δ σ := by balance [lcoll_nice_sub_name_l]
  have hτName : Name_d M B_δ τ := by balance [lcoll_nice_sub_name_l]
  have hNames : ∀ t : Term 3, Name_d M B_δ (t.eval ρM) := fun t => by
    cases t with
    | free _ => exact hcκName
    | bound i => exact Fin.cases hcκName (Fin.cases hσName (fun _ => hτName)) i
  have hReg := forces_regular_l O_δ hZF φInter ρM hNames
  have hForce' : Forces_d M B_η R_η B_η φInter ρM p :=
    (bp_forces_sp3_l hZFC.1 φInter hI).mp hForce
  apply Classical.byContradiction
  intro hNo
  have hNo' : ¬ Forces_d M B_δ R_δ B_δ φInter ρM p := fun h =>
    hNo ((bp_forces_sp3_l hZFC.1 φInter hI).mpr h)
  obtain_dep ⟨q, hqp, hqNeg⟩ := bp_forces_neg_witness_l hZFC hReg hpδ hpne hNo'
  let ρ : Env M 14 :=
    ((((((((((((((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push κ).push δ).push η).push e₀).push B_δ).push R_δ).push B_η).push R_η).push c_κ).push σ).push τ).push p).push q
  have hSat : Formula.satisfies ρ bp_fdown_m := by
    rw [bp_fdown_sat_l I hZFC.1 ρ]
    exact ⟨hω, hκ, hSub, hOrdδ, hColδ, hColη, O_δ, O_η, he₀, he₀δ, hTopη, hcκ, hσNice, hτNice, hpδ, hqp,
      (bp_forces_sp3_l hZFC.1 φInter hI).mpr hForce', (bp_forces_sp3_l hZFC.1 (.neg φInter) hI).mpr hqNeg⟩
  refine FirstOrderSemantics.countable_consequence_l bp_fdown_m .falsum bp_fdown_m_freeClosed trivial ?_ hZFC ρ hSat
  intro N hNZ enumN hEnumN ηN hPhiN
  let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hNZ)))
  obtain_dep ⟨hωN, hκN, hSubN, hOrdδN, hColδN, hColηN, O_δN, O_ηN, he₀N, he₀δN, hTopηN, hcκN,
    hσNiceN, hτNiceN, hpδN, hqpN, hForceηN, hForceNegN⟩ := (bp_fdown_sat_l IN hNZ.1 ηN).mp hPhiN
  exact fdown_reflect_contradict_l hNZ enumN hEnumN hωN hκN hSubN hOrdδN hColδN hColηN
    O_δN O_ηN he₀N he₀δN hTopηN hcκN hσNiceN hτNiceN hpδN hqpN
    ((bp_forces_sp3_l hNZ.1 φInter hI).mp hForceηN)
    ((bp_forces_sp3_l hNZ.1 (.neg φInter) hI).mp hForceNegN)

end ForceTransferDown

section PredenseAtClosedInacc

/-- 在对阵列闭包函数 `F_arr` 与第二类预稠密预算函数 `F₂` 同时封闭的不可达基数 `δ ∈ η` 处，
    任何 `B_δ`-泛型扩张中由 `lcoll_factor_nice_family_l` 截出的行名称 `A_{n,δ}` 均为
    `NS_{e_δ(κ)}⁺` 预稠密族。 -/
theoremₛ ns_predense_at_closed_inacc_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ η V_η B_η R_η V_δ B_δ R_δ e₀ T_arr F_arr F₂ c_κ}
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
    {n F_n}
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
  have hSubδη : M.MemberSubset δ η := hOrdη.transitive.memberSubset hδη
  have hSubBδ := lcoll_on_sub_l hKP hSubδη hColδ hColη
  have hFnNiceδ : ∀ β τ, M.mem β δ → Entry_d M β τ F_n → Lcoll_nice_sub_d M e₀ κ B_δ τ := fun β τ hβδ hβτ => by
    obtain_dep ⟨ξ, hξδ, hβξ⟩ := hRegδ.isLimitOrdinal.2.2 β hβδ
    obtain_dep ⟨y, _, hy⟩ := hF₀Fun.2.2 ξ (hSubδη ξ hξδ)
    have hyδ := hF₀Closed ξ y hξδ hy
    obtain_dep ⟨V_y, hVy⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hyδ)
    obtain_dep ⟨B_y, R_y, hColy⟩ := lcoll_on_exists_l hZF ω κ y
    obtain_dep ⟨_, hNice_y, _⟩ := (hF₀Spec ξ y hy).2.2 n F_n β τ hnω hnFn hβξ
      ((prep_pm_iff_l hZFC.1 I F_n β τ).mpr hβτ) V_y B_y R_y hVy hColy
    exact lcoll_on_sub_nice_l hKP (lcoll_on_sub_l hKP (hOrdδ.transitive.memberSubset hyδ) hColy hColδ).1 hNice_y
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
    obtain_dep ⟨p, hpG, hpForce⟩ := bp_forces_of_stat_l hZF O_δ hGδ e_δ hv_δ hcκ hσVal hStatS'
    let ρD : Env M 6 := ((((((⟨Fin.elim0, fun _ => δ⟩ : Env M 0).push δ).push F_n).push B_δ).push R_δ).push c_κ).push σ
    let φD : UnarySchema 6 := { code := closedₛ bp_dense_hit_m }
    have hDSat r : φD.denote ρD r ↔ ∃ β τ, M.mem β δ ∧ M.PairMember I β τ F_n ∧
        Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
          (bp_env3 c_κ σ τ (fun _ => c_κ)) r := by
      have hR : φD.denote ρD r ↔ Bp_dense_hit_d I r σ c_κ R_δ B_δ F_n δ :=
        readₛ bp_dense_hit_sat_l I hZFC.1 (ρD.push r)
      exact hR.trans (exists_congr fun β => exists_congr fun τ => and_congr Iff.rfl (and_congr Iff.rfl
        (bp_forces_sp3_l hZFC.1 _ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl))))
    obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φD ρD B_δ
    have hDense : Dense_d M B_δ R_δ B_δ (fun r => M.mem r D) p := fun q hqp => by
      let φStat : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
      let ρStatM := bp_env2 c_κ σ (fun _ => c_κ)
      have hStatNames : ∀ t : Term 2, Name_d M B_δ (t.eval ρStatM) := fun t => by
        cases t with
        | free _ => exact hcκNameδ
        | bound i => exact Fin.cases hcκNameδ (fun _ => hσNameδ) i
      have hqForceFin : Forces_d M B_δ R_δ B_δ φStat ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_δ⟩ q :=
        (bp_forces_sp2_l hZFC.1 φStat (oc_stationary_m_freeClosed _ _ rfl rfl)).mpr
          ((forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1 φStat
            (oc_stationary_m_freeClosed _ _ rfl rfl) ρStatM _ (Fin.cases rfl (fun _ => rfl)) q).mp
            ((forces_regular_l O_δ hZF φStat ρStatM hStatNames).1 p q (hGδ.proper p hpG).1 hqp hpForce))
      obtain_dep ⟨ξ, hξδ, _, hDrop⟩ :=
        lcoll_nice_sub_drop_l hZFC hω hωδ hRegδ hStrδ hVδ hColδ hκδ hσVδ hσNice hqp.1
      obtain_dep ⟨y, _, hy⟩ := hF₂Fun.2.2 ξ (hSubδη ξ hξδ)
      have hyδ := hF₂Closed ξ y hξδ hy
      obtain ⟨V_ξ, hVξ⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξδ)
      obtain_dep ⟨B_ξ, R_ξ, hColξ⟩ := lcoll_on_exists_l hZF ω κ ξ
      obtain_dep ⟨hqBξ, hσVξ, hσNiceξ⟩ := hDrop V_ξ B_ξ R_ξ hVξ hColξ
      have hqForceη := lcoll_force_stat_up_l hZFC hω hκ hSubδη hOrdδ hColδ hColη O_δ O_η
        he₀ he₀δ hTopη hcκ hqp.1 hqp.2.1 hσNice hqForceFin
      obtain_dep ⟨r, β, τ, B_y, R_y, hβy, hβτ_pm, hColy, hrBy, hrqη, hrForceη⟩ :=
        (hF₂Spec ξ y hy).2.2 V_ξ B_ξ R_ξ n F_n q σ hVξ hColξ hnω hnFn hqBξ hσVξ hσNiceξ hqForceη
      have hrBδ := (lcoll_on_sub_l hKP (hOrdδ.transitive.memberSubset hyδ) hColy hColδ).1 r hrBy
      have hrneδ : r ≠ B_δ := fun h => KP.mem_irrefl_d hKP B_δ (h ▸ hrBδ)
      have hβδ := hOrdδ.transitive y hyδ β hβy
      have hτNiceδ := hFnNiceδ β τ hβδ ((prep_pm_iff_l hZFC.1 I F_n β τ).mp hβτ_pm)
      have hrForceδ := lcoll_force_inter_down_l hZFC hω hκ hSubδη hOrdδ hColδ hColη O_δ O_η
        he₀ he₀δ hTopη hcκ hrBδ hrneδ hσNice hτNiceδ hrForceη
      have hrForce' : Forces_d M B_δ R_δ B_δ (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
          (bp_env3 c_κ σ τ (fun _ => c_κ)) r :=
        (forces_env_l (B := B_δ) (R := R_δ) (z := B_δ) hZFC.1
          (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
          (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) _ _
          (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) r).mp hrForceδ
      exact ⟨r, ⟨hrBδ, hrneδ, (hSubBδ.2.1 r q).mpr ⟨hrBδ, hqp.1, hrqη.2.2⟩⟩,
        (hD r).mpr ⟨hrBδ, (hDSat r).mpr ⟨β, τ, hβδ, hβτ_pm, hrForce'⟩⟩⟩
    obtain_dep ⟨r, hrG, hrD⟩ := hGδ.meets p hpG D hDense
    obtain_dep ⟨β, τ, hβδ, hβτ_pm, hrForce⟩ := (hDSat r).mp ((hD r).mp hrD).2
    have hβτ_ent := (prep_pm_iff_l hZFC.1 I F_n β τ).mp hβτ_pm
    obtain ⟨B_mem, hτVal⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ)
      (lcoll_nice_sub_name_l hZF he₀δ (hFnNiceδ β τ hβδ hβτ_ent))
    have hBmemIn : E_δ.mem B_mem A_val :=
      (ns_nice_fam_name_val_l O_δ hZF hGδ he₀Gδ hFamδ hAval B_mem).mpr ⟨β, τ, hβδ, hβτ_ent, hτVal⟩
    obtain_dep ⟨Z_E, hZstat, hZS, hZB⟩ :=
      bp_inter_of_forces_l hZF O_δ hGδ (hv_δ κ c_κ hcκ) hσVal hτVal hrG hrForce
    balance via []

end PredenseAtClosedInacc

end YesMetaZFC.SetTheory.Pmax.Prep
