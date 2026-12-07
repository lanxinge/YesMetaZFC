import YesMetaZFC.SetTheory.Pmax.Prep.MAExtension
import YesMetaZFC.Model.Forcing.Stage.Transport

/-! # `MA_{ω₁}` 预备偏序的一阶打包 `(η, R_ma)`

在满足 `(NS1)` 性质（`IsOmega ω`、`IsHartogsNumber I κ ω`、`IsCardinalSuccessor I η κ` 与
`2^κ = η`）的任意 ZFC 模型 `W` 中，将 §7.6 所得的 `MA` 决定性迭代与基数 `η` 上的同构搬运
关系打包为可定义一阶公式 `ma_prep_rel_m` / 语义谓词 `Ma_prep_rel_d I ω κ η R_ma`：
1. `ma_prep_rel_exists_l`：在 `W` 内实际构造满足 `Ma_prep_rel_d I ω κ η R_ma` 的图 `R_ma ⊆ η × η`；
2. `ma_prep_rel_forcing_l`：对任意满足 `Ma_prep_rel_d` 的 `R_ma` 及任意 `W`-泛型 `H_ma` on
   `(η, R_ma, η)`，证明 `(η, R_ma, η)` 满足 `Cond_order_d`、`Ccc_d`，且其泛型扩张满足
   `ZFC`、`e(ω)` 与 `ω₁ = e(κ)` 与 `ω₂ = e(η)` 保持、`2^ω = e(η)` 以及 `Ma_d E J (e ω) (e η)`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section Syntax

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate ma_task_native_d / ma_task_m[𝒞] (ω K_sq B_dec τ) in M using I satisfies ma_task_native_sat_l :=
  ⟪Formula.satisfies_isFunction_iff(τ) ∧ (∀ x4, x4 ∈ K_sq ↔ ∃ x5, Formula.satisfies_orderedPairMem_iff(x4, x5, τ)) ∧
    ∀ x6 x7, Formula.satisfies_orderedPairMem_iff(x6, x7, τ) → x7 ⊆ B_dec ∧ Formula.satisfies_cardinalLessOrEqual_iff(x7, ω)⟫

end

private theorem ma_task_sat_l {M : Structure.{u}} (hE : Extensional M)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {d} (ρ : Env M d)
    (ω K_sq B_dec τ : Term d) :
    Formula.satisfies ρ (ma_task_m 𝒞 ω K_sq B_dec τ) ↔
      Ma_task_d I (ω.eval ρ) (K_sq.eval ρ) (B_dec.eval ρ) (τ.eval ρ) := by
  simp only [ma_task_m, Ma_task_d, Formula.satisfies_conj_iff, Formula.satisfies_isFunction_iff I hE,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_imp_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_cardinalLessOrEqual_iff I hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h u S huS => h u S huS, fun h u S huS => h u S huS⟩)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate ma_task_space_native_d / ma_task_space_m[𝒞] (ω K_sq B_dec T_sp) in M using I satisfies ma_task_space_native_sat_l :=
  ⟪∀ x4, x4 ∈ T_sp ↔ ma_task_sat_l(ω, K_sq, B_dec, x4)⟫

end

private theorem ma_task_space_sat_l {M : Structure.{u}} (hE : Extensional M)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {d} (ρ : Env M d)
    (ω K_sq B_dec T_sp : Term d) :
    Formula.satisfies ρ (ma_task_space_m 𝒞 ω K_sq B_dec T_sp) ↔
      Ma_task_space_d I (ω.eval ρ) (K_sq.eval ρ) (B_dec.eval ρ) (T_sp.eval ρ) := by
  simp only [ma_task_space_m, Ma_task_space_d, Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, ma_task_sat_l hE I,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate b_dec_native_d / b_dec_m[𝒞] (ω η C_chk B_dec) in M using I satisfies b_dec_native_sat_l :=
  ⟪∀ x4, x4 ∈ B_dec ↔ Fn_d(ω, η, C_chk, x4)⟫

end

private theorem b_dec_sat_l {M : Structure.{u}} (hE : Extensional M)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {d} (ρ : Env M d)
    (ω η C_chk B_dec : Term d) :
    Formula.satisfies ρ (b_dec_m 𝒞 ω η C_chk B_dec) ↔
      B_dec_d I (ω.eval ρ) (η.eval ρ) (C_chk.eval ρ) (B_dec.eval ρ) := by
  simp only [b_dec_m, B_dec_d, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, fn_sat_l I hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate ma_schedule_props_native_d / ma_schedule_props_m (η T_sp Φ) in M using I satisfies ma_schedule_props_native_sat_l :=
  ⟪Formula.satisfies_isFunction_iff(Φ) ∧ (∀ x3 ∈ T_sp,  ∀ x4 ∈ η,  ∃ x5, x5 ∈ η ∧ x4 ∈ x5 ∧
    Formula.satisfies_orderedPairMem_iff(x5, x3, Φ)) ∧ ∀ x6 ∈ T_sp,  ∃ x7, Formula.satisfies_isInjectionFromTo_iff(x7, η, η) ∧
    ∀ x8 x9, Formula.satisfies_orderedPairMem_iff(x8, x9, x7) → Formula.satisfies_orderedPairMem_iff(x9, x6, Φ)⟫

end

private theorem ma_schedule_props_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d) (η T_sp Φ : Term d) :
    Formula.satisfies ρ (ma_schedule_props_m η T_sp Φ) ↔
      M.IsSetFunction I (Φ.eval ρ) ∧
      (∀ τ γ, M.mem τ (T_sp.eval ρ) → M.mem γ (η.eval ρ) →
        ∃ α, M.mem α (η.eval ρ) ∧ M.mem γ α ∧ M.PairMember I α τ (Φ.eval ρ)) ∧
      (∀ τ, M.mem τ (T_sp.eval ρ) → ∃ F_τ, M.IsSetInjectionFromTo I F_τ (η.eval ρ) (η.eval ρ) ∧
        ∀ δ α, M.PairMember I δ α F_τ → M.PairMember I α τ (Φ.eval ρ)) := by
  simp only [ma_schedule_props_m, Formula.satisfies_conj_iff, Formula.satisfies_isFunction_iff I hE,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_isInjectionFromTo_iff I hE,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine and_congr Iff.rfl (and_congr
    ⟨fun h τ γ hτ hγ => h τ hτ γ hγ, fun h τ hτ γ hγ => h τ γ hτ hγ⟩
    (forall_congr' fun τ => imp_congr_right fun _ => exists_congr fun _ =>
      and_congr Iff.rfl ⟨fun h δ α hδα => h δ α hδα, fun h δ α hδα => h δ α hδα⟩))

private noncomputable def ma_row_iter_m {d} (Φ A_κ G_pair T_triv ω e₀ sη F H : Term d) : Formula 1 d :=
  (row_iteration_s ma_iter_rule_s false).code.erase.bind
    (Fin.cases H (Fin.cases F (Fin.cases sη (Fin.cases e₀ (Fin.cases ω
      (Fin.cases T_triv (Fin.cases G_pair (Fin.cases A_κ (fun _ => Φ)))))))))

private theorem ma_row_iter_closed_l {d} (Φ A_κ G_pair T_triv ω e₀ sη F H : Term d)
    (h1 : Φ.freeSupport = []) (h2 : A_κ.freeSupport = []) (h3 : G_pair.freeSupport = [])
    (h4 : T_triv.freeSupport = []) (h5 : ω.freeSupport = []) (h6 : e₀.freeSupport = [])
    (h7 : sη.freeSupport = []) (h8 : F.freeSupport = []) (h9 : H.freeSupport = []) :
    (ma_row_iter_m Φ A_κ G_pair T_triv ω e₀ sη F H).FreeClosed := by
  refine (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr
    (row_iteration_s ma_iter_rule_s false).code.closed
  intro i
  exact Fin.cases h9 (Fin.cases h8 (Fin.cases h7 (Fin.cases h6 (Fin.cases h5
    (Fin.cases h4 (Fin.cases h3 (Fin.cases h2 (fun _ => h1)))))))) i

private theorem ma_row_iter_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (Φ A_κ G_pair T_triv ω e₀ sη F H : Term d) :
    Formula.satisfies ρ (ma_row_iter_m Φ A_κ G_pair T_triv ω e₀ sη F H) ↔
      Row_iteration_d I false (ω.eval ρ) (e₀.eval ρ) ma_iter_rule_s
        (ma_iter_rule_env_l (Φ.eval ρ) (A_κ.eval ρ) (G_pair.eval ρ) (T_triv.eval ρ))
        (sη.eval ρ) (F.eval ρ) (H.eval ρ) := by
  let σ : Env M 7 :=
    ((row_op_env_l (ma_iter_rule_env_l (Φ.eval ρ) (A_κ.eval ρ) (G_pair.eval ρ) (T_triv.eval ρ))
      (ω.eval ρ) (e₀.eval ρ)).push (sη.eval ρ))
  have hBind : Formula.satisfies ρ (ma_row_iter_m Φ A_κ G_pair T_triv ω e₀ sη F H) ↔
      (row_iteration_s ma_iter_rule_s false).denote σ (F.eval ρ) (H.eval ρ) := by
    rw [ma_row_iter_m, Formula.satisfies_bind]
    apply Iff.trans _ (BinarySchema.denote_iff _ σ (F.eval ρ) (H.eval ρ)).symm
    refine Formula.closed_env_l _ (row_iteration_s ma_iter_rule_s false).code.closed (funext fun i => ?_)
    rcases i with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  exact hBind.trans (row_iteration_denote_l I hE ma_iter_rule_s
    (ma_iter_rule_env_l (Φ.eval ρ) (A_κ.eval ρ) (G_pair.eval ρ) (T_triv.eval ρ))
    false (ω.eval ρ) (e₀.eval ρ) (sη.eval ρ) (F.eval ρ) (H.eval ρ))

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate ma_prep_base_d / ma_prep_base_m (ω κ η e₀ A_κ C_chk G_chk K_sq P_chk G_pair T_triv B_dec P_κ T_sp Φ) in M using I :=
  ⟪(∀ x, ¬ x ∈ e₀) ∧ check_sat_l(e₀, κ, A_κ) ∧ Check_table_d(e₀, κ, C_chk, G_chk) ∧
    Check_pair_d(e₀, κ, K_sq, P_chk, G_pair) ∧ check_sat_l(e₀, K_sq, T_triv) ∧
    b_dec_sat_l(ω, η, C_chk, B_dec) ∧ Formula.satisfies_isPowerSet_iff(P_κ, κ) ∧
    Formula.satisfies_equinumerous_iff(P_κ, η) ∧
    ma_task_space_sat_l(ω, K_sq, B_dec, T_sp) ∧ ma_schedule_props_iff_l(η, T_sp, Φ)⟫

end

section
variable (I : kpair_convention_l.Interpretation M)

attribute [local simp] ma_row_iter_closed_l

private set_predicate ma_prep_iter_d / ma_prep_iter_m (ω e₀ A_κ G_pair T_triv Φ B_dec η sη F H D_η V_η D_dec V_dec) in M using I :=
  ⟪Formula.satisfies_isSuccessor_iff(sη, η) ∧ ma_row_iter_sat_l(Φ, A_κ, G_pair, T_triv, ω, e₀, sη, F, H) ∧
    entry_sat_l(η, D_η, F) ∧ entry_sat_l(η, V_η, H) ∧ (∀ p, p ∈ D_dec ↔ p ∈ D_η ∧ p ∈ B_dec) ∧
    ∀ p' q, entry_sat_l(p', q, V_dec) ↔ p' ∈ D_dec ∧ q ∈ D_dec ∧ entry_sat_l(p', q, V_η)⟫

end

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate ma_prep_swap_d / ma_prep_swap_m (e₀ D_dec V_dec η F_swap R_ma) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(F_swap, D_dec, η) ∧ entry_sat_l(e₀, e₀, F_swap) ∧ (∀ v ∈ R_ma, 
    ∃ x y, KPair_d(v, x, y)) ∧ ∀ x' y', entry_sat_l(x', y', R_ma) ↔ ∃ p q, entry_sat_l(p, x', F_swap) ∧
    entry_sat_l(q, y', F_swap) ∧ entry_sat_l(p, q, V_dec)⟫

end

private theorem ma_prep_iter_closed_l {d}
    (ω e₀ A_κ G_pair T_triv Φ B_dec η sη F H D_η V_η D_dec V_dec : Term d)
    (h1 : ω.freeSupport = []) (h2 : e₀.freeSupport = []) (h3 : A_κ.freeSupport = [])
    (h4 : G_pair.freeSupport = []) (h5 : T_triv.freeSupport = []) (h6 : Φ.freeSupport = [])
    (h7 : B_dec.freeSupport = []) (h8 : η.freeSupport = []) (h9 : sη.freeSupport = [])
    (h10 : F.freeSupport = []) (h11 : H.freeSupport = []) (h12 : D_η.freeSupport = [])
    (h13 : V_η.freeSupport = []) (h14 : D_dec.freeSupport = []) (h15 : V_dec.freeSupport = []) :
    (ma_prep_iter_m ω e₀ A_κ G_pair T_triv Φ B_dec η sη F H D_η V_η D_dec V_dec).FreeClosed := by
  simp only [ma_prep_iter_m, Definitional.Formula.FreeClosed]
  refine_pack ⟨Formula.isSuccessor_freeClosed _ _ h9 h8,
    ma_row_iter_closed_l _ _ _ _ _ _ _ _ _ h6 h3 h4 h5 h1 h2 h9 h10 h11,
    entry_m_freeClosed _ _ _ h8 h12 h10, entry_m_freeClosed _ _ _ h8 h13 h11, ?_, ?_⟩
  · simp [h14, h12, h7]
  · refine ⟨entry_m_freeClosed (.bound 1) .newest V_dec.weaken.weaken rfl rfl (by simp [h15]),
      by simp [h14], by simp [h14],
      entry_m_freeClosed (.bound 1) .newest V_η.weaken.weaken rfl rfl (by simp [h13])⟩

private noncomputable abbrev pw20 {d} (t : Term d) : Term (d + 20) :=
  t.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken

section
variable (I : kpair_convention_l.Interpretation M)

/-- 打包 §7.6 所需的 `MA` 预备关系 `R_ma ⊆ η × η`。 -/
set_predicate Ma_prep_rel_d / ma_prep_rel_m (ω κ η R_ma) in M using I :=
  ⟪∃ e₀ A_κ C_chk G_chk K_sq P_chk G_pair T_triv B_dec P_κ T_sp Φ sη F H D_η V_η D_dec V_dec F_swap, ma_prep_base_d(ω, κ, η, e₀, A_κ, C_chk, G_chk, K_sq, P_chk, G_pair, T_triv, B_dec, P_κ, T_sp, Φ) ∧
    ma_prep_iter_d(ω, e₀, A_κ, G_pair, T_triv, Φ, B_dec, η, sη, F, H, D_η, V_η, D_dec, V_dec) ∧
    ma_prep_swap_d(e₀, D_dec, V_dec, η, F_swap, R_ma)⟫

end

theorem ma_prep_rel_closed_l {d} (ω κ η R_ma : Term d)
    (h1 : ω.freeSupport = []) (h2 : κ.freeSupport = []) (h3 : η.freeSupport = []) (h4 : R_ma.freeSupport = []) :
    (ma_prep_rel_m ω κ η R_ma).FreeClosed := by
  have hw {t : Term d} (ht : t.freeSupport = []) : (pw20 t).freeSupport = [] := by
    simp [pw20, ht]
  simp only [ma_prep_rel_m, Definitional.Formula.FreeClosed]
  refine ⟨ma_prep_base_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hw h1) (hw h2) (hw h3) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    ma_prep_iter_closed_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hw h1) rfl rfl rfl rfl rfl rfl (hw h3) rfl rfl rfl rfl rfl rfl rfl,
    ma_prep_swap_m_freeClosed _ _ _ _ _ _ rfl rfl rfl (hw h3) rfl (hw h4)⟩

end Syntax

section Construction

/-- 从给定双射 `G : D_dec ↔ η`、`e₀ ∈ D_dec` 与 `e₀ ∈ η` 对换出固定 `e₀ ↦ e₀` 的双射 `F_swap : D_dec ↔ η`。 -/
private theorem bijection_fix_empty_l {M : Structure.{u}} (hZF : M.Models ZF)
    {D_dec η G_bij e₀ : M.Domain}
    (hG : M.IsSetBijectionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) G_bij D_dec η)
    (heD : M.mem e₀ D_dec) (heη : M.mem e₀ η) :
    ∃ F_swap, M.IsSetBijectionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      F_swap D_dec η ∧ Entry_d M e₀ e₀ F_swap := by
  classical
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have kpair_iff (q a b : M.Domain) : I.Codes q a b ↔ KPair_d M q a b := by
    let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
    exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
      (kpair_sat_l M hZF.1 σ (.bound 2) (.bound 1) .newest)
  have pm_iff (F a b : M.Domain) : M.PairMember I a b F ↔ Entry_d M a b F :=
    ⟨fun ⟨q, hC, hq⟩ => ⟨q, (kpair_iff q a b).mp hC, hq⟩,
     fun ⟨q, hK, hq⟩ => ⟨q, (kpair_iff q a b).mpr hK, hq⟩⟩
  obtain_dep ⟨y₀, hy₀, hG_e0⟩ := hG.1.1.2.2 e₀ heD
  obtain_dep ⟨x₀, hx₀, hG_x0⟩ := hG.2 e₀ heη
  by_cases hfix : y₀ = e₀
  · exact ⟨G_bij, hG, hfix ▸ (pm_iff G_bij e₀ y₀).mp hG_e0⟩
  · have hxne : x₀ ≠ e₀ := fun he => hfix (hG.1.1.1.2 e₀ y₀ e₀ hG_e0 (he ▸ hG_x0))
    let ρ : Env M 4 := (((⟨fun _ => G_bij, fun _ => G_bij⟩ : Env M 1).push e₀).push x₀).push y₀
    let φ : BinarySchema 4 := {
      code := closedₛ .disj
        (.conj (Formula.extensionalEq (.bound 1) (.bound 4)) (Formula.extensionalEq .newest (.bound 4)))
        (.disj
          (.conj (Formula.extensionalEq (.bound 1) (.bound 3)) (Formula.extensionalEq .newest (.bound 2)))
          (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 4)))
            (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 3)))
              (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))))) }
    have hφ p y : φ.denote ρ p y ↔
        (p = e₀ ∧ y = e₀) ∨ (p = x₀ ∧ y = y₀) ∨ (p ≠ e₀ ∧ p ≠ x₀ ∧ M.PairMember I p y G_bij) := by
      simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_neg_iff,
        Formula.satisfies_orderedPairMem_iff I, Term.eval_bound]
      rfl
    obtain_dep ⟨F_swap, hFn, hSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
      (source := D_dec) (target := η)
      (fun p hp => by
        by_cases hpe : p = e₀
        · exact ⟨e₀, (hφ p e₀).mpr (Or.inl ⟨hpe, rfl⟩)⟩
        · by_cases hpx : p = x₀
          · exact ⟨y₀, (hφ p y₀).mpr (Or.inr (Or.inl ⟨hpx, rfl⟩))⟩
          · obtain_dep ⟨y, _, hpy⟩ := hG.1.1.2.2 p hp
            exact ⟨y, (hφ p y).mpr (Or.inr (Or.inr ⟨hpe, hpx, hpy⟩))⟩)
      (fun p _ y₁ y₂ h1 h2 => by
        rcases (hφ p y₁).mp h1 with ⟨h1e, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1e, h1x, h1G⟩ <;>
          rcases (hφ p y₂).mp h2 with ⟨h2e, h2y⟩ | ⟨h2x, h2y⟩ | ⟨h2e, h2x, h2G⟩
        · exact h1y.trans h2y.symm
        · exact False.elim (hxne (h2x.symm.trans h1e))
        · exact False.elim (h2e h1e)
        · exact False.elim (hxne (h1x.symm.trans h2e))
        · exact h1y.trans h2y.symm
        · exact False.elim (h2x h1x)
        · exact False.elim (h1e h2e)
        · exact False.elim (h1x h2x)
        · exact hG.1.1.1.2 p y₁ y₂ h1G h2G)
      (fun p y hp h => by
        rcases (hφ p y).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hGpy⟩
        · exact heη
        · exact hy₀
        · exact hG.1.1.output_mem_of_pairMember hGpy)
    refine ⟨F_swap, ⟨⟨hFn, fun p₁ p₂ y h1 h2 => ?_⟩, fun y hy => ?_⟩, ?_⟩
    · rcases (hφ p₁ y).mp ((hSpec p₁ y).mp h1).2 with ⟨h1e, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1e, h1x, h1G⟩ <;>
        rcases (hφ p₂ y).mp ((hSpec p₂ y).mp h2).2 with ⟨h2e, h2y⟩ | ⟨h2x, h2y⟩ | ⟨h2e, h2x, h2G⟩
      · exact h1e.trans h2e.symm
      · exact False.elim (hfix (h2y.symm.trans h1y))
      · exact False.elim (h2x (hG.1.2 x₀ p₂ e₀ hG_x0 (h1y ▸ h2G)).symm)
      · exact False.elim (hfix (h1y.symm.trans h2y))
      · exact h1x.trans h2x.symm
      · exact False.elim (h2e (hG.1.2 e₀ p₂ y₀ hG_e0 (h1y ▸ h2G)).symm)
      · exact False.elim (h1x (hG.1.2 x₀ p₁ e₀ hG_x0 (h2y ▸ h1G)).symm)
      · exact False.elim (h1e (hG.1.2 e₀ p₁ y₀ hG_e0 (h2y ▸ h1G)).symm)
      · exact hG.1.2 p₁ p₂ y h1G h2G
    · by_cases hye : y = e₀
      · subst y
        exact ⟨e₀, heD, (hSpec e₀ e₀).mpr ⟨heD, (hφ e₀ e₀).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · by_cases hyy₀ : y = y₀
        · subst y
          exact ⟨x₀, hx₀, (hSpec x₀ y₀).mpr ⟨hx₀, (hφ x₀ y₀).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
        · obtain_dep ⟨p, hpD, hpG⟩ := hG.2 y hy
          have hpe : p ≠ e₀ := fun he => hyy₀ (hG.1.1.1.2 e₀ y y₀ (he ▸ hpG) hG_e0)
          have hpx : p ≠ x₀ := fun he => hye (hG.1.1.1.2 x₀ y e₀ (he ▸ hpG) hG_x0)
          exact ⟨p, hpD, (hSpec p y).mpr ⟨hpD, (hφ p y).mpr (Or.inr (Or.inr ⟨hpe, hpx, hpG⟩))⟩⟩
    · exact (pm_iff F_swap e₀ e₀).mp ((hSpec e₀ e₀).mpr ⟨heD, (hφ e₀ e₀).mpr (Or.inl ⟨rfl, rfl⟩)⟩)

/-- 在满足 `(NS1)` 的 ZFC 模型 `W` 中，实际存在满足 `Ma_prep_rel_d I ω κ η R_ma` 的偏序关系 `R_ma`。 -/
theorem ma_prep_rel_exists_l {W : Structure.{u}} (hZFC : W.Models ZFC) {ω κ η P_κ : W.Domain}
    (hω : W.IsOmega ω)
    (hκ : W.IsHartogsNumber (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : W.IsCardinalSuccessor (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hP_κ : W.IsPowerSetOf P_κ κ)
    (hP_eq : W.Equinumerous (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P_κ η) :
    ∃ R_ma, Ma_prep_rel_d (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω κ η R_ma := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l W hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨hκInf, hηInf, hκη, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  obtain_dep ⟨S_e, hS_e⟩ := KP.exists_singleton hKP e₀
  obtain_dep ⟨A_κ, hA_κ, _, _⟩ := zf_check_l W hZF ((hS_e e₀).mpr rfl) κ
  obtain_dep ⟨C_chk, G_chk, hChk⟩ := check_image_exists_l hZF e₀ κ
  obtain_dep ⟨K_sq, P_chk, G_pair, hPair⟩ := check_pair_exists_l hZF e₀ κ
  obtain_dep ⟨T_triv, hTriv, _, _⟩ := zf_check_l W hZF ((hS_e e₀).mpr rfl) K_sq
  obtain_dep ⟨B_dec, hBdec⟩ := b_dec_exists_l I hZF ω η C_chk
  obtain_dep ⟨T_sp, hTsp⟩ := ma_task_space_exists_l hZF I ω K_sq B_dec
  obtain ⟨id_κ, hid_κ⟩ := ZF.exists_identityBijection hZF I κ
  have hK_le : W.CardinalLessOrEqual I K_sq κ :=
    ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication hZF I
      ⟨hκInf.1, id_κ, hid_κ⟩ hPair.1 (ZF.infiniteCardinal_selfMultiplication hZF I hω (ZF.omega_cardinal_l I hZF hω) hκInf)
  obtain_dep ⟨g_K, hg_K⟩ := hK_le
  have ⟨g_κη, hg_κη⟩ := hκη
  have hK_le' : W.CardinalLessOrEqual I K_sq κ := ⟨g_K, hg_K⟩
  have hκ_le_η : W.CardinalLessOrEqual I C_chk η := by
    obtain_dep ⟨f_c, hf_c⟩ := ZF.exists_inverseBijection hZF I hChk.2.1
    exact ZF.exists_compositionInjection hZF I hf_c.1 hg_κη
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq_e₀ : e₀ = e' := hZF.1.eq_of_same_members e₀ e' fun x => iff_of_false (he₀ x) (he' x)
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκInf)
  have he₀κ : W.mem e₀ κ := heq_e₀ ▸ hωκ e' he'ω
  obtain_dep ⟨c₀, hc₀, _⟩ := hChk.2.1.1.1.2.2 e₀ he₀κ
  have hB_eq := b_dec_equinumerous_l I hZF hω hηInf hκ_le_η ⟨c₀, hc₀⟩ hBdec
  obtain_dep ⟨f_B, hf_B⟩ := hB_eq
  have hT_le := ma_task_space_card_l hZFC I hω hκInf hηInf hK_le' ⟨f_B, hf_B.1⟩ hP_κ hP_eq hTsp
  obtain_dep ⟨Φ, hΦ_fn, hCof, hFib⟩ := ma_cofinal_schedule_l hZF I hω hηInf (ma_task_space_inhabited_l hZF I hω hTsp) hT_le
  obtain_dep ⟨sη, F, H, D_η, V_η, D_dec, V_dec, _, hsη, hIter, hDη, hVη, hDdec, hVdec, _, hOdec, _, _, _, hEq⟩ :=
    ma_decided_suborder_l hZFC hω hκInf hηInf hκη hΦ_fn.1 he₀ hA_κ hChk hPair hTriv hBdec
  have he₀D : W.mem e₀ D_dec := (hDdec e₀).mpr ⟨(hIter.1.stages η D_η V_η hDη hVη).base, (hBdec e₀).mpr (ZF.fn_empty_l I hZF hω he₀)⟩
  have he₀η : W.mem e₀ η := hηInf.1.1.transitive κ hη.2.1 e₀ he₀κ
  obtain_dep ⟨G_bij, hG_bij⟩ := hEq
  obtain_dep ⟨F_swap, hFswap, hFswap_e0⟩ := bijection_fix_empty_l hZF hG_bij he₀D he₀η
  obtain_dep ⟨R_ma, hR_graph, hR_entry, _, _⟩ := order_transport_l hZF hOdec hFswap
  exact_pack ⟨R_ma, e₀, A_κ, C_chk, G_chk, K_sq, P_chk, G_pair, T_triv, B_dec,
    P_κ, T_sp, Φ, sη, F, H, D_η, V_η, D_dec, V_dec, F_swap,
    ⟨he₀, hA_κ, hChk, hPair, hTriv, hBdec, hP_κ, hP_eq, hTsp, hΦ_fn.1, hCof, hFib⟩,
    ⟨hsη, hIter, hDη, hVη, hDdec, hVdec⟩,
    ⟨hFswap, hFswap_e0, hR_graph, hR_entry⟩⟩

end Construction

section ForcingConsequences

/-- 对任意满足 `Ma_prep_rel_d I ω κ η R_ma` 的预备关系 `R_ma`，`(η, R_ma, η)` 满足
`Cond_order_d` 与 ω-c.c.，且其每个泛型扩张均满足 `ZFC`、保持 `ω, ω₁, ω₂`、满足 `2^ω = e(η)` 与完整 `MA`。 -/
theorem ma_prep_rel_forcing_l {W : Structure.{u}} (hZFC : W.Models ZFC) {ω κ η R_ma : W.Domain}
    (hω : W.IsOmega ω)
    (hκ : W.IsHartogsNumber (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : W.IsCardinalSuccessor (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hPrep : Ma_prep_rel_d (kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω κ η R_ma) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l W hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
    ∃ (O_ma : Cond_order_d W η R_ma η),
      (∀ v, W.mem v R_ma → ∃ x y, KPair_d W v x y) ∧
      Ccc_d W I ω η R_ma η ∧
      (∀ p, W.mem p η → ∃ e₀, (∀ x, ¬ W.mem x e₀) ∧ W.mem e₀ η ∧ Entry_d W p e₀ R_ma) ∧
      ∀ {H_ma : W.Domain → Prop} (hH : Generic_d W η R_ma η H_ma),
        let E := extension_l W hZF η R_ma η H_ma
        let hEZFC := preserves_zfc_l O_ma hZFC hH
        let J := kpair_interpretation_l E hEZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEZFC)))
        ∃ e : W.Domain → E.Domain,
          Function.Injective e ∧
          (∀ a y, E.mem y (e a) ↔ ∃ c, W.mem c a ∧ e c = y) ∧
          (∀ a s, (∃ e₀, (∀ x, ¬ W.mem x e₀) ∧ Check_d W e₀ a s) →
            Qval_d W η R_ma η H_ma s (e a)) ∧
          E.Models ZFC ∧ E.IsOmega (e ω) ∧ E.IsHartogsNumber J (e κ) (e ω) ∧
          E.IsCardinalSuccessor J (e η) (e κ) ∧
          (∀ Pow_ω, E.IsPowerSetOf Pow_ω (e ω) → E.Equinumerous J Pow_ω (e η)) ∧
          Ma_d E J (e ω) (e η) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l W hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨e₀, A_κ, C_chk, G_chk, K_sq, P_chk, G_pair, T_triv, B_dec, P_κ, T_sp, Φ,
    sη, F, H, D_η, V_η, D_dec, V_dec, F_swap,
    ⟨he₀, hA_κ, hChk, hPair, hTriv, hBdec, hP_κ, hP_eq, hTsp, hΦ_fn, hCof, hFib⟩,
    ⟨hsη, hIter, hDη, hVη, hDdec, hVdec⟩,
    ⟨hFswap, hFswap_e0, hR_graph, hR_entry⟩⟩ := hPrep
  obtain_dep ⟨hκInf, hηInf, _, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  have hRule := ma_iter_rule_l hZF hω hκInf hΦ_fn he₀ hA_κ hPair hTriv
  have hCRule := ma_iter_ccc_rule_l hZF hω hκInf (Φ := Φ) he₀ hA_κ hPair hTriv
  have hCCCη := row_iteration_ccc_l hZFC hω hRule hCRule hIter η D_η V_η hDη hVη
  have hDense := ma_decided_dense_l hZFC hω hκInf hηInf hΦ_fn he₀ hA_κ hChk hPair hTriv hBdec hsη hIter hDη hVη
  have hSub_dec : W.MemberSubset D_dec D_η := fun p hp => ((hDdec p).mp hp).1
  have hzP_dec : ¬ W.mem D_η D_dec := fun h => KP.mem_irrefl_d hKP D_η (hSub_dec D_η h)
  obtain_dep ⟨V_dec', F_emb, _, hVdec', hFemb, hOdec', hEmb', _⟩ :=
    dense_suborder_l hZF hStage_η.order hSub_dec hzP_dec (fun p hp _ => by
      obtain_dep ⟨q, hqD, hqB, hqp⟩ := hDense p hp
      have hqDec := (hDdec q).mpr ⟨hqD, hqB⟩
      exact ⟨q, hqDec, hqD, fun he => hzP_dec (he ▸ hqDec), hqp⟩)
  have hVdec_iff p q : Entry_d W p q V_dec ↔ Entry_d W p q V_dec' :=
    (hVdec p q).trans (hVdec' p q).symm
  have hOdec : Cond_order_d W D_dec V_dec D_dec :=
    ⟨fun p hp => (hVdec_iff p p).mpr (hOdec'.refl p hp),
     fun p q r hp hq hr hpq hqr => (hVdec_iff p r).mpr
       (hOdec'.trans p q r hp hq hr ((hVdec_iff p q).mp hpq) ((hVdec_iff q r).mp hqr)),
     fun p hp hpD => hOdec'.zero p hp ((hVdec_iff p D_dec).mp hpD)⟩
  obtain_dep ⟨R_ma', _, hR'_entry, hO_ma', hEmb_swap'⟩ := order_transport_l hZF hOdec hFswap
  have hR_iff x y : Entry_d W x y R_ma ↔ Entry_d W x y R_ma' :=
    (hR_entry x y).trans (hR'_entry x y).symm
  have hO_ma : Cond_order_d W η R_ma η :=
    ⟨fun x hx => (hR_iff x x).mpr (hO_ma'.refl x hx),
     fun x y z hx hy hz hxy hyz => (hR_iff x z).mpr
       (hO_ma'.trans x y z hx hy hz ((hR_iff x y).mp hxy) ((hR_iff y z).mp hyz)),
     fun x hx hxη => hO_ma'.zero x hx ((hR_iff x η).mp hxη)⟩
  have hDense_swap : Dense_embed_d W D_dec V_dec D_dec η R_ma η F_swap := by
    refine ⟨{
      graph := hEmb_swap'.graph
      total := hEmb_swap'.total
      domain := hEmb_swap'.domain
      functional := hEmb_swap'.functional
      injective := hEmb_swap'.injective
      order := fun p q x y hp hq => (hR_iff x y).trans (hEmb_swap'.order p q x y hp hq)
      compat := fun p q x y hp hq => by
        constructor
        · rintro ⟨r, hr, hry⟩
          exact (hEmb_swap'.compat p q x y hp hq).mp ⟨r, ⟨hr.1, hr.2.1, (hR_iff r x).mp hr.2.2⟩, (hR_iff r y).mp hry⟩
        · intro hcmp
          obtain_dep ⟨r, hr, hry⟩ := (hEmb_swap'.compat p q x y hp hq).mpr hcmp
          exact ⟨r, ⟨hr.1, hr.2.1, (hR_iff r x).mpr hr.2.2⟩, (hR_iff r y).mpr hry⟩
      reduction := fun x hx hxz => by
        obtain_dep ⟨p, hp, hpz, hred⟩ := hEmb_swap'.reduction x hx hxz
        refine ⟨p, hp, hpz, fun q y hqy hqp => ?_⟩
        obtain_dep ⟨r, hr, hry⟩ := hred q y hqy hqp
        exact ⟨r, ⟨hr.1, hr.2.1, (hR_iff r x).mpr hr.2.2⟩, (hR_iff r y).mpr hry⟩ },
      fun q hq hqη => by
        obtain_dep ⟨p, hpD, hpq⟩ := hFswap.2 q hq
        have hpne : p ≠ D_dec := fun he => KP.mem_irrefl_d hKP D_dec (he ▸ hpD)
        exact ⟨p, q, hpD, hpne, hpq, hq, hqη, hO_ma.refl q hq⟩⟩
  have hDense_emb : Dense_embed_d W D_dec V_dec D_dec D_η V_η D_η F_emb := by
    refine ⟨{
      graph := hEmb'.embed.graph
      total := hEmb'.embed.total
      domain := hEmb'.embed.domain
      functional := hEmb'.embed.functional
      injective := hEmb'.embed.injective
      order := fun p q x y hp hq => (hEmb'.embed.order p q x y hp hq).trans (hVdec_iff p q).symm
      compat := fun p q x y hp hq => by
        refine (hEmb'.embed.compat p q x y hp hq).trans ⟨?_, ?_⟩
        · rintro ⟨r, hr, hrq⟩; exact ⟨r, ⟨hr.1, hr.2.1, (hVdec_iff r p).mpr hr.2.2⟩, (hVdec_iff r q).mpr hrq⟩
        · rintro ⟨r, hr, hrq⟩; exact ⟨r, ⟨hr.1, hr.2.1, (hVdec_iff r p).mp hr.2.2⟩, (hVdec_iff r q).mp hrq⟩
      reduction := fun x hx hxz => by
        obtain_dep ⟨p, hp, hpz, hred⟩ := hEmb'.embed.reduction x hx hxz
        exact ⟨p, hp, hpz, fun q y hqy hqp => hred q y hqy ((hVdec_iff q p).mp hqp)⟩ }, hEmb'.dense⟩
  have hCCC_dec : Ccc_d W I ω D_dec V_dec D_dec := by
    intro A hA
    apply hCCCη A
    refine ⟨fun p hp => ⟨hSub_dec p (hA.1 p hp).1, fun he => KP.mem_irrefl_d hKP D_η (he ▸ hSub_dec p (hA.1 p hp).1)⟩,
      fun p q hp hq ⟨r, hr, hrq⟩ => ?_⟩
    have hpp : Entry_d W p p F_emb := (hFemb p p).mpr ⟨(hA.1 p hp).1, rfl⟩
    have hqq : Entry_d W q q F_emb := (hFemb q q).mpr ⟨(hA.1 q hq).1, rfl⟩
    exact hA.2 p q hp hq ((hDense_emb.embed.compat p q p q hpp hqq).mp ⟨r, hr, hrq⟩)
  have hCCC_ma : Ccc_d W I ω η R_ma η := by
    intro A hA
    let ρB : Env W 2 := (⟨fun _ => F_swap, fun _ => F_swap⟩ : Env W 1).push A
    let φB : UnarySchema 2 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (entry_m (.bound 1) .newest (.bound 3))) }
    obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φB ρB D_dec
    have specB p : W.mem p B ↔ W.mem p D_dec ∧ ∃ y, W.mem y A ∧ Entry_d W p y F_swap := by
      refine (hB p).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φB, ρB, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, entry_sat_l W hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    have hBA : Antichain_d W D_dec V_dec D_dec B := by
      refine ⟨fun p hp => let h := ((specB p).mp hp).1; ⟨h, fun he => KP.mem_irrefl_d hKP D_dec (he ▸ h)⟩,
        fun p₁ p₂ hp₁ hp₂ hcmp => ?_⟩
      obtain_dep ⟨_, y₁, hy₁, hpy₁⟩ := (specB p₁).mp hp₁
      obtain_dep ⟨_, y₂, hy₂, hpy₂⟩ := (specB p₂).mp hp₂
      have hy_eq := hA.2 y₁ y₂ hy₁ hy₂ ((hDense_swap.embed.compat p₁ p₂ y₁ y₂ hpy₁ hpy₂).mpr hcmp)
      subst y₂
      exact hDense_swap.embed.injective p₁ p₂ y₁ hpy₁ hpy₂
    obtain_dep ⟨f_B, hf_B⟩ := hCCC_dec B hBA
    let ρG : Env W 1 := ⟨fun _ => F_swap, fun _ => F_swap⟩
    let φG : BinarySchema 1 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
    have hφG x p : φG.denote ρG x p ↔ Entry_d W p x F_swap := readₛ entry_sat_l W hZF.1 _ _ _ _
    obtain_dep ⟨f_AB, hf_ABFn, hf_AB⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φG ρG
      (fun x hx => by
        obtain_dep ⟨p, _, hpx⟩ := hFswap.2 x (hA.1 x hx).1
        exact ⟨p, (hφG x p).mpr hpx⟩)
      (fun x _ p₁ p₂ h₁ h₂ => hDense_swap.embed.injective p₁ p₂ x ((hφG x p₁).mp h₁) ((hφG x p₂).mp h₂))
      (fun x p hx hpx => (specB p).mpr
        ⟨(hDense_swap.embed.domain p x ((hφG x p).mp hpx)).1, x, hx, (hφG x p).mp hpx⟩)
    have hInj_AB : W.IsSetInjectionFromTo I f_AB A B :=
      ⟨hf_ABFn, fun x₁ x₂ p h₁ h₂ => hDense_swap.embed.functional p x₁ x₂
        ((hφG x₁ p).mp ((hf_AB x₁ p).mp h₁).2) ((hφG x₂ p).mp ((hf_AB x₂ p).mp h₂).2)⟩
    exact ZF.exists_compositionInjection hZF I hInj_AB hf_B
  have he₀B : W.mem e₀ B_dec := (hBdec e₀).mpr (ZF.fn_empty_l I hZF hω he₀)
  have he₀Dec : W.mem e₀ D_dec := (hDdec e₀).mpr ⟨hStage_η.base, he₀B⟩
  have he₀η : W.mem e₀ η := (hDense_swap.embed.domain e₀ e₀ hFswap_e0).2.2.1
  have hTop_ma : ∀ p, W.mem p η → Entry_d W p e₀ R_ma := by
    intro p hp
    obtain_dep ⟨q, hqD, hqp⟩ := hFswap.2 p hp
    have hqη : Entry_d W q e₀ V_η := hStage_η.top q (hSub_dec q hqD)
    have hqq : Entry_d W q q F_emb := (hFemb q q).mpr ⟨hqD, rfl⟩
    have hee : Entry_d W e₀ e₀ F_emb := (hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩
    have hqdec : Entry_d W q e₀ V_dec := (hDense_emb.embed.order q e₀ q e₀ hqq hee).mp hqη
    exact (hDense_swap.embed.order q e₀ p e₀ hqp hFswap_e0).mpr hqdec
  refine ⟨hO_ma, hR_graph, hCCC_ma, fun p hp => ⟨e₀, he₀, he₀η, hTop_ma p hp⟩, fun {H_ma} hH => ?_⟩
  let E_ma := extension_l W hZF η R_ma η H_ma
  have hE_ma : E_ma.Models ZFC := preserves_zfc_l hO_ma hZFC hH
  let hEZF_ma := ZFC.models_zf_l hE_ma
  let hEKP_ma := ZF.modelsKP hEZF_ma
  let J_ma := kpair_interpretation_l E_ma hE_ma.1 (KP.exists_pair hEKP_ma)
  have he₀H : H_ma e₀ := by
    obtain_dep ⟨b, hb⟩ := hH.inhabited
    exact hH.upward b e₀ hb he₀η (hTop_ma b (hH.proper b hb).1)
  obtain_dep ⟨e_ma, hv_ma, he_ma, hi_ma⟩ := check_map_l hO_ma hZF hH he₀H
  obtain_dep ⟨_, hω_ma, hκ_ma, _, hη_ma, _⟩ :=
    ccc_preserves_omega12_l hO_ma hZFC hH hω hκ hη he₀H hCCC_ma e_ma hi_ma he_ma hv_ma
  let G_dec := Pull_generic_d W F_swap H_ma
  have hPull_inh := hDense_swap.embed.pull_inhabited_l hOdec hZF hH
  have hG_dec : Generic_d W D_dec V_dec D_dec G_dec :=
    reg_generic_l hOdec hO_ma hZF hDense_swap.embed hH hPull_inh
  have he₀G_dec : G_dec e₀ := ⟨e₀, hFswap_e0, he₀H⟩
  obtain_dep ⟨e_d, hv_d, he_d, hi_d⟩ := check_map_l hOdec hZF hG_dec he₀G_dec
  let E_dec := extension_l W hZF D_dec V_dec D_dec G_dec
  obtain_dep ⟨φ₁, _, φ₁_mem, φ₁_inj, φ₁_surj, φ₁_grd⟩ :=
    dense_extension_iso_l hOdec hO_ma hZF hDense_swap hH
  let G_η := Push_generic_d W F_emb D_η V_η G_dec
  have hPush := dense_push_generic_l hOdec hStage_η.order hZF hDense_emb hG_dec
  have hG_η : Generic_d W D_η V_η D_η G_η := hPush.1
  have he₀G_η : G_η e₀ :=
    ⟨hStage_η.base, e₀, e₀, he₀G_dec, (hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩, hStage_η.top e₀ hStage_η.base⟩
  obtain_dep ⟨e_η, hv_η, he_η, hi_η⟩ := check_map_l hStage_η.order hZF hG_η he₀G_η
  let E_η := extension_l W hZF D_η V_η D_η G_η
  have hE_η : E_η.Models ZFC := preserves_zfc_l hStage_η.order hZFC hG_η
  let hEZF_η := ZFC.models_zf_l hE_η
  let hEKP_η := ZF.modelsKP hEZF_η
  let J_η := kpair_interpretation_l E_η hE_η.1 (KP.exists_pair hEKP_η)
  have hG_eq : Pull_generic_d W F_emb G_η = G_dec := funext fun p => propext (hPush.2 p)
  have hIso₂_gen : ∀ (G' : W.Domain → Prop), G' = Pull_generic_d W F_emb G_η →
      let E' := extension_l W hZF D_dec V_dec D_dec G'
      ∃ φ₂ : E'.Domain → E_η.Domain,
        (∀ x y : E'.Domain, x ∈ y ↔ φ₂ x ∈ φ₂ y) ∧
        Function.Injective φ₂ ∧ Function.Surjective φ₂ ∧
        ∀ (eG : W.Domain → E'.Domain) (eV : W.Domain → E_η.Domain),
          (∀ a s, Check_d W e₀ a s → Qval_d W D_dec V_dec D_dec G' s (eG a)) →
          (∀ a t, Check_d W e₀ a t → Qval_d W D_η V_η D_η G_η t (eV a)) →
          ∀ a, φ₂ (eG a) = eV a := by
    intro G' hEq; subst hEq
    obtain_dep ⟨φ₂, _, hmem, hinj, hsurj, hgrd⟩ :=
      dense_extension_iso_l hOdec hStage_η.order hZF hDense_emb hG_η
    exact ⟨φ₂, hmem, hinj, hsurj, fun eG eV hvG hvV a =>
      hgrd e₀ e₀ ((hPush.2 e₀).mpr he₀G_dec) he₀G_η ((hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩) eG eV hvG hvV a⟩
  obtain_dep ⟨φ₂, φ₂_mem, φ₂_inj, φ₂_surj, φ₂_grd⟩ := hIso₂_gen G_dec hG_eq.symm
  let φ₂_inv : E_η.Domain → E_dec.Domain := fun y => Classical.choose (φ₂_surj y)
  have hφ₂_right y : φ₂ (φ₂_inv y) = y := Classical.choose_spec (φ₂_surj y)
  have hφ₂_left x : φ₂_inv (φ₂ x) = x := φ₂_inj (hφ₂_right (φ₂ x))
  let ψ : E_η.Domain → E_ma.Domain := fun y => φ₁ (φ₂_inv y)
  have ψ_inj : Function.Injective ψ := fun y₁ y₂ hy => by
    have h1 := φ₁_inj hy
    rw [← hφ₂_right y₁, ← hφ₂_right y₂, h1]
  have ψ_surj : Function.Surjective ψ := fun z => by
    obtain ⟨x, rfl⟩ := φ₁_surj z
    exact ⟨φ₂ x, by simp only [ψ, hφ₂_left]⟩
  have ψ_mem (x y : E_η.Domain) : E_η.mem x y ↔ E_ma.mem (ψ x) (ψ y) := by
    have h1 : E_dec.mem (φ₂_inv x) (φ₂_inv y) ↔ E_η.mem x y := by
      have hm := φ₂_mem (φ₂_inv x) (φ₂_inv y)
      rw [hφ₂_right x, hφ₂_right y] at hm
      exact hm
    exact h1.symm.trans (φ₁_mem (φ₂_inv x) (φ₂_inv y))
  have ψ_mem_pair : ∀ a y, E_ma.mem y (ψ a) ↔ ∃ c, E_η.mem c a ∧ ψ c = y := fun a y => by
    constructor
    · intro hy
      obtain ⟨c, rfl⟩ := ψ_surj y
      exact ⟨c, (ψ_mem c a).mpr hy, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (ψ_mem c a).mp hc
  have ψ_grd a : ψ (e_η a) = e_ma a := by
    have h1 : φ₂ (e_d a) = e_η a := φ₂_grd e_d e_η hv_d hv_η a
    have h2 : φ₁ (e_d a) = e_ma a := φ₁_grd e₀ e₀ he₀G_dec he₀H hFswap_e0 e_d e_ma hv_d hv_ma a
    dsimp only [ψ]
    rw [← h1, hφ₂_left (e_d a), h2]
  have hFemb_iff p q : Entry_d W p q F_emb ↔ W.mem p D_dec ∧ q = p := hFemb p q
  obtain_dep ⟨e', _, _, hv', _, _, _, _, Pow_ω_η, hPow_η, hEqui_η⟩ :=
    ma_decided_continuum_l hZFC hω hκ hη hΦ_fn hTsp hFib he₀ hA_κ hPair hTriv hBdec hP_κ hP_eq
      hsη hIter hDη hVη hDdec hFemb hOdec hDense_emb hCCCη hCCC_dec ⟨F_swap, hFswap⟩ hG_η
  obtain_dep ⟨s_ω, hs_ω, _, _⟩ := zf_check_l W hZF hStage_η.base ω
  obtain_dep ⟨s_η, hs_η, _, _⟩ := zf_check_l W hZF hStage_η.base η
  have he'_ω : e' ω = e_η ω := qval_unique_l (hv' ω s_ω hs_ω) (hv_η ω s_ω hs_ω)
  have he'_η : e' η = e_η η := qval_unique_l (hv' η s_η hs_η) (hv_η η s_η hs_η)
  have hPow_ma_base : E_ma.IsPowerSetOf (ψ Pow_ω_η) (e_ma ω) := fun z => by
    obtain ⟨z', rfl⟩ := ψ_surj z
    refine (ψ_mem z' Pow_ω_η).symm.trans ((hPow_η z').trans ?_)
    refine ⟨fun hz y hy => ?_, fun hz y hy => ?_⟩
    · obtain ⟨y', hy', rfl⟩ := (ψ_mem_pair z' y).mp hy
      exact ψ_grd ω ▸ (ψ_mem y' (e_η ω)).mp (he'_ω ▸ hz y' hy')
    · have hy' := hz (ψ y) ((ψ_mem y z').mp hy)
      rw [← ψ_grd ω] at hy'
      exact he'_ω.symm ▸ (ψ_mem y (e_η ω)).mpr hy'
  have hPow_eq : E_ma.Equinumerous J_ma (ψ Pow_ω_η) (e_ma η) := by
    obtain_dep ⟨f_eq, hf_eq⟩ := he'_η ▸ hEqui_η
    obtain_dep ⟨g_eq, hg_eq⟩ := ZF.exists_inverseBijection hEZF_η J_η hf_eq
    have h1 := image_injection_l (hEM := hE_η.1) (hPM := KP.exists_pair hEKP_η)
      (hEN := hE_ma.1) (hPN := KP.exists_pair hEKP_ma) ψ ψ_inj ψ_mem_pair hf_eq.1
    have h2 := image_injection_l (hEM := hE_η.1) (hPM := KP.exists_pair hEKP_η)
      (hEN := hE_ma.1) (hPN := KP.exists_pair hEKP_ma) ψ ψ_inj ψ_mem_pair hg_eq.1
    exact ψ_grd η ▸ ZF.equinumerous_of_cardinalLessOrEqual hEZF_ma J_ma ⟨ψ f_eq, h1⟩ ⟨ψ g_eq, h2⟩
  let ρT : Env W 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env W 1).push K_sq).push D_dec
  let φT : UnarySchema 3 := { code := closedₛ ma_task_m kpair_convention_l (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨T_sp_dec, hT_sp_dec⟩ := ZF.separation_exists_d hZF φT ρT T_sp
  have specT τ : W.mem τ T_sp_dec ↔ Ma_task_d I ω K_sq D_dec τ := by
    refine (hT_sp_dec τ).trans ⟨fun h => ?_, fun h => ?_⟩
    · simp only [schema_read, φT, ρT, ma_task_sat_l hZF.1 I, Definitional.Term.eval_newest, Term.eval_bound] at h
      exact h.2
    · refine ⟨(hTsp τ).mpr ⟨h.1, h.2.1, fun u S huS =>
        let hS := h.2.2 u S huS; ⟨fun x hx => ((hDdec x).mp (hS.1 x hx)).2, hS.2⟩⟩, ?_⟩
      simp only [schema_read, φT, ρT, ma_task_sat_l hZF.1 I, Definitional.Term.eval_newest, Term.eval_bound]
      exact h
  have hCof_dec : ∀ τ γ, W.mem τ T_sp_dec → W.mem γ η → ∃ α, W.mem α η ∧ W.mem γ α ∧ Entry_d W α τ Φ :=
    fun τ γ hτ hγ => hCof τ γ ((hT_sp_dec τ).mp hτ).1 hγ
  have hPoolDense : ∀ p, W.mem p D_η → ∃ q, W.mem q D_dec ∧ Entry_d W q p V_η := fun p hp => by
    obtain_dep ⟨q, hqD, hqB, hqp⟩ := hDense p hp
    exact ⟨q, (hDdec q).mpr ⟨hqD, hqB⟩, hqp⟩
  have hMA_η : Ma_d E_η J_η (e_η ω) (e_η η) :=
    ma_decided_forces_ma_l hZFC hω hκ hη hΦ_fn specT hCof_dec he₀ hA_κ hPair hTriv hsη hIter hDη hVη
      hSub_dec hPoolDense hCCCη hG_η he₀G_η e_η hi_η he_η hv_η
  have hMA_ma : Ma_d E_ma J_ma (e_ma ω) (e_ma η) :=
    ψ_grd ω ▸ ψ_grd η ▸ ma_iso_l hE_η.1 hE_ma.1 J_η J_ma ψ ψ_inj ψ_surj ψ_mem hMA_η
  refine_pack ⟨e_ma, hi_ma, he_ma, fun a s ⟨e₀', he₀', hs⟩ => ?_,
    preserves_zfc_l hO_ma hZFC hH, hω_ma, hκ_ma, hη_ma, fun Pow_ω hPow => ?_, hMA_ma⟩
  · have heq_e₀' : e₀' = e₀ := hZF.1.eq_of_same_members e₀' e₀ fun x => iff_of_false (he₀' x) (he₀ x)
    exact hv_ma a s (heq_e₀' ▸ hs)
  · have hPow_same : Pow_ω = ψ Pow_ω_η := hEZF_ma.1.eq_of_same_members Pow_ω (ψ Pow_ω_η) fun z =>
      (hPow z).trans (hPow_ma_base z).symm
    exact hPow_same ▸ hPow_eq

end ForcingConsequences

end YesMetaZFC.SetTheory.Pmax.Prep
