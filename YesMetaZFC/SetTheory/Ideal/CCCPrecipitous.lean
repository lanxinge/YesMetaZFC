import YesMetaZFC.SetTheory.Ideal.CCCClub
import YesMetaZFC.SetTheory.Ideal.GenericUltrapower
import YesMetaZFC.Model.Forcing.Applications.Cohen.Add

/-! # ω-c.c. 强迫保持 Precipitous 理想与 Cohen 扩张中的 Precipitous 理想

本文件完成 `PREP` 阶段的最终关键定理：
1. `ccc_preserves_precipitous_l`：若地模型中 `J` 是 `κ`-完备的 precipitous 真理想，
   则任意满足 ω-c.c. 的强迫偏序 `(B, R, z)` 所生成的下降扩张 ideal `J_G` 在扩张 `M[U_B]` 中
   仍保持为 `(e ω)`-precipitous 理想（通过可数初等子模型反射、无穷步迭代反证与
   `ccc_gen_predense_l` / `ccc_gen_fn_rep_l` / 地模型良基秩表在两步扩张 `E₀[U_QE]` 中的还原完成）；
2. `ccc_ns_precipitous_l`：ω-c.c. 强迫保持非平稳理想 `NS_κ` 的 precipitous 性；
3. `cohen_measurable_precipitous_l`：从可测基数 κ 经由 Cohen 实数强迫在 ω-c.c. 扩张中
   构造任意破坏 CH 同时携带 `κ`-完备非主 precipitous 理想的模型。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project Definitional.Project.FirstOrderSemantics InnerModel Model.Forcing.Internal
open YesMetaZFC.SetTheory.LargeCardinal (Measurable_d)
open YesMetaZFC.SetTheory.Internal (Rp_rel_d)
universe u
variable {M : Structure.{u}}

private set_predicate antichain_native_d / antichain_m (B R z A) in M satisfies antichain_native_sat_l :=
  ⟪(∀ x4 ∈ A, x4 ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x4, z)) ∧ ∀ x5 ∈ A, 
    ∀ x6 ∈ A, cmp_sat_l(B, R, z, x5, x6) → Formula.satisfies_extensionalEq_iff_eq(x5, x6)⟫

private theorem antichain_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R z A : Term d) :
    Formula.satisfies ρ (antichain_m B R z A) ↔
      Antichain_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (A.eval ρ) := by
  simp only [antichain_m, Antichain_d, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    Formula.satisfies_imp_iff, cmp_sat_l M hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  exact and_congr Iff.rfl ⟨fun h p q hp hq => h p hp q hq, fun h p hp q hq => h p q hp hq⟩

section
variable (hKP : M.Models KP)

private set_predicate ccc_native_d / ccc_m (ω B R z) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies ccc_native_sat_l :=
  ⟪∀ x4, antichain_sat_l(B, R, z, x4) → Formula.satisfies_cardinalLessOrEqual_iff(x4, ω)⟫

end

private theorem ccc_sat_l {M : Structure.{u}} (hKP : M.Models KP) {d} (ρ : Env M d)
    (ω B R z : Term d) :
    Formula.satisfies ρ (ccc_m ω B R z) ↔
      Ccc_d M (kp_pair_l hKP) (ω.eval ρ) (B.eval ρ) (R.eval ρ) (z.eval ρ) := by
  simp only [ccc_m, Ccc_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    antichain_sat_l hKP.1, Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l hKP) hKP.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate id_gen_set_native_d / id_gen_set_m (eD eJ J_G) in M satisfies id_gen_set_native_sat_l :=
  ⟪∀ x3, x3 ∈ J_G ↔ x3 ⊆ eD ∧ ∃ x4 ∈ eJ, x3 ⊆ x4⟫

private theorem id_gen_set_sat_l {M : Structure.{u}} {d} (ρ : Env M d) (eD eJ J_G : Term d) :
    Formula.satisfies ρ (id_gen_set_m eD eJ J_G) ↔
      ∀ X, M.mem X (J_G.eval ρ) ↔
        M.MemberSubset X (eD.eval ρ) ∧ ∃ Y, M.mem Y (eJ.eval ρ) ∧ M.MemberSubset X Y := by
  simp only [id_gen_set_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
    Formula.satisfies_existsMem_iff, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  rfl

private set_predicate gen_not_prec_native_d / gen_not_prec_m (c_ω c_D c_J τ_JG) in M satisfies gen_not_prec_native_sat_l :=
  ⟪id_gen_set_sat_l(c_D, c_J, τ_JG) ∧ ¬ Id_precipitous_d(c_ω, c_D, τ_JG)⟫

private theorem gen_not_prec_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (c_ω c_D c_J τ_JG : Term d) :
    Formula.satisfies ρ (gen_not_prec_m c_ω c_D c_J τ_JG) ↔
      (∀ X, M.mem X (τ_JG.eval ρ) ↔ M.MemberSubset X (c_D.eval ρ) ∧
        ∃ Y, M.mem Y (c_J.eval ρ) ∧ M.MemberSubset X Y) ∧
      ¬ Id_precipitous_d (c_ω.eval ρ) (c_D.eval ρ) (τ_JG.eval ρ) := by
  simp only [gen_not_prec_m, Formula.satisfies_conj_iff, id_gen_set_sat_l,
    Formula.satisfies_neg_iff, id_precipitous_sat_l hE]

private set_predicate trk_spec_native_d / trk_spec_m (Q R_Q D τ_rk w) in M satisfies trk_spec_native_sat_l :=
  ⟪∃ x5 x6 x7 x8, KPair_d(x8, x5, x6) ∧ KPair_d(w, x8, x7) ∧ value_sat_l(Q, R_Q, Q, D, τ_rk, x7, x5, x6)⟫

private theorem trk_spec_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R_Q D τ_rk w : Term d) :
    Formula.satisfies ρ (trk_spec_m Q R_Q D τ_rk w) ↔
      ∃ g β q u, KPair_d M u g β ∧ KPair_d M (w.eval ρ) u q ∧
        Value_d M (Q.eval ρ) (R_Q.eval ρ) (Q.eval ρ) (D.eval ρ) (τ_rk.eval ρ) q g β := by
  simp only [trk_spec_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    kpair_sat_l M hE, value_sat_l M hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private set_predicate fn_agrees_native_d / fn_agrees_m (f_L g_L Y_L) in M satisfies fn_agrees_native_sat_l :=
  ⟪∀ x3 ∈ Y_L,  ∀ x4, rd_entry0_sat_l(x3, x4, f_L) → rd_entry0_sat_l(x3, x4, g_L)⟫

private theorem fn_agrees_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (f_L g_L Y_L : Term d) :
    Formula.satisfies ρ (fn_agrees_m f_L g_L Y_L) ↔
      ∀ y, M.mem y (Y_L.eval ρ) → ∀ v, Rd_entry_d y v (f_L.eval ρ) → Rd_entry_d y v (g_L.eval ρ) := by
  simp only [fn_agrees_m, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, rd_entry0_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private set_predicate trk_triple_native_d / trk_triple_m (H₀ T_rk g_L β_L) in M satisfies trk_triple_native_sat_l :=
  ⟪∃ x4 ∈ H₀,  ∃ x5 x6, KPair_d(x5, g_L, β_L) ∧ KPair_d(x6, x5, x4) ∧ x6 ∈ T_rk⟫

private theorem trk_triple_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (H₀ T_rk g_L β_L : Term d) :
    Formula.satisfies ρ (trk_triple_m H₀ T_rk g_L β_L) ↔
      ∃ q, M.mem q (H₀.eval ρ) ∧ ∃ u w, KPair_d M u (g_L.eval ρ) (β_L.eval ρ) ∧
        KPair_d M w u q ∧ M.mem w (T_rk.eval ρ) := by
  simp only [trk_triple_m, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, kpair_sat_l M hE, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate wit_rank_native_d / wit_rank_m (F_L H_QE G_L F₀ H₀ T_rk n_L β_L) in M satisfies wit_rank_native_sat_l :=
  ⟪∃ x8,  ∃ x9 ∈ x8,  ∃ x10 x11, rd_entry0_sat_l(n_L, x8, F_L) ∧ x9 ∈ H_QE ∧ KPair_d(x10, n_L, x9) ∧
    rd_entry0_sat_l(x10, x11, G_L) ∧ ∃ x12 ∈ F₀,  ∃ x13 ∈ H_QE, fn_agrees_sat_l(x11, x12, x13) ∧
    trk_triple_sat_l(H₀, T_rk, x12, β_L)⟫

private theorem wit_rank_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (F_L H_QE G_L F₀ H₀ T_rk n_L β_L : Term d) :
    Formula.satisfies ρ (wit_rank_m F_L H_QE G_L F₀ H₀ T_rk n_L β_L) ↔
      ∃ W_L A_L, M.mem A_L W_L ∧ ∃ p_L f_L,
        Rd_entry_d (n_L.eval ρ) W_L (F_L.eval ρ) ∧ M.mem A_L (H_QE.eval ρ) ∧
        KPair_d M p_L (n_L.eval ρ) A_L ∧ Rd_entry_d p_L f_L (G_L.eval ρ) ∧
        ∃ g_L, M.mem g_L (F₀.eval ρ) ∧ ∃ Y_L, M.mem Y_L (H_QE.eval ρ) ∧
          (∀ y, M.mem y Y_L → ∀ v, Rd_entry_d y v f_L → Rd_entry_d y v g_L) ∧
          ∃ q_L, M.mem q_L (H₀.eval ρ) ∧ ∃ u_L w_L,
            KPair_d M u_L g_L (β_L.eval ρ) ∧ KPair_d M w_L u_L q_L ∧ M.mem w_L (T_rk.eval ρ) := by
  simp only [wit_rank_m, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l hE, Formula.satisfies_mem_iff, kpair_sat_l M hE,
    fn_agrees_sat_l hE, trk_triple_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private theorem ext_surjective_enum_l {M : Structure.{u}} (hZF : M.Models ZF) {B R z : M.Domain}
    {U : M.Domain → Prop} (enumM : Nat → M.Domain) (henumM : Function.Surjective enumM)
    (y₀ : (extension_l M hZF B R z U).Domain) :
    ∃ enumE : Nat → (extension_l M hZF B R z U).Domain, Function.Surjective enumE := by
  classical
  let E := extension_l M hZF B R z U
  have htot : ∀ n : Nat, ∃ y : E.Domain,
      (∃ w : E.Domain, Qval_d M B R z U (enumM n) w) → Qval_d M B R z U (enumM n) y := fun n => by
    by_cases h : ∃ w : E.Domain, Qval_d M B R z U (enumM n) w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨y₀, fun h' => absurd h' h⟩
  obtain ⟨enumE, henumE⟩ := Classical.axiomOfChoice htot
  refine ⟨enumE, fun x => ?_⟩
  obtain ⟨t, _, htx⟩ := value_name_l (R := R) (z := z) (U := U) x
  obtain ⟨n, rfl⟩ := henumM t
  exact ⟨n, qval_unique_l (henumE n ⟨x, htx⟩) htx⟩

/-- 在 ω-c.c. 扩张中将内部 `Id_gen_d` 理想对地模型 precipitous 性加以保持（核心主定理）。 -/
theorem ccc_preserves_precipitous_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U_B : M.Domain → Prop}
    (hUB : Generic_d M B R z U_B) {ω κ b D J : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U_B b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain)
    (_hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U_B s (e a))
    (hId : Id_ideal_d D J) (hComp : Id_complete_d κ D J) (hPrec : Id_precipitous_d ω D J)
    {J_G : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain}
    (hGen : Id_gen_d e D J J_G) :
    Id_precipitous_d (e ω) (e D) J_G := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let E := extension_l M hZF B R z U_B
  have hEZFC := preserves_zfc_l O hZFC hUB
  have hEZF := ZFC.models_zf_l hEZFC
  apply Classical.byContradiction
  intro hnPrecE
  have hbB : M.mem b B := (hUB.proper b hb).1
  obtain ⟨τ_JG, hτJG_name, hτJG_val⟩ := value_name_l (R := R) (z := z) (U := U_B) J_G
  obtain ⟨c_ω, hcω, hcω_name, _⟩ := zf_check_l M hZF hbB ω
  obtain ⟨c_D, hcD, hcD_name, _⟩ := zf_check_l M hZF hbB D
  obtain ⟨c_J, hcJ, hcJ_name, _⟩ := zf_check_l M hZF hbB J
  let φBad : Formula 1 4 := gen_not_prec_m (.bound 3) (.bound 2) (.bound 1) (.bound 0)
  have hφBadClosed : φBad.FreeClosed := gen_not_prec_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  let ρBad : Env M 4 :=
    ((((⟨Fin.elim0, fun _ => c_ω⟩ : Env M 0).push c_ω).push c_D).push c_J).push τ_JG
  have hρBad : ∀ t : Term 4, Name_d M B (t.eval ρBad) := fun t => by
    cases t with
    | free _ => exact hcω_name
    | bound i =>
      match i with
      | ⟨0, _⟩ => exact hτJG_name
      | ⟨1, _⟩ => exact hcJ_name
      | ⟨2, _⟩ => exact hcD_name
      | ⟨3, _⟩ => exact hcω_name
  let ηBad : Env E 4 := qenv_l hZF ρBad hρBad
  have hηBad : Env_val_d (R := R) (z := z) (U := U_B) hZF ρBad ηBad := qenv_val_l hZF ρBad hρBad
  have hωeq : ηBad.bound 3 = e ω := qval_unique_l ⟨hcω_name, rfl⟩ (hv ω c_ω hcω)
  have hDeq : ηBad.bound 2 = e D := qval_unique_l ⟨hcD_name, rfl⟩ (hv D c_D hcD)
  have hJeq : ηBad.bound 1 = e J := qval_unique_l ⟨hcJ_name, rfl⟩ (hv J c_J hcJ)
  have hJGeq : ηBad.bound 0 = J_G := qval_unique_l ⟨hτJG_name, rfl⟩ hτJG_val
  have hBadSat : Formula.satisfies ηBad φBad := by
    rw [show φBad = gen_not_prec_m (.bound 3) (.bound 2) (.bound 1) (.bound 0) from rfl,
      gen_not_prec_sat_l hEZF.1]
    change (∀ X, E.mem X (ηBad.bound 0) ↔ E.MemberSubset X (ηBad.bound 2) ∧
        ∃ Y, E.mem Y (ηBad.bound 1) ∧ E.MemberSubset X Y) ∧
      ¬ Id_precipitous_d (ηBad.bound 3) (ηBad.bound 2) (ηBad.bound 0)
    rw [hωeq, hDeq, hJeq, hJGeq]
    refine ⟨fun X => (hGen X).trans (and_congr Iff.rfl ?_), hnPrecE⟩
    constructor
    · rintro ⟨A, hAJ, hXA⟩
      exact ⟨e A, (he J (e A)).mpr ⟨A, hAJ, rfl⟩, hXA⟩
    · rintro ⟨Y, hYJ, hXY⟩
      obtain ⟨A, hAJ, rfl⟩ := (he J Y).mp hYJ
      exact ⟨A, hAJ, hXY⟩
  obtain ⟨q_bad, hq_badU, hq_badFor⟩ :=
    (forcing_truth_l O hZF hUB φBad hφBadClosed ρBad ηBad hηBad).mpr hBadSat
  obtain ⟨p, hpU, hpq, hpb⟩ := hUB.directed q_bad b hq_badU hb
  have hpB := (hUB.proper p hpU).1
  have hpz := (hUB.proper p hpU).2
  have hpFor : Forces_d M B R z φBad ρBad p :=
    (forces_regular_l O hZF φBad ρBad hρBad).1 q_bad p (hUB.proper q_bad hq_badU).1
      ⟨hpB, hpz, hpq⟩ hq_badFor
  let σ : Env M 13 := (⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B |>.push R |>.push z |>.push
    b |>.push p |>.push ω |>.push κ |>.push D |>.push J |>.push τ_JG |>.push c_ω |>.push
    c_D |>.push c_J
  obtain ⟨A, hA, ha, hM₀E, enumM₀, henumM₀⟩ :=
    FirstOrderSemantics.countable_parameters_l M hZF.1 σ.bound
  let M₀ := FirstOrderSemantics.reduct A.structure_m
  have hM₀ZFC : M₀.Models ZFC := (FirstOrderSemantics.submodel_models_l A hA hZF.1 ZFC).mpr hZFC
  have hM₀ZF : M₀.Models ZF := ZFC.models_zf_l hM₀ZFC
  have hM₀KP := ZF.modelsKP hM₀ZF
  let I_M₀ := kp_pair_l hM₀KP
  have tr {d} (φ : Formula 1 d) (hφ : φ.FreeClosed) (δ : Env M₀ d) :=
    FirstOrderSemantics.submodel_formula_l A hA hZF.1 hM₀E φ hφ δ
  let g (i : Fin 13) : M₀.Domain := ⟨σ.bound i, ha i⟩
  let B₀ := g 12; let R₀ := g 11; let z₀ := g 10; let b₀ := g 9; let p₀ := g 8
  let ω₀ := g 7; let κ₀ := g 6; let D₀ := g 5; let J₀ := g 4
  let τ_JG₀ := g 3; let c_ω₀ := g 2; let c_D₀ := g 1; let c_J₀ := g 0
  have hO₀ : Cond_order_d M₀ B₀ R₀ z₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => B₀⟩ : Env M₀ 0).push B₀).push R₀).push z₀
    exact (cond_order_sat_l hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((cond_order_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr O))
  have hω₀ : M₀.IsOmega ω₀ := by
    let δ : Env M₀ 1 := (⟨Fin.elim0, fun _ => ω₀⟩ : Env M₀ 0).push ω₀
    exact (Formula.satisfies_isOmega_iff δ .newest).mp
      ((tr _ (Formula.isOmega_freeClosed _ rfl) δ).mpr
        ((Formula.satisfies_isOmega_iff (submodel_env_l A δ) .newest).mpr hω))
  have hωκ₀ : M₀.mem ω₀ κ₀ := hωκ
  have hc₀ : Ccc_d M₀ I_M₀ ω₀ B₀ R₀ z₀ := by
    let δ : Env M₀ 4 := ((((⟨Fin.elim0, fun _ => ω₀⟩ : Env M₀ 0).push ω₀).push B₀).push R₀).push z₀
    exact (ccc_sat_l hM₀KP δ (.bound 3) (.bound 2) (.bound 1) .newest).mp
      ((tr _ (ccc_m_freeClosed _ _ _ _ rfl rfl rfl rfl) δ).mpr
        ((ccc_sat_l hKP (submodel_env_l A δ) (.bound 3) (.bound 2) (.bound 1) .newest).mpr hc))
  have hId₀ : Id_ideal_d D₀ J₀ := by
    let δ : Env M₀ 2 := ((⟨Fin.elim0, fun _ => D₀⟩ : Env M₀ 0).push D₀).push J₀
    exact (id_ideal_sat_l δ (.bound 1) .newest).mp
      ((tr _ (id_ideal_m_freeClosed _ _ rfl rfl) δ).mpr
        ((id_ideal_sat_l (submodel_env_l A δ) (.bound 1) .newest).mpr hId))
  have hComp₀ : Id_complete_d κ₀ D₀ J₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => κ₀⟩ : Env M₀ 0).push κ₀).push D₀).push J₀
    exact (id_complete_sat_l hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (id_complete_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((id_complete_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hComp))
  have hPrec₀ : Id_precipitous_d ω₀ D₀ J₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => ω₀⟩ : Env M₀ 0).push ω₀).push D₀).push J₀
    exact (id_precipitous_sat_l hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (id_precipitous_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((id_precipitous_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hPrec))
  have hp₀B : M₀.mem p₀ B₀ := hpB
  have hp₀z : p₀ ≠ z₀ := fun h => hpz (congrArg Subtype.val h)
  have hpb₀ : Entry_d M₀ p₀ b₀ R₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => p₀⟩ : Env M₀ 0).push p₀).push b₀).push R₀
    exact (entry_sat_l M₀ hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (entry_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((entry_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hpb))
  have hb₀B : M₀.mem b₀ B₀ := hbB
  have hcω₀ : Check_d M₀ b₀ ω₀ c_ω₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => b₀⟩ : Env M₀ 0).push b₀).push ω₀).push c_ω₀
    exact (check_sat_l M₀ hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcω))
  have hcD₀ : Check_d M₀ b₀ D₀ c_D₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => b₀⟩ : Env M₀ 0).push b₀).push D₀).push c_D₀
    exact (check_sat_l M₀ hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcD))
  have hcJ₀ : Check_d M₀ b₀ J₀ c_J₀ := by
    let δ : Env M₀ 3 := (((⟨Fin.elim0, fun _ => b₀⟩ : Env M₀ 0).push b₀).push J₀).push c_J₀
    exact (check_sat_l M₀ hM₀E δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcJ))
  have hτJG₀_name : Name_d M₀ B₀ τ_JG₀ := by
    let δ : Env M₀ 2 := ((⟨Fin.elim0, fun _ => B₀⟩ : Env M₀ 0).push B₀).push τ_JG₀
    exact (name_sat_l M₀ hM₀E δ (.bound 1) .newest).mp
      ((tr _ (name_m_freeClosed _ _ rfl rfl) δ).mpr
        ((name_sat_l M hZF.1 (submodel_env_l A δ) (.bound 1) .newest).mpr hτJG_name))
  let ρBad₀ : Env M₀ 4 :=
    ((((⟨Fin.elim0, fun _ => c_ω₀⟩ : Env M₀ 0).push c_ω₀).push c_D₀).push c_J₀).push τ_JG₀
  have hρBad₀ : ∀ t : Term 4, Name_d M₀ B₀ (t.eval ρBad₀) := fun t => by
    have hcω₀_n := check_name_l M₀ (check_range_l M₀ hM₀ZF) hb₀B hcω₀
    cases t with
    | free _ => exact hcω₀_n
    | bound i =>
      match i with
      | ⟨0, _⟩ => exact hτJG₀_name
      | ⟨1, _⟩ => exact check_name_l M₀ (check_range_l M₀ hM₀ZF) hb₀B hcJ₀
      | ⟨2, _⟩ => exact check_name_l M₀ (check_range_l M₀ hM₀ZF) hb₀B hcD₀
      | ⟨3, _⟩ => exact hcω₀_n
  have hp₀For : Forces_d M₀ B₀ R₀ z₀ φBad ρBad₀ p₀ := by
    refine (forces_submodel_iff_l hZF A hA hM₀E ρBad₀ hφBadClosed).mpr ?_
    refine (forces_env_l hZF.1 φBad hφBadClosed (submodel_env_l A ρBad₀) ρBad ?_ p).mpr hpFor
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  obtain ⟨U_B0, hUB0, hp₀UB0⟩ := internal_generic_l hO₀ enumM₀ henumM₀ hp₀B hp₀z
  have hb₀UB0 : U_B0 b₀ := hUB0.upward p₀ b₀ hp₀UB0 hb₀B hpb₀
  let E₀ := extension_l M₀ hM₀ZF B₀ R₀ z₀ U_B0
  have hE₀ZFC := preserves_zfc_l hO₀ hM₀ZFC hUB0
  have hE₀ZF := ZFC.models_zf_l hE₀ZFC
  have hE₀KP := ZF.modelsKP hE₀ZF
  let I_E₀ := kp_pair_l hE₀KP
  obtain ⟨e₀, hv₀, he₀, hi₀⟩ := check_map_l hO₀ hM₀ZF hUB0 hb₀UB0
  have hmemE₀ {x y} : M₀.mem x y ↔ E₀.mem (e₀ x) (e₀ y) := (image_member_l e₀ hi₀ he₀).symm
  obtain ⟨enumE₀, henumE₀⟩ := ext_surjective_enum_l hM₀ZF enumM₀ henumM₀ (e₀ D₀)
  let ηBad₀ : Env E₀ 4 := qenv_l hM₀ZF ρBad₀ hρBad₀
  have hηBad₀ : Env_val_d (R := R₀) (z := z₀) (U := U_B0) hM₀ZF ρBad₀ ηBad₀ :=
    qenv_val_l hM₀ZF ρBad₀ hρBad₀
  have hBadSat₀ : Formula.satisfies ηBad₀ φBad :=
    (forcing_truth_l hO₀ hM₀ZF hUB0 φBad hφBadClosed ρBad₀ ηBad₀ hηBad₀).mp ⟨p₀, hp₀UB0, hp₀For⟩
  let J_G0 := ηBad₀.bound 0
  have hω₀eq : ηBad₀.bound 3 = e₀ ω₀ := qval_unique_l ⟨hρBad₀ (.bound 3), rfl⟩ (hv₀ ω₀ c_ω₀ hcω₀)
  have hD₀eq : ηBad₀.bound 2 = e₀ D₀ := qval_unique_l ⟨hρBad₀ (.bound 2), rfl⟩ (hv₀ D₀ c_D₀ hcD₀)
  have hJ₀eq : ηBad₀.bound 1 = e₀ J₀ := qval_unique_l ⟨hρBad₀ (.bound 1), rfl⟩ (hv₀ J₀ c_J₀ hcJ₀)
  rw [show φBad = gen_not_prec_m (.bound 3) (.bound 2) (.bound 1) (.bound 0) from rfl,
    gen_not_prec_sat_l hE₀ZF.1] at hBadSat₀
  change (∀ X, E₀.mem X J_G0 ↔ E₀.MemberSubset X (ηBad₀.bound 2) ∧
      ∃ Y, E₀.mem Y (ηBad₀.bound 1) ∧ E₀.MemberSubset X Y) ∧
    ¬ Id_precipitous_d (ηBad₀.bound 3) (ηBad₀.bound 2) J_G0 at hBadSat₀
  rw [hω₀eq, hD₀eq, hJ₀eq] at hBadSat₀
  have hGen₀ : Id_gen_d e₀ D₀ J₀ J_G0 := fun X => (hBadSat₀.1 X).trans (and_congr Iff.rfl (by
    constructor
    · rintro ⟨Y, hYJ, hXY⟩
      obtain ⟨B₁, hB₁J, rfl⟩ := (he₀ J₀ Y).mp hYJ
      exact ⟨B₁, hB₁J, hXY⟩
    · rintro ⟨B₁, hB₁J, hXY⟩
      exact ⟨e₀ B₁, (he₀ J₀ (e₀ B₁)).mpr ⟨B₁, hB₁J, rfl⟩, hXY⟩))
  have hnPrec₀ : ¬ Id_precipitous_d (e₀ ω₀) (e₀ D₀) J_G0 := hBadSat₀.2
  have hωE₀ := image_omega_l (hEN := hE₀ZF.1) e₀ hi₀ he₀ hM₀ZF (internal_foundation_l hO₀ hM₀ZF hUB0) hω₀
    (fun T => KP.difference_exists_d hE₀KP T (e₀ ω₀))
  have ⟨S_E, F_E, hSeqE, hNoE⟩ : ∃ S F, Id_part_seq_d (e₀ ω₀) (e₀ D₀) J_G0 S F ∧
      ¬ ∃ B, Id_part_branch_d (e₀ ω₀) F B :=
    Classical.byContradiction fun h => hnPrec₀ fun S F hSeq =>
      Classical.byContradiction fun hB => h ⟨S, F, hSeq, hB⟩
  obtain ⟨θ_E, F_EDθ, Dom_GE, G_E, hθE, hFDθE, hGfnE, hDomGE, hGstepE⟩ :=
    id_no_branch_rank_l (ZFC.models_zfdc_l hE₀ZFC) hωE₀ hSeqE hNoE
  obtain ⟨θ₀, hθ₀, hθeq⟩ := no_new_ordinals_l hO₀ hM₀ZF hUB0 hb₀B e₀ hv₀ he₀ hi₀ hθE
  subst θ_E
  obtain ⟨P_D0, hPD0⟩ := ZF.exists_powerSet hM₀ZF D₀
  let φQ₀ : UnarySchema 1 := { body := .neg (.mem .newest (.bound 1)) }
  let ρQ₀ : Env M₀ 1 := (⟨Fin.elim0, fun _ => J₀⟩ : Env M₀ 0).push J₀
  obtain ⟨Q₀, hQ₀sep⟩ := ZF.separation_exists_d hM₀ZF φQ₀ ρQ₀ P_D0
  have hQ₀ : Id_pos_carrier_d D₀ J₀ Q₀ := fun X => (hQ₀sep X).trans (and_congr (hPD0 X) (by
    simp only [φQ₀, ρQ₀, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push]))
  obtain ⟨R_Q0, hRQ0, O_Q0, _⟩ := id_quotient_order_l (ZF.modelsKP hM₀ZF) Q₀
  obtain ⟨F_D0θ0, hFD0θ0_fn⟩ := ZF.exists_functionSpace hM₀ZF I_M₀ D₀ θ₀
  have hFD0θ0 : ∀ g, M₀.mem g F_D0θ0 ↔ Fn0_d D₀ θ₀ g := fun g =>
    (hFD0θ0_fn g).trans ⟨fun h => fn0_of_function_l hM₀KP h, fun h => fn0_function_l hM₀KP h⟩
  let φRθ₀ : BinarySchema 1 := {
    body := .conj (.mem (.bound 1) (.bound 2)) (.conj (.mem .newest (.bound 2)) (.mem (.bound 1) .newest)) }
  let ρRθ₀ : Env M₀ 1 := (⟨Fin.elim0, fun _ => θ₀⟩ : Env M₀ 0).push θ₀
  obtain ⟨R_θ0, _, readRθ0⟩ := ZF.exists_setRelationOn_of_denote hM₀ZF I_M₀ φRθ₀ ρRθ₀ θ₀
  have hw₀ : Wf_rel_d θ₀ R_θ0 := fun Y _ hYne => by
    obtain ⟨m, hmY, hmin⟩ := KP.mem_minimal_exists_d hM₀KP hYne
    refine ⟨m, hmY, fun y hy hrel => hmin y hy ?_⟩
    have hs := ((readRθ0 y m).mp hrel).2.2
    simp only [BinarySchema.denote, φRθ₀, ρRθ₀, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
      Term.eval_bound_one_push, Term.eval_bound_two_push] at hs
    exact hs.2.2
  obtain ⟨P_DE, hPDE⟩ := ZF.exists_powerSet hE₀ZF (e₀ D₀)
  let φQE : UnarySchema 1 := { body := .neg (.mem .newest (.bound 1)) }
  let ρQE : Env E₀ 1 := (⟨Fin.elim0, fun _ => J_G0⟩ : Env E₀ 0).push J_G0
  obtain ⟨Q_E, hQEsep⟩ := ZF.separation_exists_d hE₀ZF φQE ρQE P_DE
  have hQE : Id_pos_carrier_d (e₀ D₀) J_G0 Q_E := fun X => (hQEsep X).trans (and_congr (hPDE X) (by
    simp only [φQE, ρQE, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push]))
  obtain ⟨R_QE, hRQE, O_QE, _⟩ := id_quotient_order_l (ZF.modelsKP hE₀ZF) Q_E
  have hSEQE : E₀.mem S_E Q_E := (hQE S_E).mpr hSeqE.1
  have hSEneQE : S_E ≠ Q_E := fun he => KP.mem_irrefl_d hE₀KP Q_E (he ▸ hSEQE)
  obtain ⟨U_QE, hUQE, hUQES_E⟩ := internal_generic_l O_QE enumE₀ henumE₀ hSEQE hSEneQE
  have ⟨_, hIdG0, _⟩ := id_gen_ideal_l hE₀ZF e₀ hi₀ he₀ hId₀ hGen₀
  have hD₀QE : E₀.mem (e₀ D₀) Q_E := (hQE (e₀ D₀)).mpr ⟨fun _ h => h, hIdG0.2⟩
  have hUQE_D0 : U_QE (e₀ D₀) :=
    hUQE.upward S_E (e₀ D₀) hUQES_E hD₀QE ((hRQE S_E (e₀ D₀)).mpr ⟨hSEQE, hD₀QE, hSeqE.1.1⟩)
  let U_Q0 : M₀.Domain → Prop := fun A => M₀.mem A Q₀ ∧ U_QE (e₀ A)
  have hUQ0 : Generic_d M₀ Q₀ R_Q0 Q₀ U_Q0 := ccc_gen_predense_l hO₀ hM₀ZFC hUB0 hω₀ hωκ₀ hc₀
    hb₀UB0 e₀ hi₀ he₀ hv₀ hId₀ hComp₀ hQ₀ hRQ0 hGen₀ hQE hRQE hUQE
  have hD₀Q₀ : M₀.mem D₀ Q₀ := (hQ₀ D₀).mpr ⟨fun _ h => h, hId₀.2⟩
  have hUQ0_D0 : U_Q0 D₀ := ⟨hD₀Q₀, hUQE_D0⟩
  let K₀ := extension_l M₀ hM₀ZF Q₀ R_Q0 Q₀ U_Q0
  have hK₀ZFC := preserves_zfc_l O_Q0 hM₀ZFC hUQ0
  have hK₀ZF := ZFC.models_zf_l hK₀ZFC
  have hK₀KP := ZF.modelsKP hK₀ZF
  let I_K := kp_pair_l hK₀KP
  obtain ⟨e_K, hv_K, he_K, hi_K⟩ := check_map_l O_Q0 hM₀ZF hUQ0 hUQ0_D0
  have hmemK {x y} : M₀.mem x y ↔ K₀.mem (e_K x) (e_K y) := (image_member_l e_K hi_K he_K).symm
  obtain ⟨H_K, hHK, _⟩ := hUQ0.value_set_l hM₀ZF O_Q0 e_K fun a => by
    obtain ⟨t, ht, _, _⟩ := zf_check_l M₀ hM₀ZF hD₀Q₀ a
    exact ⟨D₀, t, hUQ0_D0, ht, hv_K a t ht⟩
  let ρPK : Env K₀ 3 :=
    (((⟨Fin.elim0, fun _ => e_K θ₀⟩ : Env K₀ 0).push (e_K θ₀)).push H_K).push (e_K R_θ0)
  let φPK : BinarySchema 3 := {
    body := YesMetaZFC.SetTheory.Internal.rp_rel_m (𝒞 := kpair_convention_l)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain ⟨P_K, _, readPK⟩ := ZF.exists_setRelationOn_of_denote hK₀ZF I_K φPK ρPK (e_K F_D0θ0)
  have hPKRel : ∀ f g, Rd_entry_d f g P_K ↔
      K₀.mem f (e_K F_D0θ0) ∧ K₀.mem g (e_K F_D0θ0) ∧
        Rp_rel_d I_K (e_K θ₀) H_K (e_K R_θ0) f g := fun f g => by
    refine (readPK f g).trans ⟨fun ⟨hf, hg, hsat⟩ => ⟨hf, hg, ?_⟩, fun ⟨hf, hg, hrel⟩ => ⟨hf, hg, ?_⟩⟩
    · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_K hK₀ZF.1] at hsat
      simpa only [ρPK, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push] using hsat
    · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_K hK₀ZF.1]
      simpa only [ρPK, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push] using hrel
  have hPKwf := id_precipitous_rel_wf_l hM₀ZFC hω₀ hId₀ hPrec₀ O_Q0 hQ₀ hRQ0 hUQ0 hUQ0_D0
    e_K hi_K he_K hv_K hw₀ hFD0θ0 hHK hPKRel
  obtain ⟨α_K, rk_K, hαK, hrk_fn, _, hrk_wr⟩ := wr_exists_l I_K hK₀ZF hPKwf
  obtain ⟨α₀, hα₀, hαeq⟩ := no_new_ordinals_l O_Q0 hM₀ZF hUQ0 hD₀Q₀ e_K hv_K he_K hi_K hαK
  subst α_K
  obtain ⟨τ_rk, hτrk_name, hτrk_val⟩ := value_name_l (R := R_Q0) (z := Q₀) (U := U_Q0) rk_K
  obtain ⟨Prod₁, hProd₁⟩ := ZF.exists_cartesianProduct hM₀ZF I_M₀ F_D0θ0 α₀
  obtain ⟨Prod₂, hProd₂⟩ := ZF.exists_cartesianProduct hM₀ZF I_M₀ Prod₁ Q₀
  let φTrk : UnarySchema 4 := {
    body := trk_spec_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρTrk : Env M₀ 4 := (((⟨Fin.elim0, fun _ => Q₀⟩ : Env M₀ 0).push Q₀).push R_Q0).push D₀ |>.push τ_rk
  obtain ⟨T_rk, hT_rk⟩ := ZF.separation_exists_d hM₀ZF φTrk ρTrk Prod₂
  have specTrk w : M₀.mem w T_rk ↔ ∃ g β q u,
      M₀.mem g F_D0θ0 ∧ M₀.mem β α₀ ∧ M₀.mem q Q₀ ∧
      KPair_d M₀ u g β ∧ KPair_d M₀ w u q ∧
      Value_d M₀ Q₀ R_Q0 Q₀ D₀ τ_rk q g β := by
    refine (hT_rk w).trans ⟨fun ⟨hwP, hsat⟩ => ?_, fun ⟨g, β, q, u, hg, hβ, hq, hku, hkw, hval⟩ => ?_⟩
    · rw [trk_spec_sat_l hM₀ZF.1] at hsat
      simp only [ρTrk, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push] at hsat
      obtain ⟨g, β, q, u, hku, hkw, hval⟩ := hsat
      obtain ⟨u', hu', q', hq', hkw'⟩ := (hProd₂ w).mp hwP
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M₀ hkw hkw'
      obtain ⟨g', hg', β', hβ', hku'⟩ := (hProd₁ u).mp hu'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M₀ hku hku'
      exact ⟨g, β, q, u, hg', hβ', hq', hku, hkw, hval⟩
    · refine ⟨(hProd₂ w).mpr ⟨u, (hProd₁ u).mpr ⟨g, hg, β, hβ, hku⟩, q, hq, hkw⟩, ?_⟩
      rw [trk_spec_sat_l hM₀ZF.1]
      simp only [ρTrk, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push]
      exact ⟨g, β, q, u, hku, hkw, hval⟩
  have hTrk_tot : ∀ g, M₀.mem g F_D0θ0 → ∃ β q u w,
      M₀.mem β α₀ ∧ U_Q0 q ∧ KPair_d M₀ u g β ∧ KPair_d M₀ w u q ∧ M₀.mem w T_rk := fun g hg => by
    obtain ⟨β_K, hβK, hrkg⟩ := (fn0_of_function_l hK₀KP hrk_fn).2.1 (e_K g) (hmemK.mp hg)
    obtain ⟨β, hβ, rfl⟩ := (he_K α₀ β_K).mp hβK
    obtain ⟨q, hqU, hval⟩ :=
      (value_truth_l O_Q0 hM₀ZF hUQ0 hUQ0_D0 e_K he_K hv_K hτrk_val g β).mpr hrkg
    obtain ⟨u, hku⟩ := I_M₀.total g β
    obtain ⟨w, hkw⟩ := I_M₀.total u q
    exact ⟨β, q, u, w, hβ, hqU, hku, hkw,
      (specTrk w).mpr ⟨g, β, q, u, hg, hβ, (hUQ0.proper q hqU).1, hku, hkw, hval⟩⟩
  have hTrk_lt : ∀ g₁ g₂ β₁ β₂ q₁ q₂ u₁ u₂ w₁ w₂ B₀,
      M₀.mem g₁ F_D0θ0 → M₀.mem g₂ F_D0θ0 →
      M₀.mem β₁ α₀ → M₀.mem β₂ α₀ →
      U_Q0 q₁ → U_Q0 q₂ → U_Q0 B₀ →
      KPair_d M₀ u₁ g₁ β₁ → KPair_d M₀ w₁ u₁ q₁ → M₀.mem w₁ T_rk →
      KPair_d M₀ u₂ g₂ β₂ → KPair_d M₀ w₂ u₂ q₂ → M₀.mem w₂ T_rk →
      (∀ x, M₀.mem x B₀ → ∀ y₁ y₂, Rd_entry_d x y₁ g₁ → Rd_entry_d x y₂ g₂ → M₀.mem y₂ y₁) →
      M₀.mem β₂ β₁ := fun g₁ g₂ β₁ β₂ q₁ q₂ u₁ u₂ w₁ w₂ B₀ hg₁ hg₂ hβ₁ hβ₂ hq₁ hq₂ hB₀
      hku₁ hkw₁ hw₁ hku₂ hkw₂ hw₂ hlt => by
    have extract : ∀ {g₀ β₀ q₀ u₀ w₀}, KPair_d M₀ u₀ g₀ β₀ → KPair_d M₀ w₀ u₀ q₀ →
        M₀.mem w₀ T_rk → U_Q0 q₀ → Rd_entry_d (e_K g₀) (e_K β₀) rk_K := by
      intro g₀ β₀ q₀ u₀ w₀ hku hkw hw hq
      obtain ⟨g', β', q', u', _, _, _, hku', hkw', hval⟩ := (specTrk w₀).mp hw
      obtain ⟨hu_eq, hq_eq⟩ := kpair_injective_l M₀ hkw hkw'
      rw [← hu_eq] at hku'
      obtain ⟨hg_eq, hβ_eq⟩ := kpair_injective_l M₀ hku hku'
      rw [← hq_eq, ← hg_eq, ← hβ_eq] at hval
      exact (value_truth_l O_Q0 hM₀ZF hUQ0 hUQ0_D0 e_K he_K hv_K hτrk_val g₀ β₀).mp ⟨q₀, hq, hval⟩
    have hrk₁ := extract hku₁ hkw₁ hw₁ hq₁
    have hrk₂ := extract hku₂ hkw₂ hw₂ hq₂
    have hPRel₂₁ : Rd_entry_d (e_K g₂) (e_K g₁) P_K := by
      refine (hPKRel (e_K g₂) (e_K g₁)).mpr ⟨hmemK.mp hg₂, hmemK.mp hg₁, e_K B₀,
        (hHK (e_K B₀)).mpr ⟨B₀, hB₀, rfl⟩, fun y hy => ?_⟩
      obtain ⟨x, hxB, rfl⟩ := (he_K B₀ y).mp hy
      have hxD : M₀.mem x D₀ := ((hQ₀ B₀).mp (hUQ0.proper B₀ hB₀).1).1 x hxB
      obtain ⟨y₁, hy₁θ, hxy₁⟩ := ((hFD0θ0 g₁).mp hg₁).2.1 x hxD
      obtain ⟨y₂, hy₂θ, hxy₂⟩ := ((hFD0θ0 g₂).mp hg₂).2.1 x hxD
      have hry : Rd_entry_d y₂ y₁ R_θ0 := (readRθ0 y₂ y₁).mpr ⟨hy₂θ, hy₁θ, by
        simpa only [BinarySchema.denote, φRθ₀, ρRθ₀, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push] using
          ⟨hy₂θ, hy₁θ, hlt x hxB y₁ y₂ hxy₁ hxy₂⟩⟩
      exact ⟨e_K y₂, hmemK.mp hy₂θ, e_K y₁, hmemK.mp hy₁θ,
        (image_entry_iff_l e_K hi_K he_K (KP.exists_pair hM₀KP) hK₀ZF.1 x y₂ g₂).mp hxy₂,
        (image_entry_iff_l e_K hi_K he_K (KP.exists_pair hM₀KP) hK₀ZF.1 x y₁ g₁).mp hxy₁,
        (image_entry_iff_l e_K hi_K he_K (KP.exists_pair hM₀KP) hK₀ZF.1 y₂ y₁ R_θ0).mp hry⟩
    have hmemE := (hrk_wr.2.2 (e_K g₁) (e_K β₁) hrk₁).2 (e_K β₂) |>.mpr
      ⟨e_K g₂, e_K β₂, hmemK.mp hg₂, hPRel₂₁, hrk₂, Or.inl rfl⟩
    exact hmemK.mpr hmemE
  let L := extension_l E₀ hE₀ZF Q_E R_QE Q_E U_QE
  have hLZFC := preserves_zfc_l O_QE hE₀ZFC hUQE
  have hLZF := ZFC.models_zf_l hLZFC
  have hLKP := ZF.modelsKP hLZF
  let I_L := kp_pair_l hLKP
  obtain ⟨j, hv_j, he_j, hi_j⟩ := check_map_l O_QE hE₀ZF hUQE hUQE_D0
  let k : M₀.Domain → L.Domain := j ∘ e₀
  have hi_k : Function.Injective k := hi_j.comp hi₀
  have he_k : ∀ a y, L.mem y (k a) ↔ ∃ c, M₀.mem c a ∧ k c = y := fun a y => by
    constructor
    · intro hy
      obtain ⟨cE, hcE, rfl⟩ := (he_j (e₀ a) y).mp hy
      obtain ⟨c, hc, rfl⟩ := (he₀ a cE).mp hcE
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (he_j (e₀ a) (k c)).mpr ⟨e₀ c, (he₀ a (e₀ c)).mpr ⟨c, hc, rfl⟩, rfl⟩
  have hmemL {x y} : E₀.mem x y ↔ L.mem (j x) (j y) := (image_member_l j hi_j he_j).symm
  have hmemLk {x y} : M₀.mem x y ↔ L.mem (k x) (k y) := hmemE₀.trans hmemL
  obtain ⟨H_QE, hHQE, _⟩ := hUQE.value_set_l hE₀ZF O_QE j fun a => by
    obtain ⟨t, ht, _, _⟩ := zf_check_l E₀ hE₀ZF hD₀QE a
    exact ⟨e₀ D₀, t, hUQE_D0, ht, hv_j a t ht⟩
  let φH₀ : UnarySchema 1 := { body := .mem .newest (.bound 1) }
  let ρH₀ : Env L 1 := (⟨Fin.elim0, fun _ => k Q₀⟩ : Env L 0).push (k Q₀)
  obtain ⟨H₀, hH₀⟩ := ZF.separation_exists_d hLZF φH₀ ρH₀ H_QE
  have specH₀ z : L.mem z H₀ ↔ ∃ q, U_Q0 q ∧ k q = z := by
    rw [hH₀ z]
    constructor
    · rintro ⟨hzH, hsat⟩
      obtain ⟨A, hUA, rfl⟩ := (hHQE z).mp hzH
      have hzk : L.mem (j A) (k Q₀) := by
        simpa only [φH₀, ρH₀, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push] using hsat
      obtain ⟨q, hqQ, hqk⟩ := (he_k Q₀ (j A)).mp hzk
      obtain rfl := hi_j hqk
      exact ⟨q, ⟨hqQ, hUA⟩, rfl⟩
    · rintro ⟨q, hqU, rfl⟩
      refine ⟨(hHQE (k q)).mpr ⟨e₀ q, hqU.2, rfl⟩, ?_⟩
      simpa only [φH₀, ρH₀, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push] using hmemLk.mp hqU.1
  let ρWit : Env L 6 := (((((⟨Fin.elim0, fun _ => j F_E⟩ : Env L 0).push (j F_E)).push
    H_QE).push (j G_E)).push (k F_D0θ0)).push H₀ |>.push (k T_rk)
  let φWit : BinarySchema 6 := {
    body := wit_rank_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest }
  have hφWit n_L β_L : φWit.denote ρWit n_L β_L ↔
      ∃ W_L A_L, L.mem A_L W_L ∧ ∃ p_L f_L,
        Rd_entry_d n_L W_L (j F_E) ∧ L.mem A_L H_QE ∧
        KPair_d L p_L n_L A_L ∧ Rd_entry_d p_L f_L (j G_E) ∧
        ∃ g_L, L.mem g_L (k F_D0θ0) ∧ ∃ Y_L, L.mem Y_L H_QE ∧
          (∀ y, L.mem y Y_L → ∀ v, Rd_entry_d y v f_L → Rd_entry_d y v g_L) ∧
          ∃ q_L, L.mem q_L H₀ ∧ ∃ u_L w_L,
            KPair_d L u_L g_L β_L ∧ KPair_d L w_L u_L q_L ∧ L.mem w_L (k T_rk) := by
    simp only [BinarySchema.denote, φWit, ρWit, wit_rank_sat_l hLZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push]
    rfl
  obtain ⟨d_L, hd_L, readDL⟩ := ZFC.uniformize_formula_l I_L hLZFC φWit ρWit (X := k ω₀) (Y := k α₀)
    (fun n_L hnL => by
      obtain ⟨n₀, hn₀ω, rfl⟩ := (he_k ω₀ n_L).mp hnL
      have hn₀E := hmemE₀.mp hn₀ω
      obtain ⟨W_E, hnWE⟩ := hSeqE.2.2.1 (e₀ n₀) hn₀E
      obtain ⟨A_E, hAEW, hUAE, _⟩ :=
        id_generic_meets_part_l hE₀ZF hQE hRQE hUQE hUQES_E (hSeqE.2.2.2.2.1 (e₀ n₀) W_E hn₀E hnWE)
      obtain ⟨p_E, hpEK⟩ := I_E₀.total (e₀ n₀) A_E
      have hpEDom : E₀.mem p_E Dom_GE :=
        (hDomGE p_E).mpr ⟨e₀ n₀, A_E, W_E, hn₀E, hnWE, hAEW, hpEK⟩
      obtain ⟨f_E, hfEF, hpf⟩ := hGfnE.2.1 p_E hpEDom
      obtain ⟨g₀, hg₀, Y_E, hUYE, hAg⟩ := ccc_gen_fn_rep_l hO₀ hM₀ZFC hUB0 hω₀ hωκ₀ hc₀
        hb₀UB0 e₀ hi₀ he₀ hv₀ hId₀ hComp₀ hθ₀ hGen₀ hQE hRQE hUQE ((hFDθE f_E).mp hfEF)
      obtain ⟨β₀, q₀, u₀, w₀, hβ₀, hq₀U, hku₀, hkw₀, hw₀Trk⟩ := hTrk_tot g₀ ((hFD0θ0 g₀).mpr hg₀)
      refine ⟨k β₀, hmemLk.mp hβ₀, (hφWit (k n₀) (k β₀)).mpr
        ⟨j W_E, j A_E, hmemL.mp hAEW, j p_E, j f_E,
          (image_entry_iff_l j hi_j he_j (KP.exists_pair hE₀KP) hLZF.1 (e₀ n₀) W_E F_E).mp hnWE,
          (hHQE (j A_E)).mpr ⟨A_E, hUAE, rfl⟩,
          image_kpair_l j he_j hpEK,
          (image_entry_iff_l j hi_j he_j (KP.exists_pair hE₀KP) hLZF.1 p_E f_E G_E).mp hpf,
          k g₀, hmemLk.mp ((hFD0θ0 g₀).mpr hg₀),
          j Y_E, (hHQE (j Y_E)).mpr ⟨Y_E, hUYE, rfl⟩,
          fun y hy v hv => ?_,
          k q₀, (specH₀ (k q₀)).mpr ⟨q₀, hq₀U, rfl⟩, k u₀, k w₀,
          image_kpair_l j he_j (image_kpair_l e₀ he₀ hku₀),
          image_kpair_l j he_j (image_kpair_l e₀ he₀ hkw₀),
          hmemLk.mp hw₀Trk⟩⟩
      obtain ⟨y₀, hy₀, rfl⟩ := (he_j Y_E y).mp hy
      obtain ⟨pr, hprK, hprf⟩ := hv
      obtain ⟨pr₀, hpr₀f, rfl⟩ := (he_j f_E pr).mp hprf
      obtain ⟨y₀', _, v₀, _, hkp₀⟩ := ((hFDθE f_E).mp hfEF).1 pr₀ hpr₀f
      obtain ⟨hyEq, rfl⟩ := kpair_injective_l L hprK (image_kpair_l j he_j hkp₀)
      have hy₀eq : y₀ = y₀' := hi_j hyEq
      subst y₀'
      exact (image_entry_iff_l j hi_j he_j (KP.exists_pair hE₀KP) hLZF.1 y₀ v₀ (e₀ g₀)).mp
        (hAg y₀ v₀ hy₀ ⟨pr₀, hkp₀, hpr₀f⟩))
  have hdL0 : Fn0_d (k ω₀) (k α₀) d_L := fn0_of_function_l hLKP hd_L
  let φImg : UnarySchema 2 := {
    body := Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
  let ρImg : Env L 2 := ((⟨Fin.elim0, fun _ => k ω₀⟩ : Env L 0).push (k ω₀)).push d_L
  obtain ⟨Img, hImg⟩ := ZF.separation_exists_d hLZF φImg ρImg (k α₀)
  have specImg u : L.mem u Img ↔ L.mem u (k α₀) ∧ ∃ n, L.mem n (k ω₀) ∧ Rd_entry_d n u d_L := by
    refine (hImg u).trans (and_congr_right fun _ => ?_)
    simp only [φImg, ρImg, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hLZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push]
    rfl
  obtain ⟨o₀, _, ho₀ω⟩ := hω₀.1.1
  obtain ⟨u₀, hu₀α, ho₀u⟩ := hdL0.2.1 (k o₀) (hmemLk.mp ho₀ω)
  obtain ⟨u₁, hu₁Img, hmin⟩ := KP.mem_minimal_exists_d hLKP ⟨u₀, (specImg u₀).mpr ⟨hu₀α, k o₀, hmemLk.mp ho₀ω, ho₀u⟩⟩
  obtain ⟨hu₁α, n_L, hnLω, hnu₁⟩ := (specImg u₁).mp hu₁Img
  obtain ⟨β₁, hβ₁α, rfl⟩ := (he_k α₀ u₁).mp hu₁α
  obtain ⟨n₀, hn₀ω, rfl⟩ := (he_k ω₀ n_L).mp hnLω
  obtain ⟨m₀, hm₀n₀, hm₀ω⟩ := hω₀.1.2 n₀ hn₀ω
  obtain ⟨u₂, hu₂α, hmu₂⟩ := hdL0.2.1 (k m₀) (hmemLk.mp hm₀ω)
  obtain ⟨β₂, hβ₂α, rfl⟩ := (he_k α₀ u₂).mp hu₂α
  have hu₂Img : L.mem (k β₂) Img := (specImg (k β₂)).mpr ⟨hu₂α, k m₀, hmemLk.mp hm₀ω, hmu₂⟩
  have unpack : ∀ n β, M₀.mem n ω₀ → M₀.mem β α₀ → Rd_entry_d (k n) (k β) d_L →
      ∃ W_E A_E f_E g₀ Y_E q₀ u₀ w₀,
        Rd_entry_d (e₀ n) W_E F_E ∧ E₀.mem A_E W_E ∧ U_QE A_E ∧
        (∃ p_E, KPair_d E₀ p_E (e₀ n) A_E ∧ Rd_entry_d p_E f_E G_E ∧ E₀.mem f_E F_EDθ) ∧
        M₀.mem g₀ F_D0θ0 ∧ U_QE Y_E ∧
        (∀ y v, E₀.mem y Y_E → Rd_entry_d y v f_E → Rd_entry_d y v (e₀ g₀)) ∧
        U_Q0 q₀ ∧ KPair_d M₀ u₀ g₀ β ∧ KPair_d M₀ w₀ u₀ q₀ ∧ M₀.mem w₀ T_rk := by
    intro n β hn hβ hnd
    have hsat := (hφWit (k n) (k β)).mp (readDL (k n) (k β) hnd)
    obtain ⟨W_L, A_L, hALWL, p_L, f_L, hnWL, hALH, hkpL, hpfL, g_L, hgLF, Y_L, hYLH, hAgL,
      q_L, hqLH, u_L, w_L, hkuL, hkwL, hwLT⟩ := hsat
    obtain ⟨A_E, hUAE, rfl⟩ := (hHQE A_L).mp hALH
    obtain ⟨Y_E, hUYE, rfl⟩ := (hHQE Y_L).mp hYLH
    obtain ⟨q₀, hq₀U, rfl⟩ := (specH₀ q_L).mp hqLH
    obtain ⟨g₀, hg₀F, rfl⟩ := (he_k F_D0θ0 g_L).mp hgLF
    obtain ⟨prF, hprFK, hprFF⟩ := hnWL
    obtain ⟨prF_E, hprF_E, rfl⟩ := (he_j F_E prF).mp hprFF
    obtain ⟨n_E, W_E, _, hkF_E⟩ := hSeqE.2.1 prF_E hprF_E
    obtain ⟨hnEq, rfl⟩ := kpair_injective_l L hprFK (image_kpair_l j he_j hkF_E)
    obtain rfl := hi_j hnEq
    have hnWE : Rd_entry_d (e₀ n) W_E F_E := ⟨prF_E, hkF_E, hprF_E⟩
    have hAEW : E₀.mem A_E W_E := hmemL.mpr hALWL
    obtain ⟨p_E, hpEK⟩ := I_E₀.total (e₀ n) A_E
    have hpLeq : p_L = j p_E := kpair_unique_l L hLZF.1 hkpL (image_kpair_l j he_j hpEK)
    subst hpLeq
    obtain ⟨prG, hprGK, hprGG⟩ := hpfL
    obtain ⟨prG_E, hprG_E, rfl⟩ := (he_j G_E prG).mp hprGG
    obtain ⟨p'_E, _, f_E, _, hkG_E⟩ := hGfnE.1 prG_E hprG_E
    obtain ⟨hpEq, rfl⟩ := kpair_injective_l L hprGK (image_kpair_l j he_j hkG_E)
    obtain rfl := hi_j hpEq
    have hpfE : Rd_entry_d p_E f_E G_E := ⟨prG_E, hkG_E, hprG_E⟩
    have hfEF : E₀.mem f_E F_EDθ := (hGfnE.bound_l hpfE).2
    have hAgE : ∀ y v, E₀.mem y Y_E → Rd_entry_d y v f_E → Rd_entry_d y v (e₀ g₀) := fun y v hy hvy =>
      (image_entry_iff_l j hi_j he_j (KP.exists_pair hE₀KP) hLZF.1 y v (e₀ g₀)).mpr
        (hAgL (j y) (hmemL.mp hy) (j v)
          ((image_entry_iff_l j hi_j he_j (KP.exists_pair hE₀KP) hLZF.1 y v f_E).mp hvy))
    obtain ⟨u₀, hku₀⟩ := I_M₀.total g₀ β
    obtain ⟨w₀, hkw₀⟩ := I_M₀.total u₀ q₀
    have huLeq : u_L = k u₀ :=
      kpair_unique_l L hLZF.1 hkuL (image_kpair_l j he_j (image_kpair_l e₀ he₀ hku₀))
    subst huLeq
    have hwLeq : w_L = k w₀ :=
      kpair_unique_l L hLZF.1 hkwL (image_kpair_l j he_j (image_kpair_l e₀ he₀ hkw₀))
    subst hwLeq
    exact ⟨W_E, A_E, f_E, g₀, Y_E, q₀, u₀, w₀, hnWE, hAEW, hUAE, ⟨p_E, hpEK, hpfE, hfEF⟩,
      hg₀F, hUYE, hAgE, hq₀U, hku₀, hkw₀, hmemLk.mpr hwLT⟩
  obtain ⟨Wn, A₁, f₁, g₀₁, Y₁, q₁, u₁', w₁', hnWn, hA₁Wn, hUA₁, ⟨pE₁, hpEK₁, hpf₁, hf₁F⟩,
    hg₀₁, hUY₁, hAg₁, hq₁U, hku₁, hkw₁, hw₁⟩ := unpack n₀ β₁ hn₀ω hβ₁α hnu₁
  obtain ⟨Wm, A₂, f₂, g₀₂, Y₂, q₂, u₂', w₂', hmWm, hA₂Wm, hUA₂, ⟨pE₂, hpEK₂, hpf₂, hf₂F⟩,
    hg₀₂, hUY₂, hAg₂, hq₂U, hku₂, hkw₂, hw₂⟩ := unpack m₀ β₂ hm₀ω hβ₂α hmu₂
  have hm₀n₀E := image_successor_l e₀ hi₀ he₀ (hEN := hE₀ZF.1) hM₀ZF.1 hm₀n₀
  have hA₂A₁ : E₀.MemberSubset A₂ A₁ :=
    part_step_subset_l hQE hRQE hUQE hSeqE (hmemE₀.mp hn₀ω) hm₀n₀E hnWn hmWm hA₁Wn hA₂Wm hUA₁ hUA₂
  obtain ⟨Z₁, hUZ₁, hZ₁A₂, hZ₁Y₁⟩ := hUQE.directed A₂ Y₁ hUA₂ hUY₁
  obtain ⟨Z_E, hUZE, hZEZ₁, hZEY₂⟩ := hUQE.directed Z₁ Y₂ hUZ₁ hUY₂
  have hZEQ := (hUQE.proper Z_E hUZE).1
  have hZEA₂ : E₀.MemberSubset Z_E A₂ := fun x hx =>
    ((hRQE Z₁ A₂).mp hZ₁A₂).2.2 x (((hRQE Z_E Z₁).mp hZEZ₁).2.2 x hx)
  have hZEY₁ : E₀.MemberSubset Z_E Y₁ := fun x hx =>
    ((hRQE Z₁ Y₁).mp hZ₁Y₁).2.2 x (((hRQE Z_E Z₁).mp hZEZ₁).2.2 x hx)
  have hZEY₂' : E₀.MemberSubset Z_E Y₂ := ((hRQE Z_E Y₂).mp hZEY₂).2.2
  let φB₀ : UnarySchema 2 := {
    body := .existsE (.existsE (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (.mem .newest (.bound 1))))) }
  let ρB₀ : Env M₀ 2 := ((⟨Fin.elim0, fun _ => g₀₁⟩ : Env M₀ 0).push g₀₁).push g₀₂
  obtain ⟨B₀, hB₀⟩ := ZF.separation_exists_d hM₀ZF φB₀ ρB₀ D₀
  have specB₀ x : M₀.mem x B₀ ↔ M₀.mem x D₀ ∧
      ∃ y₁ y₂, Rd_entry_d x y₁ g₀₁ ∧ Rd_entry_d x y₂ g₀₂ ∧ M₀.mem y₂ y₁ := by
    refine (hB₀ x).trans (and_congr_right fun _ => ?_)
    simp only [φB₀, ρB₀, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l hM₀ZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push]
  have hZEB₀ : E₀.MemberSubset Z_E (e₀ B₀) := fun z hz => by
    have hzD : E₀.mem z (e₀ D₀) := ((hQE Z_E).mp hZEQ).1 z hz
    obtain ⟨x, hxD, rfl⟩ := (he₀ D₀ z).mp hzD
    obtain ⟨y₁, _, hxy₁⟩ := ((hFDθE f₁).mp hf₁F).2.1 (e₀ x) hzD
    obtain ⟨y₂, _, hxy₂⟩ := ((hFDθE f₂).mp hf₂F).2.1 (e₀ x) hzD
    have hy₂₁ : E₀.mem y₂ y₁ := hGstepE (e₀ n₀) (e₀ m₀) Wn Wm A₁ A₂ pE₁ pE₂ f₁ f₂
      (hmemE₀.mp hn₀ω) hm₀n₀E hnWn hmWm hA₁Wn hA₂Wm hA₂A₁ hpEK₁ hpEK₂ hpf₁ hpf₂
      (e₀ x) (hZEA₂ (e₀ x) hz) y₁ y₂ hxy₁ hxy₂
    have hag₁ := hAg₁ (e₀ x) y₁ (hZEY₁ (e₀ x) hz) hxy₁
    have hag₂ := hAg₂ (e₀ x) y₂ (hZEY₂' (e₀ x) hz) hxy₂
    obtain ⟨pr₁, hprK₁, hprM₁⟩ := hag₁
    obtain ⟨pr₁₀, hpr₁₀, rfl⟩ := (he₀ g₀₁ pr₁).mp hprM₁
    obtain ⟨x₁, _, y₁', _, hkp₁₀⟩ := ((hFD0θ0 g₀₁).mp hg₀₁).1 pr₁₀ hpr₁₀
    obtain ⟨hx₁eq, rfl⟩ := kpair_injective_l E₀ hprK₁ (image_kpair_l e₀ he₀ hkp₁₀)
    obtain rfl := hi₀ hx₁eq
    obtain ⟨pr₂, hprK₂, hprM₂⟩ := hag₂
    obtain ⟨pr₂₀, hpr₂₀, rfl⟩ := (he₀ g₀₂ pr₂).mp hprM₂
    obtain ⟨x₂, _, y₂', _, hkp₂₀⟩ := ((hFD0θ0 g₀₂).mp hg₀₂).1 pr₂₀ hpr₂₀
    obtain ⟨hx₂eq, rfl⟩ := kpair_injective_l E₀ hprK₂ (image_kpair_l e₀ he₀ hkp₂₀)
    obtain rfl := hi₀ hx₂eq
    exact hmemE₀.mp ((specB₀ x).mpr ⟨hxD, y₁', y₂', ⟨pr₁₀, hkp₁₀, hpr₁₀⟩,
      ⟨pr₂₀, hkp₂₀, hpr₂₀⟩, hmemE₀.mpr hy₂₁⟩)
  have hB₀D₀ : M₀.MemberSubset B₀ D₀ := fun x hx => ((specB₀ x).mp hx).1
  have hB₀nJ : ¬ M₀.mem B₀ J₀ := fun hBJ => by
    have hIdG0_trace := (id_gen_ideal_l hE₀ZF e₀ hi₀ he₀ hId₀ hGen₀).1
    exact ((hQE Z_E).mp hZEQ).2 (hIdG0.1.2.2.1 (e₀ B₀) Z_E ((hIdG0_trace B₀ hB₀D₀).mpr hBJ) hZEB₀)
  have hB₀Q : M₀.mem B₀ Q₀ := (hQ₀ B₀).mpr ⟨hB₀D₀, hB₀nJ⟩
  have hB₀QE : E₀.mem (e₀ B₀) Q_E := (hQE (e₀ B₀)).mpr ⟨fun z hz => by
      obtain ⟨x, hx, rfl⟩ := (he₀ B₀ z).mp hz
      exact hmemE₀.mp (hB₀D₀ x hx),
    fun heJ => hB₀nJ (((id_gen_ideal_l hE₀ZF e₀ hi₀ he₀ hId₀ hGen₀).1 B₀ hB₀D₀).mp heJ)⟩
  have hUB₀ : U_Q0 B₀ := ⟨hB₀Q, hUQE.upward Z_E (e₀ B₀) hUZE hB₀QE
    ((hRQE Z_E (e₀ B₀)).mpr ⟨hZEQ, hB₀QE, hZEB₀⟩)⟩
  have hβ₂₁ : M₀.mem β₂ β₁ := hTrk_lt g₀₁ g₀₂ β₁ β₂ q₁ q₂ u₁' u₂' w₁' w₂' B₀
    hg₀₁ hg₀₂ hβ₁α hβ₂α hq₁U hq₂U hUB₀ hku₁ hkw₁ hw₁ hku₂ hkw₂ hw₂ fun x hx y₁ y₂ h₁ h₂ => by
      obtain ⟨y₁', y₂', h₁', h₂', hy'⟩ := ((specB₀ x).mp hx).2
      have hxD := ((specB₀ x).mp hx).1
      have hg₁fn := (hFD0θ0 g₀₁).mp hg₀₁
      have hg₂fn := (hFD0θ0 g₀₂).mp hg₀₂
      have hy₁ : y₁ = y₁' := hg₁fn.2.2 x hxD y₁ (hg₁fn.bound_l h₁).2 y₁' (hg₁fn.bound_l h₁').2 h₁ h₁'
      have hy₂ : y₂ = y₂' := hg₂fn.2.2 x hxD y₂ (hg₂fn.bound_l h₂).2 y₂' (hg₂fn.bound_l h₂').2 h₂ h₂'
      exact hy₁ ▸ hy₂ ▸ hy'
  exact hmin (k β₂) hu₂Img (hmemLk.mp hβ₂₁)

/-- ω-c.c. 强迫保持非平稳理想 `NS_κ` 的 precipitous 性。 -/
theorem ccc_ns_precipitous_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b NS_M : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hκ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ)
    (hNSM : Ns_ideal_d κ NS_M) (hPrec : Id_precipitous_d ω κ NS_M)
    {NS_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hNSE : Ns_ideal_d (e κ) NS_E) :
    Id_precipitous_d (e ω) (e κ) NS_E := by
  have hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have hId := ns_is_ideal_l I hZF hω hωκ hκ hNSM
  have hComp := ns_complete_l I hZFC hω hωκ hκ hNSM
  have hGen := (ccc_ns_generated_l O hZFC hU hω hωκ hc hb e hi he hv hκ hNSM hNSE).1
  exact ccc_preserves_precipitous_l O hZFC hU hω hωκ hc hb e hi he hv hId hComp hPrec hGen

/-- 由可测基数 κ 出发，经 ω-c.c. Cohen 实数强迫得到任意大连续统且同时保持 `κ`-完备非主 precipitous 理想的模型。 -/
theorem cohen_measurable_precipitous_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {κ μ : M.Domain}
    (hm : Measurable_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ) :
    ∃ ω B R J, M.IsOmega ω ∧ M.mem ω κ ∧
      Id_ideal_d κ J ∧ Id_nonprincipal_d κ J ∧ Id_complete_d κ κ J ∧ Id_precipitous_d ω κ J ∧
      ∃ O : Cond_order_d M B R B, (∃ p, M.mem p B ∧ p ≠ B) ∧
        Ccc_d M (kpair_interpretation_l M hZFC.1
          (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B ∧
        ∀ U_B, ∀ hUB : Generic_d M B R B U_B,
          Cohen_result_d O hZFC hUB ω μ ∧
          ∀ b (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B U_B).Domain),
            U_B b → Function.Injective e →
            (∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y) →
            (∀ a s, Check_d M b a s → Qval_d M B R B U_B s (e a)) →
            ∃ J_G, Id_gen_d e κ J J_G ∧ Id_ideal_d (e κ) J_G ∧
              Id_nonprincipal_d (e κ) J_G ∧ Id_complete_d (e κ) (e κ) J_G ∧
              Id_precipitous_d (e ω) (e κ) J_G := by
  have hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨ω₀, U₀, J, hω₀, hω₀κ, _, hId, hNonp, hComp, _, hPrec⟩ :=
    measurable_dual_precipitous_l I (ZFC.models_zfdc_l hZFC) hm
  obtain ⟨ω, B, R, hω, O, hp, hc, hRes⟩ := cohen_forcing_l M hZFC μ
  have hωeq : ω = ω₀ := hZF.1.eq_of_same_members ω ω₀ fun x =>
    ⟨fun hx => hω.2 ω₀ hω₀.1 x hx, fun hx => hω₀.2 ω hω.1 x hx⟩
  subst ω₀
  refine ⟨ω, B, R, J, hω, hω₀κ, hId, hNonp, hComp, hPrec, O, hp, hc, fun U_B hUB => ?_⟩
  have hcr := hRes U_B hUB
  refine ⟨hcr, fun b e hb hi he hv => ?_⟩
  have hEZFC := hcr.1
  have hEZF := ZFC.models_zf_l hEZFC
  obtain ⟨J_G, hGen⟩ := id_gen_exists_l hEZF e he κ J
  obtain ⟨_, hIdG, hNonpG⟩ := id_gen_ideal_l hEZF e hi he hId hGen
  have hCompG := ccc_gen_complete_l O hZFC hUB hω hω₀κ hc hb e hi he hv hId hComp hGen
  have hPrecG := ccc_preserves_precipitous_l O hZFC hUB hω hω₀κ hc hb e hi he hv hId hComp hPrec hGen
  exact ⟨J_G, hGen, hIdG, hNonpG hNonp, hCompG, hPrecG⟩

end YesMetaZFC.SetTheory.Ideal
