import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # §7.3 武丁反射预算基础：内部半适当语法、不可达下界构造与名称闭包函数

本文件构造 §7.3 反射预算所需的通用正则界与第一层闭合：
1. `sp_semiproper_m` / `sp_semiproper_sat_l`：`Sp_semiproper_d` 的一阶项目原公式化与满意度；
2. `budget_regular_below_eta_l`：在不可达 `η` 下为任意 `A_seed ∈ V_η` 构造满足 `θ ∈ η` 的正则基数与遗传小载体 `H_θ ∈ V_η`；
3. `budget_small_inaccessible_l`：低于 `η` 大小的力迫保留 `e η` 的不可达性（正则性 + 强极限性）；
4. `ns_array_closure_fn_l`：由 nice 名称阵列 `T_arr` 构造满足逐点闭合界的全函数 `F₀ : η → η`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u

section Helpers

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

private set_predicate Bg_chk_d / bg_chk_m (c ξ e₀) bound in M using hE :=
  ⟪check_sat_l(e₀, ξ, c)⟫

private set_predicate Bg_cl_d / bg_cl_m (y ξ κ T_arr ω) bound in M using I, hE :=
  ⟪κ ∈ y ∧ ξ ∈ y ∧ ∀ n F_n β τ, n ∈ ω → Formula.satisfies_orderedPairMem_iff(n, F_n, T_arr) →
    β ∈ ξ → Formula.satisfies_orderedPairMem_iff(β, τ, F_n) → ∃ V_y, v_sat_l(y, V_y) ∧ τ ∈ V_y⟫

private set_predicate Bg_row_d / bg_row_m (γ β F_n) bound in M using I, hE :=
  ⟪∃ W τ, Formula.satisfies_orderedPairMem_iff(β, τ, F_n) ∧ v_sat_l(γ, W) ∧ τ ∈ W⟫

private set_predicate Bg_all_d / bg_all_m (γ n T_arr ξ) bound in M using I, hE :=
  ⟪∀ F_n β τ, Formula.satisfies_orderedPairMem_iff(n, F_n, T_arr) → β ∈ ξ →
    Formula.satisfies_orderedPairMem_iff(β, τ, F_n) → ∃ W, v_sat_l(γ, W) ∧ τ ∈ W⟫

end

end Helpers

section SpSyntax

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- `Sp_semiproper_d` 的项目语言原公式编码（固定使用 `kpair_convention_l`）。 -/
set_predicate existing Sp_semiproper_d / sp_semiproper_m (ω κ A) in M using I satisfies sp_semiproper_shape_l :=
  ⟪∀ δ V R N, Formula.satisfies_isOrdinalAddition_iff(δ, κ, ω) → v_sat_l(δ, V) → smem_sat_l(R, V, N) → A ∈ V
    → (∃ C, cc_club_sat_l(ω, V, C) ∧ (∀ x ∈ C, A ∈ x → (∃ y, sp_hull_ext_sat_l(ω, κ, R, V, N, A, x, y))))⟫

end

theoremₛ sp_semiproper_sat_l {M : Structure.{u}} (hE : Extensional M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) {d} (ρ : Env M d) (ω κ A : Term d) :
    Formula.satisfies ρ (sp_semiproper_m ω κ A) ↔
      Sp_semiproper_d (kpair_interpretation_l M hE hP) (ω.eval ρ) (κ.eval ρ) (A.eval ρ) :=
  sp_semiproper_shape_l (kpair_interpretation_l M hE hP) hE ρ ω κ A

end SpSyntax

section BelowEtaCardinals

/-- 在不可达基数 `η` 下，为任意遗传小种子 `A_seed ∈ V_η` 构造满足 `θ ∈ η`、`ω ∈ θ` 的正则基数 `θ`
    及其遗传载体 `H_θ`，并使 `A_seed ∈ H_θ` 且 `H_θ ∈ V_η`。 -/
theoremₛ budget_regular_below_eta_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω η V_η A_seed : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hSeedV : M.mem A_seed V_η) :
    ∃ θ H_θ, M.mem θ η ∧ M.mem ω θ ∧
      M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) θ ∧
      H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) θ H_θ ∧
      M.mem A_seed H_θ ∧ M.mem H_θ V_η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hHη := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  obtain_dep ⟨T_A, μ_A, hTA, hμA, hTA_le⟩ := (hHη A_seed).mp hSeedV
  obtain_dep ⟨μ₁, hμ₁η, hμ₁Inf, hωμ₁, hμA_le⟩ := ZF.common_cardinal_l I hZF hRegη.isCardinal.1 hωη hωη hμA
  obtain ⟨θ, hθ⟩ := ZF.exists_hartogsNumber hZF I μ₁
  have hθReg : M.IsRegularCardinal I θ := by balance [ZFC.hartogs_regular_l]
  have hμ₁_ord := hRegη.isCardinal.1.mem hμ₁η
  have hμ₁θ : M.mem μ₁ θ := (hθ.2 μ₁ hμ₁_ord).mpr (ZF.exists_inclusionInjection hZF I fun _ h => h)
  have hωθ : M.mem ω θ := (hθ.2 ω (hω.isOrdinal hKP)).mpr hωμ₁
  letₛ P₁ := ⟪𝒫(μ₁)⟫
  have hP₁V : M.mem P₁ V_η := by balance [v_power_mem_l, ZF.v_ordinal_mem_l, hRegη.isLimitOrdinal]
  obtain_dep ⟨ν₀, hν₀η, hPν₀⟩ := ZF.hmem_size_l I hZF ((hHη P₁).mp hP₁V)
  obtain_dep ⟨lam₀, g, hlam₀η, hlam₀Card, hBij⟩ := ZF.small_enumeration_l I hZF hRegη.isCardinal hν₀η hPν₀
  have hθη : M.mem θ η := by
    rcases KP.ordinal_trichotomy_l hKP hθReg.isCardinal.1 hlam₀Card.1 with rfl | hθl | hlθ
    · exact hlam₀η
    · balance [hRegη.isCardinal.1.transitive]
    · exfalso
      have hlμ₁ := (hθ.2 lam₀ (hRegη.isCardinal.1.mem hlam₀η)).mp hlθ
      letₛ fP := ⟪invₛ(g)⟫ via hBij
      obtain_dep ⟨gL, hgL⟩ := hlμ₁
      exact (ZF.cardinalLess_powerSet hZF I hP₁).2
        (ZF.equinumerous_of_cardinalLessOrEqual hZF I
          (ZF.cardinalLess_powerSet hZF I hP₁).1
          (ZF.exists_compositionInjection hZF I hfP.1 hgL))
  obtain ⟨H_θ, hHθ⟩ := ZF.h_exists_l I hZF hθReg.isCardinal
  obtain_dep ⟨F_T, hFT⟩ := hTA_le
  obtain ⟨F_μ, hFμ⟩ := hμA_le
  have hSeedH : M.mem A_seed H_θ := (hHθ A_seed).mpr
    ⟨T_A, μ₁, hTA, hμ₁θ, by balance [ZF.exists_compositionInjection]⟩
  obtain ⟨V_θ, hVθ⟩ := ZF.v_exists_l I hZF hθReg.isCardinal.1
  have hHθ_sub : M.MemberSubset H_θ V_θ := fun x hx => by
    obtain_dep ⟨T_x, μ_x, hTx, hμx, hTx_le⟩ := (hHθ x).mp hx
    balance [ZF.rk_transitive_bound_l, hTx.1, hθReg.isCardinal, hTx.2.1]
  have hVθV : M.mem V_θ V_η :=
    (ZF.v_unfold_l I hZF hVη V_θ).mpr ⟨θ, V_θ, hθη, hVθ, fun _ h => h⟩
  exact_pack ⟨θ, H_θ, hθη, hωθ, hθReg, hHθ, hSeedH, (by balance [v_subset_mem_l])⟩

/-- 大小落入 `V_η` 中的力迫 `B`（带有极小/空顶条件 `e₀`）保持 `e η` 的不可达性（正则 + 强极限），
    从而 `e η` 处仍有 `H(e η) = V_{e η}`，且 `V_{e η}` 中的每个对象都由 `e μ` (`μ ∈ η`) 控界。 -/
theoremₛ budget_small_inaccessible_l .. (hZFC)
    {ω η V_η B R z e₀}
    (hω hωη hRegη hStrη hVη)
    (hBV : M.mem B V_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B)
    (O : Cond_order_d M B R z)
    {G} (hG : Generic_d M B R z G) (he₀G : G e₀)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B R z G
    let hEZFC := preserves_zfc_l O hZFC hG
    let J := kpair_interpretation_l E hEZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEZFC)))
    E.IsOmega (e ω) ∧ E.mem (e ω) (e η) ∧ E.IsRegularCardinal J (e η) ∧
    E.IsStrongLimitCardinal J (e η) ∧
    ∀ V_E, V_d J (e η) V_E → H_d J (e η) V_E ∧
      ∀ X_E, E.mem X_E V_E → ∃ μ, M.mem μ η ∧ E.CardinalLessOrEqual J X_E (e μ) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z G
  have hEZFC := preserves_zfc_l O hZFC hG
  have hEZF := ZFC.models_zf_l hEZFC
  have hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hEZFC.1 (KP.exists_pair hEKP)
  have hHη := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  obtain_dep ⟨μ_B, hμBη, hBμ⟩ := ZF.hmem_size_l I hZF ((hHη B).mp hBV)
  have hEω : E.IsOmega (e ω) := by balance [image_omega_kp_l]
  have hEωη : E.mem (e ω) (e η) := (image_member_l e hi he).mpr hωη
  have hEReg : E.IsRegularCardinal J (e η) := by balance [small_regular_l]
  have hEStr : E.IsStrongLimitCardinal J (e η) := by
    refine ⟨hEReg.isCardinal, fun α hαE P_E hPE => ?_⟩
    obtain ⟨β, hβη, rfl⟩ := (he η α).mp hαE
    have hβOrd := hRegη.isCardinal.1.mem hβη
    letₛ Pow_β := ⟪𝒫((β × B as Prod_β))⟫ using I
    have hProdV : M.mem Prod_β V_η := by
      have hβV := ZF.v_ordinal_mem_l I hZF hVη hβη
      obtain_dep ⟨Y, hYV, hβY, hBY⟩ := v_joint_bound_l I hVη hβV hBV
      refine v_relation_mem_l I hVη hRegη.isLimitOrdinal hYV fun p hp => ?_
      obtain_dep ⟨ξ, hξβ, q, hqB, hCode⟩ := (hProd_β p).mp hp
      exact ⟨ξ, hβY ξ hξβ, q, hBY q hqB, (prep_kpair_iff_l hZF.1 I p ξ q).mp hCode⟩
    have hPowβV : M.mem Pow_β V_η := by balance [v_power_mem_l, hRegη.isLimitOrdinal]
    obtain_dep ⟨μ_P, hμPη, hPowμ⟩ := ZF.hmem_size_l I hZF ((hHη Pow_β).mp hPowβV)
    let ρChk : Env M 1 := (⟨Fin.elim0, fun _ => e₀⟩ : Env M 0).push e₀
    let φChk : BinarySchema 1 := { code := closedₛ bg_chk_m }
    have hChkSat ξ c_ξ : φChk.denote ρChk ξ c_ξ ↔ Check_d M e₀ ξ c_ξ :=
      readₛ bg_chk_sat_l hZF.1 ((ρChk.push ξ).push c_ξ)
    obtain_dep ⟨Chk_β, hChkFn, hChk_spec⟩ := ZFC.uniformize_formula_l I hZFC φChk ρChk (X := β) (Y := V_η) (fun ξ hξ => by
      obtain_dep ⟨c_ξ, hc_ξ, _, _⟩ := zf_check_l M hZF he₀B ξ
      have hcV : M.mem c_ξ V_η := by balance [lcoll_check_v_mem_l, hRegη.isCardinal.1.transitive]
      exact ⟨c_ξ, hcV, (hChkSat ξ c_ξ).mpr hc_ξ⟩)
    have hChk_read ξ c_ξ (hMem : M.PairMember I ξ c_ξ Chk_β) : M.mem ξ β ∧ Check_d M e₀ ξ c_ξ :=
      ⟨hChkFn.input_mem_of_pairMember hMem, (hChkSat ξ c_ξ).mp (hChk_spec ξ c_ξ hMem)⟩
    letₛ Checks_img := ⟪ranₛ(Chk_β)⟫
    have hS₀_memB {S₀ ξ q} (hS₀ : M.mem S₀ Pow_β) (hSq : M.PairMember I ξ q S₀) : M.mem q B := by
      obtain_dep ⟨p, hKp, hpS₀⟩ := hSq
      obtain_dep ⟨_, _, q', hq'B, hCode⟩ := (hProd_β p).mp ((hPow_β S₀).mp hS₀ p hpS₀)
      exact (kpair_injective_l M hKp ((prep_kpair_iff_l hZF.1 I p _ q').mp hCode)).2 ▸ hq'B
    obtainₛ R_S, hRS_spec, F_RS, hFRS_fn, hFRS_read := ⟪S₀ ∈ Pow_β ↦ n₀ |
      (∀ w ∈ n₀, ∃ ξ q c_ξ, ξ ∈ β ∧ ⟨ξ, q⟩[_] ∈ S₀ ∧ ⟨ξ, c_ξ⟩[_] ∈ Chk_β ∧ KPair_d(w, c_ξ, q)) ∧ (∀ ξ q, ξ ∈ β → q ∈ B → ⟨ξ, q⟩[_] ∈ S₀ → ∃ c_ξ, ⟨ξ, c_ξ⟩[_] ∈ Chk_β ∧ Entry_d(c_ξ, q, n₀))⟫ using I
    case total =>
      intro S₀ _
      letₛ CxB := ⟪Checks_img × B⟫ using I
      letₛ n₀ := ⟪w ∈ CxB | ∃ ξ q c_ξ, ⟨ξ, q⟩[_] ∈ S₀ ∧ ⟨ξ, c_ξ⟩[_] ∈ Chk_β ∧ KPair_d(w, c_ξ, q)⟫ using I
      refine ⟨n₀, ⟨fun w hw => ?_, fun ξ q hξβ hqB hS => ?_⟩⟩
      · obtain_dep ⟨_, ξ, q, c_ξ, hS, hC, hKw⟩ := (hn₀ w).mp hw
        exact_pack ⟨ξ, q, c_ξ, (hChk_read ξ c_ξ hC).1, hS, hC, hKw⟩
      · obtain_dep ⟨c_ξ, _, hξc⟩ := hChkFn.2.2 ξ hξβ
        obtain_dep ⟨w, hKw⟩ := I.total c_ξ q
        have hwC : M.mem w CxB :=
          (hCxB w).mpr ⟨c_ξ, (hChecks_img c_ξ).mpr ⟨ξ, hξc⟩, q, hqB, (prep_kpair_iff_l hZF.1 I w c_ξ q).mpr hKw⟩
        exact ⟨c_ξ, hξc, w, hKw, (hn₀ w).mpr ⟨hwC, ξ, q, c_ξ, hS, hξc, hKw⟩⟩
    case unique =>
      intro S₀ hS₀ n₁ n₂ h1 h2
      have hSubRS {na nb}
          (ha : ∀ w, M.mem w na → ∃ ξ q c_ξ, M.mem ξ β ∧ M.PairMember I ξ q S₀ ∧ M.PairMember I ξ c_ξ Chk_β ∧ KPair_d M w c_ξ q)
          (hb : ∀ ξ q, M.mem ξ β → M.mem q B → M.PairMember I ξ q S₀ → ∃ c_ξ, M.PairMember I ξ c_ξ Chk_β ∧ Entry_d M c_ξ q nb) :
          M.MemberSubset na nb := fun w hw => by
        obtain_dep ⟨ξ, q, c_ξ, hξ, hSq, hCc, hKw⟩ := ha w hw
        obtain_dep ⟨c', hCc', w', hKw', hw'⟩ := hb ξ q hξ (hS₀_memB hS₀ hSq) hSq
        have hEqC := hChkFn.1.2 ξ c_ξ c' hCc hCc'
        subst c'
        exact (kpair_unique_l M hZF.1 hKw hKw') ▸ hw'
      exact hZF.1.eq_of_same_members n₁ n₂ fun w => ⟨fun hw => hSubRS h1.1 h2.2 w hw, fun hw => hSubRS h2.1 h1.2 w hw⟩
    have hFRS_surj : M.IsSetSurjectiveOnto I F_RS Pow_β R_S := fun n₀ hn₀ => by
      obtain_dep ⟨S₀, hS₀, hNS⟩ := (hRS_spec n₀).mp hn₀
      exact ⟨S₀, hS₀, (hFRS_read S₀ n₀).mpr ⟨hS₀, hNS⟩⟩
    obtain_dep ⟨f_RS_le, hf_RS_le⟩ := ZFC.surjection_bound_l I hZFC hFRS_fn hFRS_surj
    letₛ S_all := ⟪R_S ∪ Checks_img⟫
    have hSall_supp : Supp_d M B S_all := fun t ht p hp => by
      rcases (hS_all t).mp ht with htR | htC
      · obtain_dep ⟨S₀, hS₀, hNS⟩ := (hRS_spec t).mp htR
        obtain_dep ⟨ξ, q, c_ξ, _, hSq, hCc, hKp⟩ := hNS.1 p hp
        exact ⟨c_ξ, q, hKp, (hS_all c_ξ).mpr (Or.inr ((hChecks_img c_ξ).mpr ⟨ξ, hCc⟩)), hS₀_memB hS₀ hSq⟩
      · obtain ⟨ξ, hξc⟩ := (hChecks_img t).mp htC
        obtain ⟨hξβ, hChkξ⟩ := hChk_read ξ t hξc
        obtain_dep ⟨y, s, hyξ, hsChk, hKp⟩ := (check_mem_l M hZF.1 (check_ind_l M hZF) hChkξ p).mp hp
        obtain_dep ⟨c_y, _, hycy⟩ := hChkFn.2.2 y (hβOrd.transitive ξ hξβ y hyξ)
        have hc_y_eq : s = c_y := by
          balance [check_unique_l, check_ind_l, (hChk_read y c_y hycy).2, hZF.1]
        subst s
        exact ⟨c_y, e₀, hKp, (hS_all c_y).mpr (Or.inr ((hChecks_img c_y).mpr ⟨y, hycy⟩)), he₀B⟩
    have hName_S : ∀ n₀, M.mem n₀ R_S → Name_d M B n₀ := fun n₀ hn₀ =>
      ⟨S_all, (hS_all n₀).mpr (Or.inl hn₀), hSall_supp⟩
    have hP_names : ∀ Y, E.mem Y P_E → ∃ n_Y, M.mem n_Y R_S ∧ Qval_d M B R z G n_Y Y := by
      intro Y hYPE
      have hYβ : E.MemberSubset Y (e β) := (hPE Y).mp hYPE
      obtain_dep ⟨τ_Y, _, hτY_val⟩ := value_name_l (M := M) (B := B) (R := R) (z := z) (U := G) Y
      letₛ S_Y := ⟪p ∈ Prod_β |
        ∃ ξ q c_ξ, KPair_d(p, ξ, q) ∧ ⟨ξ, c_ξ⟩[_] ∈ Chk_β ∧ Mem_force_d(B, R, z, q, c_ξ, τ_Y)⟫ using I
      have hSY_pow : M.mem S_Y Pow_β := (hPow_β S_Y).mpr fun p hp => ((hS_Y p).mp hp).1
      obtain_dep ⟨n_Y, hnY_RS, hnY_read⟩ := hFRS_fn.2.2 S_Y hSY_pow
      obtain_dep ⟨_, hY_a, hY_b⟩ := (hFRS_read S_Y n_Y).mp hnY_read
      have hnY_name : Name_d M B n_Y := hName_S n_Y hnY_RS
      obtain_dep ⟨V_nY, hnY_val⟩ := name_value_l (M := M) (B := B) (R := R) (z := z) (U := G) hnY_name
      have hV_eq : V_nY = Y := hEZF.1.eq_of_same_members V_nY Y fun w => by
        constructor
        · intro hw
          obtain_dep ⟨s, q, ⟨p₀, hKp₀, hp₀n⟩, hqG, hsw⟩ := (qval_mem_l O hZF hG hnY_val).mp hw
          obtain_dep ⟨ξ, q', c_ξ, hξβ, ⟨p₁, hKp₁, hp₁S⟩, hCc, hKp₀'⟩ := hY_a p₀ hp₀n
          obtain ⟨hs_eq, rfl⟩ := kpair_injective_l M hKp₀ hKp₀'
          subst s
          obtain_dep ⟨_, ξ₁, q₁, c₁, hKp₁', hCc₁, hMF⟩ := (hS_Y p₁).mp hp₁S
          obtain ⟨hξ_eq, hq_eq⟩ := kpair_injective_l M hKp₁ hKp₁'
          subst ξ₁ q₁
          have hcEq := hChkFn.1.2 ξ c_ξ c₁ hCc hCc₁
          subst c₁
          have hChkξ := (hChk_read ξ c_ξ hCc).2
          have hw_eq : w = e ξ := by balance [qval_unique_l, hv]
          rw [hw_eq]
          exact (qval_mem_forcing_l O hZF hG (hv ξ c_ξ hChkξ) hτY_val).mp ⟨q, hqG, hMF⟩
        · intro hw
          obtain ⟨ξ, hξβ, rfl⟩ := (he β w).mp (hYβ w hw)
          obtain_dep ⟨c_ξ, _, hcMem⟩ := hChkFn.2.2 ξ hξβ
          have hChkξ := (hChk_read ξ c_ξ hcMem).2
          obtain_dep ⟨q, hqG, hMF⟩ := (qval_mem_forcing_l O hZF hG (hv ξ c_ξ hChkξ) hτY_val).mpr hw
          have hqB : M.mem q B := hMF.1
          obtain ⟨p₁, hKp₁⟩ := I.total ξ q
          have hp₁Prod : M.mem p₁ Prod_β := (hProd_β p₁).mpr ⟨ξ, hξβ, q, hqB, (prep_kpair_iff_l hZF.1 I p₁ ξ q).mpr hKp₁⟩
          have hp₁S : M.mem p₁ S_Y := (hS_Y p₁).mpr ⟨hp₁Prod, ξ, q, c_ξ, hKp₁, hcMem, hMF⟩
          obtain_dep ⟨c', hc', hEntry⟩ := hY_b ξ q hξβ hqB ⟨p₁, hKp₁, hp₁S⟩
          have hcEq := hChkFn.1.2 ξ c' c_ξ hc' hcMem
          subst c'
          exact (qval_mem_l O hZF hG hnY_val).mpr ⟨c_ξ, q, hEntry, hqG, hv ξ c_ξ hChkξ⟩
      exact ⟨n_Y, hnY_RS, hV_eq ▸ hnY_val⟩
    obtain_dep ⟨V_map, _, hVmap_spec⟩ := support_values_l (O := O) hZF hG he₀B hSall_supp e hv
    letₛ dom_map := ⟪x ∈ (e R_S) | ∃ Y ∈ P_E, entry_sat_l(x, Y, V_map)⟫
    obtainₛ F_map, hF_fn, hF_read := ⟪x ∈ dom_map ↦ Y ∈ P_E | Y ∈ P_E ∧ Entry_d(x, Y, V_map)⟫ using J
    case unique =>
      intro x _ Y₁ Y₂ h1 h2
      obtain_dep ⟨_, hEnt1⟩ := h1
      obtain_dep ⟨_, hEnt2⟩ := h2
      obtain_dep ⟨s₁, _, hs₁, hQ1⟩ := (hVmap_spec x Y₁).mp hEnt1
      obtain_dep ⟨s₂, _, hs₂, hQ2⟩ := (hVmap_spec x Y₂).mp hEnt2
      obtain rfl := hi (hs₁.trans hs₂.symm)
      balance [qval_unique_l]
    have hF_surj : E.IsSetSurjectiveOnto J F_map dom_map P_E := fun Y hYP => by
      obtain_dep ⟨n_Y, hnY_RS, hQ⟩ := hP_names Y hYP
      have hEnt : Entry_d E (e n_Y) Y V_map :=
        (hVmap_spec (e n_Y) Y).mpr ⟨n_Y, (hS_all n_Y).mpr (Or.inl hnY_RS), rfl, hQ⟩
      have hxDom : E.mem (e n_Y) dom_map :=
        (hdom_map (e n_Y)).mpr ⟨(image_member_l e hi he).mpr hnY_RS, Y, hYP, hEnt⟩
      exact ⟨e n_Y, hxDom, (hF_read (e n_Y) Y).mpr ⟨hxDom, ⟨hYP, hEnt⟩⟩⟩
    obtain ⟨g₁, hg₁⟩ := ZFC.surjection_bound_l J hEZFC hF_fn hF_surj
    letₛ g₂ := ⟪dom_map ↪ (e R_S)⟫ using J via (fun x hx => ((hdom_map x).mp hx).1)
    obtain_dep ⟨f_Pow_le, hf_Pow_le⟩ := hPowμ
    have hE_RS_Pow := image_injection_l (hEN := hEZFC.1) (hPN := KP.exists_pair hEKP) e hi he hf_RS_le
    have hE_Pow_μ := image_injection_l (hEN := hEZFC.1) (hPN := KP.exists_pair hEKP) e hi he hf_Pow_le
    have hμPE : E.mem (e μ_P) (e η) := (he η (e μ_P)).mpr ⟨μ_P, hμPη, rfl⟩
    letₛ g₃ := ⟪(e μ_P) ↪ (e η)⟫ using J via (hEReg.isCardinal.1.transitive (e μ_P) hμPE)
    obtainₛ g₁₂, hg₁₂ := ⟪g₂ ∘ g₁⟫ via hg₁, hg₂
    obtain_dep ⟨gRS, hgRS⟩ := ZF.exists_compositionInjection hEZF J hE_RS_Pow hE_Pow_μ
    have hP_le_μ : E.CardinalLessOrEqual J P_E (e μ_P) :=
      ZF.exists_compositionInjection hEZF J hg₁₂ hgRS
    obtain ⟨m₁, hm₁⟩ := hP_le_μ
    have hP_le_η : E.CardinalLessOrEqual J P_E (e η) := by balance [ZF.exists_compositionInjection]
    refine ⟨hP_le_η, fun hηP => ?_⟩
    obtain ⟨m₀, hm₀⟩ := hηP.symm hEZF J
    balance [ZF.cardinal_not_le_member_l, ZF.exists_compositionInjection, hm₀.1, hEReg.isCardinal]
  refine ⟨hEω, hEωη, hEReg, hEStr, fun V_E hVE => ?_⟩
  have hHE : H_d J (e η) V_E := by balance [ZFC.inaccessible_hereditary_l]
  refine ⟨hHE, fun X_E hXE => ?_⟩
  obtain_dep ⟨μ_E, hμE, hXle⟩ := ZF.hmem_size_l J hEZF ((hHE X_E).mp hXE)
  obtain ⟨μ, hμη, rfl⟩ := (he η μ_E).mp hμE
  exact ⟨μ, hμη, hXle⟩

end BelowEtaCardinals

section ArrayClosureFn

/-- 给定 nice 名称阵列 `T_arr`，构造递增闭合函数 `F₀ : η → η`，使得对任意 `ξ ∈ η`，
    映射值 `y = F₀(ξ)` 满足 `κ ∈ y`、`ξ ∈ y`，且 `T_arr` 在所有行 `n ∈ ω` 与所有指标 `β ∈ ξ` 上的名称 `τ`
    都落入 `V_y`，从而同步保持 `Lcoll_nice_sub_d M e₀ κ B_y τ` 与 `Name_d M B_y τ`。 -/
theoremₛ ns_array_closure_fn_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η e₀ B_η R_η T_arr : M.Domain}
    (hωη : M.mem ω η) (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hArr : Ns_nice_array_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η V_η e₀ B_η R_η T_arr) :
    ∃ F₀, M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F₀ η η ∧
      ∀ ξ, M.mem ξ η → ∀ y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ y F₀ →
        M.mem κ y ∧ M.mem ξ y ∧
        ∀ n F_n β τ, M.mem n ω → M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n F_n T_arr →
          M.mem β ξ → M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) β τ F_n →
          ∀ V_y B_y R_y,
            V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) y V_y →
            Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ y B_y R_y →
            M.mem τ V_y ∧ Lcoll_nice_sub_d M e₀ κ B_y τ ∧ Name_d M B_y τ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hOrdη := hRegη.isCardinal.1
  let ρCl : Env M 3 := (((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push T_arr).push κ
  let φCl : BinarySchema 3 := { code := closedₛ bg_cl_m }
  have hφCl_sat ξ y : φCl.denote ρCl ξ y ↔ Bg_cl_d I y ξ κ T_arr ω :=
    readₛ bg_cl_sat_l I hZF.1 ((ρCl.push ξ).push y)
  obtain_dep ⟨F₀, hF₀_fn, hF₀_spec⟩ := ZFC.uniformize_formula_l I hZFC φCl ρCl (X := η) (Y := η) (by
    intro ξ hξη
    have hRow_step : ∀ n, M.mem n ω → ∃ γ_n, M.mem γ_n η ∧
        ∀ F_n β τ, M.PairMember I n F_n T_arr → M.mem β ξ → M.PairMember I β τ F_n →
          ∃ W, V_d I γ_n W ∧ M.mem τ W := by
      intro n hnω
      obtain_dep ⟨F_n, hnFn⟩ := (hArr.2.1 n).mp hnω
      have hFnProp := hArr.2.2.2.2 n F_n hnFn
      let ρRow : Env M 1 := (⟨Fin.elim0, fun _ => F_n⟩ : Env M 0).push F_n
      let ψRow : BinarySchema 1 := { code := closedₛ bg_row_m }
      have hψRow β γ : ψRow.denote ρRow β γ ↔ Bg_row_d I γ β F_n :=
        readₛ bg_row_sat_l I hZF.1 ((ρRow.push β).push γ)
      obtain_dep ⟨G_n, hGn, hGn_spec⟩ := ZFC.uniformize_formula_l I hZFC ψRow ρRow (X := ξ) (Y := η) (by
        intro β hβξ
        have hβη := hOrdη.transitive ξ hξη β hβξ
        obtain ⟨τ, hβτ⟩ := (hFnProp.2.1 β).mp hβη
        obtain_dep ⟨γ, W, hγη, hW, hτW⟩ := (ZF.v_limit_mem_l I hZF hVη hRegη.isLimitOrdinal.2.2 τ).mp (hFnProp.2.2.1 β τ hβτ).2
        exact ⟨γ, hγη, (hψRow β γ).mpr ⟨W, τ, hβτ, hW, hτW⟩⟩)
      letₛ R_n := ⟪ranₛ(G_n)⟫
      obtain_dep ⟨γ₀, hγ₀η, hBound_n⟩ := (hRegη.range_bounded_of_domain_mem hZF I hξη hGn hR_n).exists_bound
      obtain_dep ⟨γ_n, hγnη, hγlt⟩ := hRegη.isLimitOrdinal.2.2 γ₀ hγ₀η
      obtain_dep ⟨W_n, hWn⟩ := ZF.v_exists_l I hZF (hOrdη.mem hγnη)
      refine ⟨γ_n, hγnη, fun F' β τ hnF' hβξ hβτ => ?_⟩
      obtain rfl := hArr.1.2 n F' F_n hnF' hnFn
      obtain_dep ⟨γ, _, hβγ⟩ := hGn.2.2 β hβξ
      obtain_dep ⟨W, τ', hβτ', hW, hτW⟩ := (hψRow β γ).mp (hGn_spec β γ hβγ)
      obtain rfl := hFnProp.1.2 β τ τ' hβτ hβτ'
      have hγ_mem : M.mem γ γ_n := (hBound_n γ ((hR_n γ).mpr ⟨β, hβγ⟩)).elim
        (fun e => e ▸ hγlt) (fun hlt => (hOrdη.mem hγnη).transitive γ₀ hγlt γ hlt)
      exact ⟨W_n, hWn, ZF.v_mono_l I hZF hW hWn ((hOrdη.mem hγnη).transitive γ hγ_mem) τ hτW⟩
    let ρAll : Env M 2 := ((⟨Fin.elim0, fun _ => ξ⟩ : Env M 0).push ξ).push T_arr
    let φAll : BinarySchema 2 := { code := closedₛ bg_all_m }
    have hφAll n γ : φAll.denote ρAll n γ ↔ Bg_all_d I γ n T_arr ξ :=
      readₛ bg_all_sat_l I hZF.1 ((ρAll.push n).push γ)
    obtain_dep ⟨G_all, hGall, hGall_spec⟩ := ZFC.uniformize_formula_l I hZFC φAll ρAll (X := ω) (Y := η) (by
      intro n hnω
      obtain_dep ⟨γ_n, hγnη, hSpec⟩ := hRow_step n hnω
      exact ⟨γ_n, hγnη, (hφAll n γ_n).mpr hSpec⟩)
    letₛ R_all := ⟪ranₛ(G_all)⟫
    obtain_dep ⟨γ_max, hγmax_η, hBound_all⟩ :=
      (hRegη.range_bounded_of_domain_mem hZF I hωη hGall hR_all).exists_bound
    have h_two_max {a b : M.Domain} (ha : M.mem a η) (hb : M.mem b η) :
        ∃ c, M.mem c η ∧ (a = c ∨ M.mem a c) ∧ (b = c ∨ M.mem b c) := by
      rcases KP.ordinal_trichotomy_l hKP (hOrdη.mem ha) (hOrdη.mem hb) with rfl | hab | hba
      · exact ⟨a, ha, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr hab, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inl rfl, Or.inr hba⟩
    obtain_dep ⟨m₁, hm₁η, hκm₁, hξm₁⟩ := h_two_max hκη hξη
    obtain_dep ⟨m₂, hm₂η, hm₁m₂, hγm₂⟩ := h_two_max hm₁η hγmax_η
    obtain_dep ⟨y, hyη, hm₂y⟩ := hRegη.isLimitOrdinal.2.2 m₂ hm₂η
    have hy_ord := hOrdη.mem hyη
    have hLeTrans {a b} (hab : a = b ∨ M.mem a b) (hb : M.mem b y) : M.mem a y :=
      hab.elim (fun e => e ▸ hb) (fun h => hy_ord.transitive b hb a h)
    have hm₁y := hLeTrans hm₁m₂ hm₂y
    obtain_dep ⟨V_y, hVy⟩ := ZF.v_exists_l I hZF hy_ord
    refine ⟨y, hyη, (hφCl_sat ξ y).mpr ⟨hLeTrans hκm₁ hm₁y, hLeTrans hξm₁ hm₁y, fun n F_n β τ hnω hnFn hβξ hβτ => ?_⟩⟩
    obtain_dep ⟨γ_n, _, hnγn⟩ := hGall.2.2 n hnω
    obtain_dep ⟨W, hW, hτW⟩ := (hφAll n γ_n).mp (hGall_spec n γ_n hnγn) F_n β τ hnFn hβξ hβτ
    have hγn_y := hLeTrans (hBound_all γ_n ((hR_all γ_n).mpr ⟨n, hnγn⟩)) (hLeTrans hγm₂ hm₂y)
    exact ⟨V_y, hVy, ZF.v_mono_l I hZF hW hVy (hy_ord.transitive γ_n hγn_y) τ hτW⟩)
  refine ⟨F₀, hF₀_fn, fun ξ hξη y hξy => ?_⟩
  obtain_dep ⟨hκy, hξy', hClose⟩ := (hφCl_sat ξ y).mp (hF₀_spec ξ y hξy)
  have hyη := hF₀_fn.output_mem_of_pairMember hξy
  have hyOrd := hOrdη.mem hyη
  refine ⟨hκy, hξy', fun n F_n β τ hnω hnFn hβξ hβτ V_y B_y R_y hVy hColy => ?_⟩
  obtain_dep ⟨V', hV', hτV'⟩ := hClose n F_n β τ hnω hnFn hβξ hβτ
  have hτVy : M.mem τ V_y := (ZF.v_unique_l I hZF hV' hVy) ▸ hτV'
  have hNice_η : Lcoll_nice_sub_d M e₀ κ B_η τ :=
    ((hArr.2.2.2.2 n F_n hnFn).2.2.1 β τ hβτ).1
  have hNice_y : Lcoll_nice_sub_d M e₀ κ B_y τ := by balance [lcoll_nice_sub_from_v_mem_l]
  have he₀By : M.mem e₀ B_y := (hColy.1 e₀).mpr
    ⟨⟨fun _ hp => False.elim (hArr.2.2.1 _ hp), fun _ _ _ ⟨p, _, hp⟩ => False.elim (hArr.2.2.1 p hp)⟩,
     fun _ _ ⟨p, _, hp⟩ => False.elim (hArr.2.2.1 p hp),
     ZF.exists_inclusionInjection hZF I fun x hx => False.elim (hArr.2.2.1 x hx)⟩
  exact ⟨hτVy, hNice_y, (by balance [lcoll_nice_sub_name_l])⟩

end ArrayClosureFn

end YesMetaZFC.SetTheory.Pmax.Prep
