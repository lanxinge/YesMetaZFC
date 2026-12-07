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

private theorem bg_eval_const {M : Structure.{u}} {d : Nat} (a : M.Domain) (k : Fin d) :
    Definitional.Term.eval (⟨fun _ => a, fun _ => a⟩ : Env M d) (.bound k) = a := rfl

private theorem bg_eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem bg_eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private theorem bg_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (p a b : M.Domain) :
    I.Codes p a b ↔ KPair_d M p a b := by
  let σ : Env M 3 := ((⟨fun _ => p, fun _ => p⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private noncomputable def bg_weaken5 {n} (t : Term n) : Term (n + 5) := t.weaken.weaken.weaken.weaken.weaken
private noncomputable def bg_weaken6 {n} (t : Term n) : Term (n + 6) := t.weaken.weaken.weaken.weaken.weaken.weaken
private noncomputable def bg_weaken7 {n} (t : Term n) : Term (n + 7) := t.weaken.weaken.weaken.weaken.weaken.weaken.weaken

private theorem bg_fs_w4 {n} {t : Term n} (h : t.freeSupport = []) :
    t.weaken.weaken.weaken.weaken.freeSupport = [] := by
  simp only [Definitional.Term.freeSupport_weaken, h]

private theorem bg_fs_w5 {n} {t : Term n} (h : t.freeSupport = []) :
    (bg_weaken5 t).freeSupport = [] := by
  simp only [bg_weaken5, Definitional.Term.freeSupport_weaken, h]

private theorem bg_fs_w6 {n} {t : Term n} (h : t.freeSupport = []) :
    (bg_weaken6 t).freeSupport = [] := by
  simp only [bg_weaken6, Definitional.Term.freeSupport_weaken, h]

private theorem bg_fs_w7 {n} {t : Term n} (h : t.freeSupport = []) :
    (bg_weaken7 t).freeSupport = [] := by
  simp only [bg_weaken7, Definitional.Term.freeSupport_weaken, h]

end Helpers

section SpSyntax

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- `Sp_semiproper_d` 的项目语言原公式编码（固定使用 `kpair_convention_l`）。 -/
set_predicate sp_semiproper_native_d / sp_semiproper_m (ω κ A) in M using I satisfies sp_semiproper_shape_l :=
  ⟪∀ δ V R N, Formula.satisfies_isOrdinalAddition_iff(δ, κ, ω) → v_sat_l(δ, V) → smem_sat_l(R, V, N) → A ∈ V
    → (∃ C, cc_club_sat_l(ω, V, C) ∧ (∀ x ∈ C, A ∈ x → (∃ y, sp_hull_ext_sat_l(ω, κ, R, V, N, A, x, y))))⟫

end

theorem sp_semiproper_sat_l {M : Structure.{u}} (hE : Extensional M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) {d} (ρ : Env M d) (ω κ A : Term d) :
    Formula.satisfies ρ (sp_semiproper_m ω κ A) ↔
      Sp_semiproper_d (kpair_interpretation_l M hE hP) (ω.eval ρ) (κ.eval ρ) (A.eval ρ) := by
  let I := kpair_interpretation_l M hE hP
  simp only [sp_semiproper_m, Sp_semiproper_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_isOrdinalAddition_iff I hE, v_sat_l I hE, smem_sat_l I,
    Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    cc_club_sat_l I hE, Formula.satisfies_forallMem_iff, sp_hull_ext_sat_l I hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

end SpSyntax

section BelowEtaCardinals

/-- 在不可达基数 `η` 下，为任意遗传小种子 `A_seed ∈ V_η` 构造满足 `θ ∈ η`、`ω ∈ θ` 的正则基数 `θ`
    及其遗传载体 `H_θ`，并使 `A_seed ∈ H_θ` 且 `H_θ ∈ V_η`。 -/
theorem budget_regular_below_eta_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
  have hθReg : M.IsRegularCardinal I θ := ZFC.hartogs_regular_l I hZFC hω hμ₁Inf hθ
  have hμ₁_ord := hRegη.isCardinal.1.mem hμ₁η
  have hμ₁θ : M.mem μ₁ θ := (hθ.2 μ₁ hμ₁_ord).mpr (ZF.exists_inclusionInjection hZF I fun _ h => h)
  have hωθ : M.mem ω θ := (hθ.2 ω (hω.isOrdinal hKP)).mpr hωμ₁
  obtain ⟨P₁, hP₁⟩ := ZF.exists_powerSet hZF μ₁
  have hP₁V : M.mem P₁ V_η :=
    v_power_mem_l I hVη hRegη.isLimitOrdinal (ZF.v_ordinal_mem_l I hZF hVη hμ₁η) hP₁
  obtain_dep ⟨ν₀, hν₀η, hPν₀⟩ := ZF.hmem_size_l I hZF ((hHη P₁).mp hP₁V)
  obtain_dep ⟨lam₀, g, hlam₀η, hlam₀Card, hBij⟩ := ZF.small_enumeration_l I hZF hRegη.isCardinal hν₀η hPν₀
  have hθη : M.mem θ η := by
    rcases Structure.IsOrdinal.trichotomy hZF.1 hθReg.isCardinal.1 hlam₀Card.1
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP θ lam₀) with hEq | hθl | hlθ
    · exact (hZF.1.eq_of_same_members θ lam₀ hEq).symm ▸ hlam₀η
    · exact hRegη.isCardinal.1.transitive lam₀ hlam₀η θ hθl
    · exfalso
      have hlμ₁ := (hθ.2 lam₀ (hRegη.isCardinal.1.mem hlam₀η)).mp hlθ
      obtain_dep ⟨fP, hfP⟩ := ZF.exists_inverseBijection hZF I hBij
      obtain_dep ⟨gL, hgL⟩ := hlμ₁
      exact (ZF.cardinalLess_powerSet hZF I hP₁).2
        (ZF.equinumerous_of_cardinalLessOrEqual hZF I
          (ZF.cardinalLess_powerSet hZF I hP₁).1
          (ZF.exists_compositionInjection hZF I hfP.1 hgL))
  obtain ⟨H_θ, hHθ⟩ := ZF.h_exists_l I hZF hθReg.isCardinal
  obtain_dep ⟨F_T, hFT⟩ := hTA_le
  obtain ⟨F_μ, hFμ⟩ := hμA_le
  have hSeedH : M.mem A_seed H_θ := (hHθ A_seed).mpr
    ⟨T_A, μ₁, hTA, hμ₁θ, ZF.exists_compositionInjection hZF I hFT hFμ⟩
  obtain ⟨V_θ, hVθ⟩ := ZF.v_exists_l I hZF hθReg.isCardinal.1
  have hHθ_sub : M.MemberSubset H_θ V_θ := fun x hx => by
    obtain_dep ⟨T_x, μ_x, hTx, hμx, hTx_le⟩ := (hHθ x).mp hx
    exact ZF.rk_transitive_bound_l I hZF hTx.1 hθReg.isCardinal hμx hTx_le hVθ x hTx.2.1
  have hVθV : M.mem V_θ V_η :=
    (ZF.v_unfold_l I hZF hVη V_θ).mpr ⟨θ, V_θ, hθη, hVθ, fun _ h => h⟩
  exact_pack ⟨θ, H_θ, hθη, hωθ, hθReg, hHθ, hSeedH, v_subset_mem_l I hVη hVθV hHθ_sub⟩

/-- 大小落入 `V_η` 中的力迫 `B`（带有极小/空顶条件 `e₀`）保持 `e η` 的不可达性（正则 + 强极限），
    从而 `e η` 处仍有 `H(e η) = V_{e η}`，且 `V_{e η}` 中的每个对象都由 `e μ` (`μ ∈ η`) 控界。 -/
theorem budget_small_inaccessible_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω η V_η B R z e₀ : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hBV : M.mem B V_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B)
    (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (hG : Generic_d M B R z G) (he₀G : G e₀)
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
  have hEω : E.IsOmega (e ω) := image_omega_l (hEN := hEZFC.1) e hi he hZF
    (internal_foundation_l O hZF hG) hω (fun T => KP.difference_exists_d hEKP T (e ω))
  have hEωη : E.mem (e ω) (e η) := (image_member_l e hi he).mpr hωη
  have hEReg : E.IsRegularCardinal J (e η) :=
    small_regular_l O hZFC hG hω hωη hμBη hBμ he₀G e hi he hv hRegη
  have hEStr : E.IsStrongLimitCardinal J (e η) := by
    refine ⟨hEReg.isCardinal, fun α hαE P_E hPE => ?_⟩
    obtain ⟨β, hβη, rfl⟩ := (he η α).mp hαE
    have hβOrd := hRegη.isCardinal.1.mem hβη
    obtain ⟨Prod_β, hProd⟩ := ZF.exists_cartesianProduct hZF I β B
    have hProdV : M.mem Prod_β V_η := by
      have hβV := ZF.v_ordinal_mem_l I hZF hVη hβη
      obtain_dep ⟨Y, hYV, hβY, hBY⟩ := v_joint_bound_l I hVη hβV hBV
      refine v_relation_mem_l I hVη hRegη.isLimitOrdinal hYV fun p hp => ?_
      obtain_dep ⟨ξ, hξβ, q, hqB, hCode⟩ := (hProd p).mp hp
      exact ⟨ξ, hβY ξ hξβ, q, hBY q hqB, (bg_kpair_iff_l hZF.1 I p ξ q).mp hCode⟩
    obtain ⟨Pow_β, hPowβ⟩ := ZF.exists_powerSet hZF Prod_β
    have hPowβV : M.mem Pow_β V_η := v_power_mem_l I hVη hRegη.isLimitOrdinal hProdV hPowβ
    obtain_dep ⟨μ_P, hμPη, hPowμ⟩ := ZF.hmem_size_l I hZF ((hHη Pow_β).mp hPowβV)
    let φChk : BinarySchema 1 := { code := closedₛ check_m (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨Chk_β, hChkFn, hChk_spec⟩ := ZFC.uniformize_formula_l I hZFC φChk
      (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1) (X := β) (Y := V_η) (by
        intro ξ hξ
        obtain_dep ⟨c_ξ, hc_ξ, _, _⟩ := zf_check_l M hZF he₀B ξ
        have hcV : M.mem c_ξ V_η :=
          lcoll_check_v_mem_l hZFC hRegη hVη he₀ ξ c_ξ (hRegη.isCardinal.1.transitive β hβη ξ hξ) hc_ξ
        refine ⟨c_ξ, hcV, ?_⟩
        simp only [schema_eval, φChk, check_sat_l M hZF.1, Definitional.Term.eval_newest,
          Term.eval_bound_two_push, Term.eval_bound_one_push, Term.eval_bound_zero_push]
        exact hc_ξ)
    have hChk_read ξ c_ξ (hMem : M.PairMember I ξ c_ξ Chk_β) : M.mem ξ β ∧ Check_d M e₀ ξ c_ξ := by
      have hξβ := hChkFn.input_mem_of_pairMember hMem
      have hSat := hChk_spec ξ c_ξ hMem
      simp only [schema_eval, φChk, check_sat_l M hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_two_push, Term.eval_bound_one_push, Term.eval_bound_zero_push] at hSat
      exact ⟨hξβ, hSat⟩
    obtain_dep ⟨Checks_img, hChecksImg⟩ := ZF.exists_range_of_setFunction hZF I hChkFn.1 hChkFn.2.1
    let ρNS : Env M 3 := ((⟨fun _ => Chk_β, fun _ => Chk_β⟩ : Env M 1).push B).push β
    let φNS : BinarySchema 3 := {
      code := closedₛ .conj
        (Formula.forallMem .newest (.existsE (.existsE (.existsE
          (.conj (.mem (.bound 2) (.bound 6))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 5))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 8))
          (kpair_m (.bound 3) .newest (.bound 1)))))))))
        (Formula.forallMem (.bound 2) (.forallMem (.bound 4)
          (.imp (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3))
            (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 7))
              (.existsE (.conj (kpair_m .newest (.bound 1) (.bound 2)) (.mem .newest (.bound 4))))))))) }
    have hφNS_sat S₀ n₀ : φNS.denote ρNS S₀ n₀ ↔
        (∀ w, M.mem w n₀ → ∃ ξ q c_ξ, M.mem ξ β ∧ M.PairMember I ξ q S₀ ∧
          M.PairMember I ξ c_ξ Chk_β ∧ KPair_d M w c_ξ q) ∧
        (∀ ξ q, M.mem ξ β → M.mem q B → M.PairMember I ξ q S₀ →
          ∃ c_ξ, M.PairMember I ξ c_ξ Chk_β ∧ Entry_d M c_ξ q n₀) := by
      simp only [schema_eval, φNS, ρNS, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
        kpair_sat_l M hZF.1, Formula.satisfies_imp_iff, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, bg_eval_bound_eight_push, bg_eval_const]
      exact and_congr Iff.rfl
        ⟨fun h ξ q h1 h2 h3 => h ξ h1 q h2 h3, fun h ξ h1 q h2 h3 => h ξ q h1 h2 h3⟩
    have hNS_tot : ∀ S₀, M.mem S₀ Pow_β → ∃ n₀, φNS.denote ρNS S₀ n₀ := by
      intro S₀ hS₀
      obtain_dep ⟨CxB, hCxB⟩ := ZF.exists_cartesianProduct hZF I Checks_img B
      let ρSepN : Env M 2 := (⟨fun _ => S₀, fun _ => S₀⟩ : Env M 1).push Chk_β
      let φSepN : UnarySchema 2 := {
        code := closedₛ .existsE (.existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 5))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
            (kpair_m (.bound 3) .newest (.bound 1)))))) }
      obtain ⟨n₀, hn₀⟩ := ZF.separation_exists_d hZF φSepN ρSepN CxB
      have hn₀_spec w : M.mem w n₀ ↔ M.mem w CxB ∧
          ∃ ξ q c_ξ, M.PairMember I ξ q S₀ ∧ M.PairMember I ξ c_ξ Chk_β ∧ KPair_d M w c_ξ q := by
        refine (hn₀ w).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φSepN, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push, Term.eval_bound_five_push]
        rfl
      refine ⟨n₀, (hφNS_sat S₀ n₀).mpr ⟨fun w hw => ?_, fun ξ q hξβ hqB hS => ?_⟩⟩
      · obtain_dep ⟨_, ξ, q, c_ξ, hS, hC, hKw⟩ := (hn₀_spec w).mp hw
        exact_pack ⟨ξ, q, c_ξ, (hChk_read ξ c_ξ hC).1, hS, hC, hKw⟩
      · obtain_dep ⟨c_ξ, _, hξc⟩ := hChkFn.2.2 ξ hξβ
        obtain_dep ⟨w, hKw⟩ := I.total c_ξ q
        have hwC : M.mem w CxB :=
          (hCxB w).mpr ⟨c_ξ, (hChecksImg c_ξ).mpr ⟨ξ, hξc⟩, q, hqB, (bg_kpair_iff_l hZF.1 I w c_ξ q).mpr hKw⟩
        exact ⟨c_ξ, hξc, w, hKw, (hn₀_spec w).mpr ⟨hwC, ξ, q, c_ξ, hS, hξc, hKw⟩⟩
    have hNS_uniq : ∀ S₀, M.mem S₀ Pow_β → ∀ n₁ n₂, φNS.denote ρNS S₀ n₁ → φNS.denote ρNS S₀ n₂ → n₁ = n₂ := by
      intro S₀ _ n₁ n₂ h1 h2
      obtain_dep ⟨h1a, h1b⟩ := (hφNS_sat S₀ n₁).mp h1
      obtain_dep ⟨h2a, h2b⟩ := (hφNS_sat S₀ n₂).mp h2
      refine hZF.1.eq_of_same_members n₁ n₂ fun w => ⟨fun hw => ?_, fun hw => ?_⟩
      · obtain_dep ⟨ξ, q, c_ξ, hξ, hSq, hCc, hKw⟩ := h1a w hw
        have hqB : M.mem q B := by
          obtain_dep ⟨p, hp, hpS₀⟩ := hSq
          have hpProd := (hPowβ S₀).mp ‹M.mem S₀ Pow_β› p hpS₀
          obtain_dep ⟨ξ', _, q', hq'B, hCode⟩ := (hProd p).mp hpProd
          obtain ⟨_, rfl⟩ := kpair_injective_l M hp ((bg_kpair_iff_l hZF.1 I p ξ' q').mp hCode)
          exact hq'B
        obtain_dep ⟨c', hCc', w', hKw', hw'⟩ := h2b ξ q hξ hqB hSq
        have hEqC := hChkFn.1.2 ξ c_ξ c' hCc hCc'
        subst c'
        exact (kpair_unique_l M hZF.1 hKw hKw') ▸ hw'
      · obtain_dep ⟨ξ, q, c_ξ, hξ, hSq, hCc, hKw⟩ := h2a w hw
        have hqB : M.mem q B := by
          obtain_dep ⟨p, hp, hpS₀⟩ := hSq
          have hpProd := (hPowβ S₀).mp ‹M.mem S₀ Pow_β› p hpS₀
          obtain_dep ⟨ξ', _, q', hq'B, hCode⟩ := (hProd p).mp hpProd
          obtain ⟨_, rfl⟩ := kpair_injective_l M hp ((bg_kpair_iff_l hZF.1 I p ξ' q').mp hCode)
          exact hq'B
        obtain_dep ⟨c', hCc', w', hKw', hw'⟩ := h1b ξ q hξ hqB hSq
        have hEqC := hChkFn.1.2 ξ c_ξ c' hCc hCc'
        subst c'
        exact (kpair_unique_l M hZF.1 hKw hKw') ▸ hw'
    obtain_dep ⟨R_S, hRS_spec⟩ := ZF.exists_functionalImageOn hZF φNS ρNS Pow_β hNS_tot hNS_uniq
    obtain_dep ⟨F_RS, hFRS_fn, hFRS_read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φNS ρNS
      (source := Pow_β) (target := R_S) hNS_tot hNS_uniq fun S₀ n₀ _ hn => (hRS_spec n₀).mpr ⟨S₀, ‹_›, hn⟩
    have hFRS_surj : M.IsSetSurjectiveOnto I F_RS Pow_β R_S := fun n₀ hn₀ => by
      obtain_dep ⟨S₀, hS₀, hNS⟩ := (hRS_spec n₀).mp hn₀
      exact ⟨S₀, hS₀, (hFRS_read S₀ n₀).mpr ⟨hS₀, hNS⟩⟩
    obtain_dep ⟨f_RS_le, hf_RS_le⟩ := ZFC.surjection_bound_l I hZFC hFRS_fn hFRS_surj
    obtain_dep ⟨S_all, hSall⟩ := KP.exists_unionOfTwo hKP R_S Checks_img
    have hSall_supp : Supp_d M B S_all := fun t ht p hp => by
      rcases (hSall t).mp ht with htR | htC
      · obtain_dep ⟨S₀, hS₀, hNS⟩ := (hRS_spec t).mp htR
        obtain_dep ⟨ξ, q, c_ξ, _, hSq, hCc, hKp⟩ := ((hφNS_sat S₀ t).mp hNS).1 p hp
        have hqB : M.mem q B := by
          obtain_dep ⟨pw, hKpw, hpS₀⟩ := hSq
          obtain_dep ⟨_, _, q', hq'B, hCode⟩ := (hProd pw).mp ((hPowβ S₀).mp hS₀ pw hpS₀)
          obtain ⟨_, rfl⟩ := kpair_injective_l M hKpw ((bg_kpair_iff_l hZF.1 I pw _ q').mp hCode)
          exact hq'B
        exact ⟨c_ξ, q, hKp, (hSall c_ξ).mpr (Or.inr ((hChecksImg c_ξ).mpr ⟨ξ, hCc⟩)), hqB⟩
      · obtain ⟨ξ, hξc⟩ := (hChecksImg t).mp htC
        obtain ⟨hξβ, hChkξ⟩ := hChk_read ξ t hξc
        obtain_dep ⟨y, s, hyξ, hsChk, hKp⟩ := (check_mem_l M hZF.1 (check_ind_l M hZF) hChkξ p).mp hp
        have hyβ : M.mem y β := hβOrd.transitive ξ hξβ y hyξ
        obtain_dep ⟨c_y, _, hycy⟩ := hChkFn.2.2 y hyβ
        have hc_y_eq : s = c_y :=
          check_unique_l M hZF.1 (check_ind_l M hZF) e₀ y s c_y hsChk (hChk_read y c_y hycy).2
        subst s
        exact ⟨c_y, e₀, hKp, (hSall c_y).mpr (Or.inr ((hChecksImg c_y).mpr ⟨y, hycy⟩)), he₀B⟩
    have hName_S : ∀ n₀, M.mem n₀ R_S → Name_d M B n₀ := fun n₀ hn₀ =>
      ⟨S_all, (hSall n₀).mpr (Or.inl hn₀), hSall_supp⟩
    have hP_names : ∀ Y, E.mem Y P_E → ∃ n_Y, M.mem n_Y R_S ∧ Qval_d M B R z G n_Y Y := by
      intro Y hYPE
      have hYβ : E.MemberSubset Y (e β) := (hPE Y).mp hYPE
      obtain_dep ⟨τ_Y, _, hτY_val⟩ := value_name_l (M := M) (B := B) (R := R) (z := z) (U := G) Y
      let ρY : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push Chk_β).push τ_Y
      let φY : UnarySchema 5 := {
        code := closedₛ .existsE (.existsE (.existsE
          (.conj (kpair_m (.bound 3) (.bound 2) (.bound 1))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5))
            (mem_force_m (.bound 8) (.bound 7) (.bound 6) (.bound 1) .newest (.bound 4)))))) }
      obtain_dep ⟨S_Y, hSY⟩ := ZF.separation_exists_d hZF φY ρY Prod_β
      have hSY_spec p : M.mem p S_Y ↔ M.mem p Prod_β ∧
          ∃ ξ q c_ξ, KPair_d M p ξ q ∧ M.PairMember I ξ c_ξ Chk_β ∧ Mem_force_d M B R z q c_ξ τ_Y := by
        refine (hSY p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φY, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I, mem_force_sat_l M hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
          bg_eval_bound_eight_push]
        rfl
      have hSY_pow : M.mem S_Y Pow_β := (hPowβ S_Y).mpr fun p hp => ((hSY_spec p).mp hp).1
      obtain_dep ⟨n_Y, hnY_RS, hnY_read⟩ := hFRS_fn.2.2 S_Y hSY_pow
      obtain_dep ⟨_, hNS_Y⟩ := (hFRS_read S_Y n_Y).mp hnY_read
      obtain_dep ⟨hY_a, hY_b⟩ := (hφNS_sat S_Y n_Y).mp hNS_Y
      have hnY_name : Name_d M B n_Y := hName_S n_Y hnY_RS
      obtain_dep ⟨V_nY, hnY_val⟩ := name_value_l (M := M) (B := B) (R := R) (z := z) (U := G) hnY_name
      have hV_eq : V_nY = Y := hEZF.1.eq_of_same_members V_nY Y fun w => by
        constructor
        · intro hw
          obtain_dep ⟨s, q, ⟨p₀, hKp₀, hp₀n⟩, hqG, hsw⟩ := (qval_mem_l O hZF hG hnY_val).mp hw
          obtain_dep ⟨ξ, q', c_ξ, hξβ, ⟨p₁, hKp₁, hp₁S⟩, hCc, hKp₀'⟩ := hY_a p₀ hp₀n
          obtain ⟨hs_eq, rfl⟩ := kpair_injective_l M hKp₀ hKp₀'
          subst s
          obtain_dep ⟨_, ξ₁, q₁, c₁, hKp₁', hCc₁, hMF⟩ := (hSY_spec p₁).mp hp₁S
          obtain ⟨hξ_eq, hq_eq⟩ := kpair_injective_l M hKp₁ hKp₁'
          subst ξ₁ q₁
          have hcEq := hChkFn.1.2 ξ c_ξ c₁ hCc hCc₁
          subst c₁
          have hChkξ := (hChk_read ξ c_ξ hCc).2
          have hw_eq : w = e ξ := qval_unique_l hsw (hv ξ c_ξ hChkξ)
          rw [hw_eq]
          exact (qval_mem_forcing_l O hZF hG (hv ξ c_ξ hChkξ) hτY_val).mp ⟨q, hqG, hMF⟩
        · intro hw
          obtain ⟨ξ, hξβ, rfl⟩ := (he β w).mp (hYβ w hw)
          obtain_dep ⟨c_ξ, _, hcMem⟩ := hChkFn.2.2 ξ hξβ
          have hChkξ := (hChk_read ξ c_ξ hcMem).2
          obtain_dep ⟨q, hqG, hMF⟩ := (qval_mem_forcing_l O hZF hG (hv ξ c_ξ hChkξ) hτY_val).mpr hw
          have hqB : M.mem q B := hMF.1
          obtain ⟨p₁, hKp₁⟩ := I.total ξ q
          have hp₁Prod : M.mem p₁ Prod_β := (hProd p₁).mpr ⟨ξ, hξβ, q, hqB, (bg_kpair_iff_l hZF.1 I p₁ ξ q).mpr hKp₁⟩
          have hp₁S : M.mem p₁ S_Y := (hSY_spec p₁).mpr ⟨hp₁Prod, ξ, q, c_ξ, hKp₁, hcMem, hMF⟩
          obtain_dep ⟨c', hc', hEntry⟩ := hY_b ξ q hξβ hqB ⟨p₁, hKp₁, hp₁S⟩
          have hcEq := hChkFn.1.2 ξ c' c_ξ hc' hcMem
          subst c'
          exact (qval_mem_l O hZF hG hnY_val).mpr ⟨c_ξ, q, hEntry, hqG, hv ξ c_ξ hChkξ⟩
      exact ⟨n_Y, hnY_RS, hV_eq ▸ hnY_val⟩
    obtain_dep ⟨V_map, _, hVmap_spec⟩ := support_values_l (O := O) hZF hG he₀B hSall_supp e hv
    let ρDom : Env E 2 := (⟨fun _ => V_map, fun _ => V_map⟩ : Env E 1).push P_E
    let φDom : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (entry_m (.bound 1) .newest (.bound 3))) }
    obtain_dep ⟨dom_map, hdom⟩ := ZF.separation_exists_d hEZF φDom ρDom (e R_S)
    have hdom_spec x : E.mem x dom_map ↔ E.mem x (e R_S) ∧ ∃ Y, E.mem Y P_E ∧ Entry_d E x Y V_map := by
      refine (hdom x).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φDom, ρDom, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        entry_sat_l E hEZF.1, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push, bg_eval_const]
      rfl
    let ρF : Env E 2 := (⟨fun _ => V_map, fun _ => V_map⟩ : Env E 1).push P_E
    let φF : BinarySchema 2 := { code := closedₛ .conj (.mem .newest (.bound 2)) (entry_m (.bound 1) .newest (.bound 3)) }
    have hφF_sat x Y : φF.denote ρF x Y ↔ E.mem Y P_E ∧ Entry_d E x Y V_map := by
      simp only [schema_eval, φF, ρF, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        entry_sat_l E hEZF.1, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push, bg_eval_const]
    obtain_dep ⟨F_map, hF_fn, hF_read⟩ := ZF.exists_setFunctionFromTo_of_denote hEZF J φF ρF
      (source := dom_map) (target := P_E)
      (fun x hx => by
        obtain_dep ⟨_, Y, hYP, hEnt⟩ := (hdom_spec x).mp hx
        exact ⟨Y, (hφF_sat x Y).mpr ⟨hYP, hEnt⟩⟩)
      (fun x _ Y₁ Y₂ h1 h2 => by
        obtain_dep ⟨_, hEnt1⟩ := (hφF_sat x Y₁).mp h1
        obtain_dep ⟨_, hEnt2⟩ := (hφF_sat x Y₂).mp h2
        obtain_dep ⟨s₁, _, hs₁, hQ1⟩ := (hVmap_spec x Y₁).mp hEnt1
        obtain_dep ⟨s₂, _, hs₂, hQ2⟩ := (hVmap_spec x Y₂).mp hEnt2
        obtain rfl := hi (hs₁.trans hs₂.symm)
        exact qval_unique_l hQ1 hQ2)
      (fun _ Y _ h => ((hφF_sat _ Y).mp h).1)
    have hF_surj : E.IsSetSurjectiveOnto J F_map dom_map P_E := fun Y hYP => by
      obtain_dep ⟨n_Y, hnY_RS, hQ⟩ := hP_names Y hYP
      have hEnt : Entry_d E (e n_Y) Y V_map :=
        (hVmap_spec (e n_Y) Y).mpr ⟨n_Y, (hSall n_Y).mpr (Or.inl hnY_RS), rfl, hQ⟩
      have hxDom : E.mem (e n_Y) dom_map :=
        (hdom_spec (e n_Y)).mpr ⟨(image_member_l e hi he).mpr hnY_RS, Y, hYP, hEnt⟩
      exact ⟨e n_Y, hxDom, (hF_read (e n_Y) Y).mpr ⟨hxDom, (hφF_sat (e n_Y) Y).mpr ⟨hYP, hEnt⟩⟩⟩
    obtain ⟨g₁, hg₁⟩ := ZFC.surjection_bound_l J hEZFC hF_fn hF_surj
    obtain ⟨g₂, hg₂⟩ := ZF.exists_inclusionInjection hEZF J fun x hx => ((hdom_spec x).mp hx).1
    obtain_dep ⟨f_Pow_le, hf_Pow_le⟩ := hPowμ
    have hE_RS_Pow := image_injection_l (hEN := hEZFC.1) (hPN := KP.exists_pair hEKP) e hi he hf_RS_le
    have hE_Pow_μ := image_injection_l (hEN := hEZFC.1) (hPN := KP.exists_pair hEKP) e hi he hf_Pow_le
    have hμPE : E.mem (e μ_P) (e η) := (he η (e μ_P)).mpr ⟨μ_P, hμPη, rfl⟩
    obtain ⟨g₃, hg₃⟩ := ZF.exists_inclusionInjection hEZF J (hEReg.isCardinal.1.transitive (e μ_P) hμPE)
    obtain ⟨g₁₂, hg₁₂⟩ := ZF.exists_compositionInjection hEZF J hg₁ hg₂
    obtain_dep ⟨gRS, hgRS⟩ := ZF.exists_compositionInjection hEZF J hE_RS_Pow hE_Pow_μ
    have hP_le_μ : E.CardinalLessOrEqual J P_E (e μ_P) :=
      ZF.exists_compositionInjection hEZF J hg₁₂ hgRS
    obtain ⟨m₁, hm₁⟩ := hP_le_μ
    have hP_le_η : E.CardinalLessOrEqual J P_E (e η) :=
      ZF.exists_compositionInjection hEZF J hm₁ hg₃
    refine ⟨hP_le_η, fun hηP => ?_⟩
    obtain ⟨m₀, hm₀⟩ := hηP.symm hEZF J
    exact ZF.cardinal_not_le_member_l J hEZF hEReg.isCardinal hμPE
      (ZF.exists_compositionInjection hEZF J hm₀.1 hm₁)
  refine ⟨hEω, hEωη, hEReg, hEStr, fun V_E hVE => ?_⟩
  have hHE : H_d J (e η) V_E := ZFC.inaccessible_hereditary_l J hEZFC hEω hEωη hEReg hEStr hVE
  refine ⟨hHE, fun X_E hXE => ?_⟩
  obtain_dep ⟨μ_E, hμE, hXle⟩ := ZF.hmem_size_l J hEZF ((hHE X_E).mp hXE)
  obtain ⟨μ, hμη, rfl⟩ := (he η μ_E).mp hμE
  exact ⟨μ, hμη, hXle⟩

end BelowEtaCardinals

section ArrayClosureFn

/-- 给定 nice 名称阵列 `T_arr`，构造递增闭合函数 `F₀ : η → η`，使得对任意 `ξ ∈ η`，
    映射值 `y = F₀(ξ)` 满足 `κ ∈ y`、`ξ ∈ y`，且 `T_arr` 在所有行 `n ∈ ω` 与所有指标 `β ∈ ξ` 上的名称 `τ`
    都落入 `V_y`，从而同步保持 `Lcoll_nice_sub_d M e₀ κ B_y τ` 与 `Name_d M B_y τ`。 -/
theorem ns_array_closure_fn_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
  let ρCl : Env M 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ).push T_arr
  let φCl : BinarySchema 3 := {
    code := closedₛ[⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩,
      Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
      ⟨rfl, rfl⟩, Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl⟩,
      v_m_freeClosed _ _ _ rfl rfl, ⟨rfl, rfl⟩⟩] .conj (.mem (.bound 3) .newest) (.conj (.mem (.bound 1) .newest)
      (.forallE (.forallE (.forallE (.forallE (.imp
        (.conj (.mem (.bound 3) (.bound 8))
        (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 2) (.bound 6))
        (.conj (.mem (.bound 1) (.bound 5))
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2)))))
        (.existsE (.conj (v_m kpair_convention_l (.bound 5) .newest) (.mem (.bound 1) .newest))))))))) }
  have hφCl_sat ξ y : φCl.denote ρCl ξ y ↔
      M.mem κ y ∧ M.mem ξ y ∧
      ∀ n F_n β τ, M.mem n ω → M.PairMember I n F_n T_arr →
        M.mem β ξ → M.PairMember I β τ F_n → ∃ V_y, V_d I y V_y ∧ M.mem τ V_y := by
    simp only [schema_eval, φCl, ρCl, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_orderedPairMem_iff I,
      Formula.satisfies_exists_iff, v_sat_l I hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push, bg_eval_bound_eight_push, bg_eval_const]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h n F_n β τ h1 h2 h3 h4 => h n F_n β τ ⟨h1, h2, h3, h4⟩,
       fun h n F_n β τ ⟨h1, h2, h3, h4⟩ => h n F_n β τ h1 h2 h3 h4⟩)
  obtain_dep ⟨F₀, hF₀_fn, hF₀_spec⟩ := ZFC.uniformize_formula_l I hZFC φCl ρCl (X := η) (Y := η) (by
    intro ξ hξη
    have hRow_step : ∀ n, M.mem n ω → ∃ γ_n, M.mem γ_n η ∧
        ∀ F_n β τ, M.PairMember I n F_n T_arr → M.mem β ξ → M.PairMember I β τ F_n →
          ∃ W, V_d I γ_n W ∧ M.mem τ W := by
      intro n hnω
      obtain_dep ⟨F_n, hnFn⟩ := (hArr.2.1 n).mp hnω
      have hFnProp := hArr.2.2.2.2 n F_n hnFn
      let ρRow : Env M 1 := ⟨fun _ => F_n, fun _ => F_n⟩
      let ψRow : BinarySchema 1 := {
        code := closedₛ[⟨Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
          v_m_freeClosed _ _ _ rfl rfl, ⟨rfl, rfl⟩⟩] .existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) .newest (.bound 4))
          (.conj (v_m kpair_convention_l (.bound 2) (.bound 1)) (.mem .newest (.bound 1))))) }
      have hψRow β γ : ψRow.denote ρRow β γ ↔ ∃ W τ, M.PairMember I β τ F_n ∧ V_d I γ W ∧ M.mem τ W := by
        simp only [schema_eval, ψRow, ρRow, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, v_sat_l I hZF.1, Formula.satisfies_mem_iff,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push, bg_eval_const]
      obtain_dep ⟨G_n, hGn, hGn_spec⟩ := ZFC.uniformize_formula_l I hZFC ψRow ρRow (X := ξ) (Y := η) (by
        intro β hβξ
        have hβη := hOrdη.transitive ξ hξη β hβξ
        obtain ⟨τ, hβτ⟩ := (hFnProp.2.1 β).mp hβη
        obtain_dep ⟨γ, W, hγη, hW, hτW⟩ := (ZF.v_limit_mem_l I hZF hVη hRegη.isLimitOrdinal.2.2 τ).mp (hFnProp.2.2.1 β τ hβτ).2
        exact ⟨γ, hγη, (hψRow β γ).mpr ⟨W, τ, hβτ, hW, hτW⟩⟩)
      obtain_dep ⟨R_n, hRn⟩ := ZF.exists_range_of_setFunction hZF I hGn.1 hGn.2.1
      obtain_dep ⟨γ₀, hγ₀η, hBound_n⟩ := (hRegη.range_bounded_of_domain_mem hZF I hξη hGn hRn).exists_bound
      obtain_dep ⟨γ_n, hγnη, hγlt⟩ := hRegη.isLimitOrdinal.2.2 γ₀ hγ₀η
      obtain_dep ⟨W_n, hWn⟩ := ZF.v_exists_l I hZF (hOrdη.mem hγnη)
      refine ⟨γ_n, hγnη, fun F' β τ hnF' hβξ hβτ => ?_⟩
      obtain rfl := hArr.1.2 n F' F_n hnF' hnFn
      obtain_dep ⟨γ, hγη, hβγ⟩ := hGn.2.2 β hβξ
      obtain_dep ⟨W, τ', hβτ', hW, hτW⟩ := (hψRow β γ).mp (hGn_spec β γ hβγ)
      obtain rfl := hFnProp.1.2 β τ τ' hβτ hβτ'
      have hγ_mem : M.mem γ γ_n := by
        rcases hBound_n γ ((hRn γ).mpr ⟨β, hβγ⟩) with rfl | hγγ₀
        · exact hγlt
        · exact (hOrdη.mem hγnη).transitive γ₀ hγlt γ hγγ₀
      exact ⟨W_n, hWn, ZF.v_mono_l I hZF hW hWn ((hOrdη.mem hγnη).transitive γ hγ_mem) τ hτW⟩
    let ρAll : Env M 2 := (⟨fun _ => ξ, fun _ => ξ⟩ : Env M 1).push T_arr
    let φAll : BinarySchema 2 := {
      code := closedₛ[⟨⟨Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
        ⟨rfl, rfl⟩, Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl⟩,
        v_m_freeClosed _ _ _ rfl rfl, ⟨rfl, rfl⟩⟩] .forallE (.forallE (.forallE (.imp
        (.conj (Formula.orderedPairMem kpair_convention_l (.bound 4) (.bound 2) (.bound 5))
        (.conj (.mem (.bound 1) (.bound 6))
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2))))
        (.existsE (.conj (v_m kpair_convention_l (.bound 4) .newest) (.mem (.bound 1) .newest)))))) }
    have hφAll n γ : φAll.denote ρAll n γ ↔
        ∀ F_n β τ, M.PairMember I n F_n T_arr → M.mem β ξ → M.PairMember I β τ F_n →
          ∃ W, V_d I γ W ∧ M.mem τ W := by
      simp only [schema_eval, φAll, ρAll, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff,
        Formula.satisfies_exists_iff, v_sat_l I hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, bg_eval_const]
      exact ⟨fun h F_n β τ h1 h2 h3 => h F_n β τ ⟨h1, h2, h3⟩,
        fun h F_n β τ ⟨h1, h2, h3⟩ => h F_n β τ h1 h2 h3⟩
    obtain_dep ⟨G_all, hGall, hGall_spec⟩ := ZFC.uniformize_formula_l I hZFC φAll ρAll (X := ω) (Y := η) (by
      intro n hnω
      obtain_dep ⟨γ_n, hγnη, hSpec⟩ := hRow_step n hnω
      exact ⟨γ_n, hγnη, (hφAll n γ_n).mpr hSpec⟩)
    obtain_dep ⟨R_all, hRall⟩ := ZF.exists_range_of_setFunction hZF I hGall.1 hGall.2.1
    obtain_dep ⟨γ_max, hγmax_η, hBound_all⟩ :=
      (hRegη.range_bounded_of_domain_mem hZF I hωη hGall hRall).exists_bound
    have h_two_max {a b : M.Domain} (ha : M.mem a η) (hb : M.mem b η) :
        ∃ c, M.mem c η ∧ (a = c ∨ M.mem a c) ∧ (b = c ∨ M.mem b c) := by
      rcases (hOrdη.mem ha).trichotomy hZF.1 (hOrdη.mem hb)
          (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP a b) with hEq | hab | hba
      · have hEq' := hZF.1.eq_of_same_members a b hEq
        exact ⟨b, hb, Or.inl hEq', Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr hab, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inl rfl, Or.inr hba⟩
    obtain_dep ⟨m₁, hm₁η, hκm₁, hξm₁⟩ := h_two_max hκη hξη
    obtain_dep ⟨m₂, hm₂η, hm₁m₂, hγm₂⟩ := h_two_max hm₁η hγmax_η
    obtain_dep ⟨y, hyη, hm₂y⟩ := hRegη.isLimitOrdinal.2.2 m₂ hm₂η
    have hy_ord := hOrdη.mem hyη
    have hm₁y : M.mem m₁ y := by
      rcases hm₁m₂ with rfl | hm
      · exact hm₂y
      · exact hy_ord.transitive m₂ hm₂y m₁ hm
    have hκy : M.mem κ y := by
      rcases hκm₁ with rfl | hκm
      · exact hm₁y
      · exact hy_ord.transitive m₁ hm₁y κ hκm
    have hξy : M.mem ξ y := by
      rcases hξm₁ with rfl | hξm
      · exact hm₁y
      · exact hy_ord.transitive m₁ hm₁y ξ hξm
    have hγy : M.mem γ_max y := by
      rcases hγm₂ with rfl | hγm
      · exact hm₂y
      · exact hy_ord.transitive m₂ hm₂y γ_max hγm
    obtain_dep ⟨V_y, hVy⟩ := ZF.v_exists_l I hZF hy_ord
    refine ⟨y, hyη, (hφCl_sat ξ y).mpr ⟨hκy, hξy, fun n F_n β τ hnω hnFn hβξ hβτ => ?_⟩⟩
    obtain_dep ⟨γ_n, _, hnγn⟩ := hGall.2.2 n hnω
    obtain_dep ⟨W, hW, hτW⟩ := (hφAll n γ_n).mp (hGall_spec n γ_n hnγn) F_n β τ hnFn hβξ hβτ
    have hγn_y : M.mem γ_n y := by
      rcases hBound_all γ_n ((hRall γ_n).mpr ⟨n, hnγn⟩) with rfl | hγγ
      · exact hγy
      · exact hy_ord.transitive γ_max hγy γ_n hγγ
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
  have hNice_y : Lcoll_nice_sub_d M e₀ κ B_y τ :=
    lcoll_nice_sub_from_v_mem_l hZF hColη hColy hOrdη hyOrd hVy hτVy hNice_η
  have he₀By : M.mem e₀ B_y := (hColy.1 e₀).mpr
    ⟨⟨fun _ hp => False.elim (hArr.2.2.1 _ hp), fun _ _ _ ⟨p, _, hp⟩ => False.elim (hArr.2.2.1 p hp)⟩,
     fun _ _ ⟨p, _, hp⟩ => False.elim (hArr.2.2.1 p hp),
     ZF.exists_inclusionInjection hZF I fun x hx => False.elim (hArr.2.2.1 x hx)⟩
  exact ⟨hτVy, hNice_y, lcoll_nice_sub_name_l hZF he₀By hNice_y⟩

end ArrayClosureFn

end YesMetaZFC.SetTheory.Pmax.Prep