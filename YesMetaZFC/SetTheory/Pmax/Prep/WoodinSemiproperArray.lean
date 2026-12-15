import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperPull
import YesMetaZFC.SetTheory.Cumulative

/-! # §7.3a `NS_κ⁺` 预稠密族向落入 `V_η` 的 nice 名称阵列的混合回拉（阵列构造）

实现 `ns_nice_array_from_ext_l`：在 `Coll(ω₁, < η)` 扩张 `E = M[G]` 中，将任意由 `e_η(ω)`
索引、且逐项可由 `e_η(η)` 满射枚举的 `NS_{e_η(κ)}⁺` 预稠密族序列 `(A'_n)_{n < ω}` 回拉为地模型
中满足 `Ns_nice_array_d` 的 ω×η 阶名称阵列 `T_arr`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

private set_predicate Arr_row_xi_d / arr_row_xi_m
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) bound in M using I, hE :=
  ⟪lcoll_nice_sub_sat_l(v7, v5, v9, v0) ∧
    ∃ P_ξ,
      (∀ w ∈ P_ξ, ∃ α c_α c_ξ q, α ∈ v5 ∧ check_sat_l(v7, α, c_α) ∧ check_sat_l(v7, v1, c_ξ) ∧
        KPair_d(w, c_α, q) ∧ below_sat_l(v9, v8, v9, q, v6) ∧
        force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩]
          (consₛ(c_α, consₛ(c_ξ, consₛ(v3, constₛ(1, v4)))), v9, v8, v9, q, v9)) ∧
      (∀ α ∈ v5, ∀ c_ξ c_α r, check_sat_l(v7, v1, c_ξ) → check_sat_l(v7, α, c_α) →
        below_sat_l(v9, v8, v9, r, v6) →
        force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩]
          (consₛ(c_α, consₛ(c_ξ, consₛ(v3, constₛ(1, v4)))), v9, v8, v9, r, v9) →
        ∃ q, entry_sat_l(c_α, q, P_ξ) ∧ cmp_sat_l(v9, v8, v9, r, q)) ∧
      ((∀ x, x ∉ v1) → ∀ w, w ∈ v0 ↔ w ∈ P_ξ ∨ w ∈ v2) ∧
      (¬ (∀ x, x ∉ v1) → Formula.satisfies_extensionalEq_iff_eq(v0, P_ξ))⟫

private set_predicate Arr_al_piece_d / arr_al_piece_m
    (v0 v1 v2 v3 v4 v5 v6 v7 v8) bound in M using hE :=
  ⟪∃ c_α A_α, check_sat_l(v6, v1, c_α) ∧
    (∀ q ∈ A_α, q ∈ v8 ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, v8) ∧ below_sat_l(v8, v7, v8, q, v5) ∧
      force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩]
        (consₛ(c_α, consₛ(v2, consₛ(v3, constₛ(1, v4)))), v8, v7, v8, q, v8)) ∧
    antichain_sat_l(v8, v7, v8, A_α) ∧
    (∀ q, q ∈ v8 → ¬ Formula.satisfies_extensionalEq_iff_eq(q, v8) → below_sat_l(v8, v7, v8, q, v5) →
      force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩]
        (consₛ(c_α, consₛ(v2, consₛ(v3, constₛ(1, v4)))), v8, v7, v8, q, v8) →
      ∃ a, a ∈ A_α ∧ cmp_sat_l(v8, v7, v8, q, a)) ∧
    ∀ w, w ∈ v0 ↔ ∃ q, q ∈ A_α ∧ KPair_d(w, c_α, q)⟫

private set_predicate Arr_perp_piece_d / arr_perp_piece_m (v0 v1 v2 v3) bound in M using hE :=
  ⟪∃ s, check_sat_l(v3, v1, s) ∧ ∀ w, w ∈ v0 ↔ ∃ a, a ∈ v2 ∧ KPair_d(w, s, a)⟫

private set_predicate Arr_row_spec_d / arr_row_spec_m
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) bound in M using I, hE :=
  ⟪∃ c_n, check_sat_l(v7, v1, c_n) ∧
    Formula.satisfies_isFunction_iff(v0) ∧ Formula.satisfies_isDomain_iff(v4, v0) ∧
    (∀ ξ τ, ξ ∈ v4 → entry_sat_l(ξ, τ, v0) → lcoll_nice_sub_sat_l(v7, v5, v9, τ)) ∧
    arr_sound_shape_l(v9, v8, v7, v6, v5, v4, v3, c_n, v0, v2) ∧
    arr_comp_shape_l(v9, v8, v7, v6, v5, v4, v3, c_n, v0) ∧
    arr_top_cover_sat_l(v7, v5, v4, v2, v0)⟫

end

section
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair K)

private theoremₛ arr_card_lt_of_le_mem_l
    {η μ X : M.Domain} (hRegη : M.IsRegularCardinal I η) (hμη : M.mem μ η)
    (hLe : M.CardinalLessOrEqual I X μ) : M.CardinalLess I X η := by
  let hZF := Z
  obtain_dep ⟨fX, hfX⟩ := hLe
  letₛ inc := ⟪μ ↪ η⟫ using I via (hRegη.isCardinal.1.transitive μ hμη)
  refine ⟨(by balance [ZF.exists_compositionInjection]), fun hEq => ?_⟩
  obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
  balance [ZF.cardinal_not_le_member_l, ZF.exists_compositionInjection, hgE.1, hRegη.isCardinal]

private theoremₛ arr_v_eta_card_lt_l
    {ω η V_η P : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal I η) (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η) (hPV : M.mem P V_η) : M.CardinalLess I P η := by
  let hZF := Z
  have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  obtain_dep ⟨T, μ, hT, hμη, fT, hfT⟩ := (hH P).mp hPV
  letₛ incT := ⟪P ↪ T⟫ using I via (hT.1 P hT.2.1)
  obtainₛ fP, hfP := ⟪fT ∘ incT⟫ via hincT, hfT
  exact arr_card_lt_of_le_mem_l hZFC hRegη hμη ⟨fP, hfP⟩

private theoremₛ arr_union_in_v_eta_l
    {ω κ η V_η F C_fam U : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η) (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal I η) (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η)
    (hF : M.IsSetFunctionFromTo I F κ V_η)
    (hCfam : ∀ y, M.mem y C_fam ↔ ∃ x, M.PairMember I x y F)
    (hU : M.IsUnionOf U C_fam)
    (hUsubV : M.MemberSubset U V_η) : M.mem U V_η := by
  let hZF := Z
  have hCleqκ : M.CardinalLessOrEqual I C_fam κ := by
    have hSurj : M.IsSetSurjectiveOnto I F κ C_fam := fun P hP => by
      obtain ⟨α, hαP⟩ := (hCfam P).mp hP
      exact ⟨α, hF.input_mem_of_pairMember hαP, hαP⟩
    have hSubF : M.IsSetFunctionFromTo I F κ C_fam :=
      ⟨hF.1, hF.2.1, fun α hα => let ⟨P, _, hαP⟩ := hF.2.2 α hα; ⟨P, (hCfam P).mpr ⟨α, hαP⟩, hαP⟩⟩
    balance [ZFC.surjection_bound_l]
  obtain_dep ⟨ν, hνη, hUleq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hκη hCleqκ hU (fun P hPC => by
    obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
    have hPη := arr_v_eta_card_lt_l hZFC hω hωη hRegη hStrη hVη (hF.output_mem_of_pairMember hαP)
    balance [ZF.ordinal_small_bound_l, hRegη.isCardinal.1])
  exact lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hUsubV
    (arr_card_lt_of_le_mem_l hZFC hRegη hνη hUleq)

private theoremₛ arr_forces_sp_iff_env4_l (hE : Extensional M)
    {B R z c_α c_ξ c_n α_F p : M.Domain} {f g : Nat → M.Domain} :
    Forces_d M B R z arr_mem_m
        ⟨Surface.sp_cons c_α (Surface.sp_cons c_ξ (Surface.sp_cons c_n (fun _ : Fin 1 => α_F))), g⟩ p ↔
      Forces_d M B R z arr_mem_m (arr_env4_d c_α c_ξ c_n α_F f) p :=
  forces_env_l hE arr_mem_m arr_mem_m_freeClosed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) p

section ArrayAssembly

/-- 为单个行指标 `n ∈ ω` 构造并均匀化 `F_n : η → V_η` 及其全套可定义回拉证人。 -/
private theoremₛ arr_row_build_l
    {ω κ η V_η B_η R_η e₀ p₀ α_F A_perp K_perp n c_n : M.Domain}
    (hω : M.IsOmega ω) (_hωκ : M.mem ω κ) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber I κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal I η)
    (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η)
    (hColη : Lcoll_d I ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η) (he₀η : M.mem e₀ η)
    (hBsubV : M.MemberSubset B_η V_η)
    (hKperpNice : Lcoll_nice_sub_d M e₀ κ B_η K_perp) (hKperpV : M.mem K_perp V_η)
    (hKperpMem : ∀ w, M.mem w K_perp →
      ∃ α s a, M.mem α κ ∧ Check_d M e₀ α s ∧ M.mem a A_perp ∧ KPair_d M w s a)
    (hKperpCov : ∀ α c_α a, M.mem α κ → Check_d M e₀ α c_α → M.mem a A_perp → Entry_d M c_α a K_perp)
    (_hcn : Check_d M e₀ n c_n) :
    ∃ F_n, M.IsSetFunction I F_n ∧
      M.IsDomainOf I η F_n ∧
      (∀ ξ τ, M.PairMember I ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η) ∧
      (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
        Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
          Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
      (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
        Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
        Forces_d M B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
        ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q) ∧
      (M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
        ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀) := by
  classical
  let hZF := Z
  let ρXi : Env M 8 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
    |>.push p₀ |>.push κ |>.push α_F |>.push c_n |>.push K_perp
  let φXi : BinarySchema 8 := { code := closedₛ arr_row_xi_m }
  have hXiSpec ξ τ : φXi.denote ρXi ξ τ ↔
      Arr_row_xi_d τ ξ K_perp c_n α_F κ p₀ e₀ R_η B_η :=
    readₛ arr_row_xi_sat_l hZFC.1 ((ρXi.push ξ).push τ)
  obtain_dep ⟨F_n, hFn, hFnSpec⟩ := ZFC.uniformize_formula_l I hZFC φXi ρXi (X := η) (Y := V_η) (fun ξ hξ => by
    obtain_dep ⟨c_ξ, hcξ, _, _⟩ := zf_check_l M hZF he₀B ξ
    let ρAl : Env M 7 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
      |>.push p₀ |>.push α_F |>.push c_n |>.push c_ξ
    let φAl : BinarySchema 7 := { code := closedₛ arr_al_piece_m }
    have hAlSpec α P : φAl.denote ρAl α P ↔ Arr_al_piece_d P α c_ξ c_n α_F p₀ e₀ R_η B_η :=
      readₛ arr_al_piece_sat_l hZFC.1 ((ρAl.push α).push P)
    obtain_dep ⟨F_α, hFα, hFαSpec⟩ := ZFC.uniformize_formula_l I hZFC φAl ρAl (X := κ) (Y := V_η) (fun α hα => by
      obtain_dep ⟨c_α, hcα, _, _⟩ := zf_check_l M hZF he₀B α
      let ρD := arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)
      have closedD := arr_mem_m_freeClosed
      letₛ D_α := ⟪q ∈ B_η | q ≠ B_η ∧ Below_d(B_η, R_η, B_η, q, p₀) ∧
        force_at_sat_l[arr_mem_m] (ρD, B_η, R_η, B_η, q)⟫
      obtain_dep ⟨A_α, hAsub, hAanti, hAmax⟩ := antichain_subset_l hZFC O D_α
      have hAless := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAanti
      obtain_dep ⟨μ_α, hμαη, hAleq⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hAless
      obtainₛ (via [I.total c_α, kpair_unique_l M hZF.1]) P_α, hPα, G_p, hGpFun, hGpSpec :=
        ⟪q ∈ A_α ↦ w | KPair_d(w, c_α, q)⟫ using I
      have hcαV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α c_α
        (hRegη.isCardinal.1.transitive κ hκη α hα) hcα
      have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
        obtain_dep ⟨q, hqA, hKw⟩ := (hPα w).mp hw
        have hqB := ((hD_α q).mp (hAsub q hqA)).1
        balance [wd_pair_mem_l, hBsubV, hRegη.isLimitOrdinal]
      have hPleq : M.CardinalLessOrEqual I P_α μ_α := by
        have hSurj : M.IsSetSurjectiveOnto I G_p A_α P_α := fun w hw => by
          obtain_dep ⟨q, hqA, hKw⟩ := (hPα w).mp hw
          exact ⟨q, hqA, (hGpSpec q w).mpr ⟨hqA, hKw⟩⟩
        obtain_dep ⟨gA, hgA⟩ := hAleq
        balance [ZF.exists_compositionInjection] via [ZFC.surjection_bound_l I hZFC hGpFun hSurj]
      have hPV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPsubV
        (arr_card_lt_of_le_mem_l hZFC hRegη hμαη hPleq)
      exact ⟨P_α, hPV, (hAlSpec α P_α).mpr ⟨c_α, A_α, hcα,
        fun q hq => let hqD := (hD_α q).mp (hAsub q hq)
          ⟨hqD.1, hqD.2.1, hqD.2.2.1, (arr_forces_sp_iff_env4_l hZFC.1).mpr hqD.2.2.2⟩,
        hAanti,
        fun q hqB hne hbelow hfrc => hAmax q ((hD_α q).mpr ⟨hqB, hne, hbelow, (arr_forces_sp_iff_env4_l hZFC.1).mp hfrc⟩) hqB hne,
        hPα⟩⟩)
    letₛ P_ξ := ⟪⋃ (ranₛ(F_α) as C_fam)⟫
    have hPξNice : Lcoll_nice_sub_d M e₀ κ B_η P_ξ := fun w hw => by
      obtain_dep ⟨P, hPC, hwP⟩ := (hP_ξ w).mp hw
      obtain ⟨α, hαP⟩ := (hC_fam P).mp hPC
      obtain_dep ⟨c_α, A_α, hcα, hAsub, _, _, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
      exact_pack ⟨α, c_α, q, hFα.input_mem_of_pairMember hαP, hcα, (hAsub q hqA).1, (hAsub q hqA).2.1, hKw⟩
    have hPξSubV : M.MemberSubset P_ξ V_η := fun w hw => by
      obtain_dep ⟨α, s, q, hακ, hs, hqB, _, hKw⟩ := hPξNice w hw
      balance [wd_pair_mem_l, lcoll_check_v_mem_l, hRegη.isCardinal.1.transitive, hBsubV,
        hRegη.isLimitOrdinal]
    have hPξV := arr_union_in_v_eta_l hZFC hω hωη hκη hRegη hStrη hVη hFα hC_fam hP_ξ hPξSubV
    have hPξSound : ∀ w, M.mem w P_ξ → ∃ α c_α c_ξ' q, M.mem α κ ∧ Check_d M e₀ α c_α ∧ Check_d M e₀ ξ c_ξ' ∧
        KPair_d M w c_α q ∧ Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
          ⟨Surface.sp_cons c_α (Surface.sp_cons c_ξ' (Surface.sp_cons c_n (fun _ => α_F))), fun _ => B_η⟩ q := fun w hw => by
      obtain_dep ⟨P, hPC, hwP⟩ := (hP_ξ w).mp hw
      obtain ⟨α, hαP⟩ := (hC_fam P).mp hPC
      obtain_dep ⟨c_α, A_α, hcα, hAsub, _, _, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
      exact_pack ⟨α, c_α, c_ξ, q, hFα.input_mem_of_pairMember hαP, hcα, hcξ, hKw, (hAsub q hqA).2.2⟩
    have hPξComp : ∀ α, M.mem α κ → ∀ c_ξ' c_α r, Check_d M e₀ ξ c_ξ' → Check_d M e₀ α c_α →
        Below_d M B_η R_η B_η r p₀ → Forces_d M B_η R_η B_η arr_mem_m
          ⟨Surface.sp_cons c_α (Surface.sp_cons c_ξ' (Surface.sp_cons c_n (fun _ => α_F))), fun _ => B_η⟩ r →
        ∃ q, Entry_d M c_α q P_ξ ∧ Cmp_d M B_η R_η B_η r q := fun α hα c_ξ' c_α r hcξ' hcα hr hfrc => by
      obtain_dep ⟨P, _, hαP⟩ := hFα.2.2 α hα
      obtain_dep ⟨c_α', A_α, hcα', _, _, hAmax, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      have hEqcα := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ α c_α c_α' hcα hcα'
      have hEqcξ := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ ξ c_ξ' c_ξ hcξ' hcξ
      subst hEqcα; subst hEqcξ
      obtain_dep ⟨a, haA, hCmp⟩ := hAmax r hr.1 hr.2.1 hr hfrc
      obtain_dep ⟨w, hKw⟩ := I.total c_α a
      exact ⟨a, ⟨w, hKw, (hP_ξ w).mpr ⟨P, (hC_fam P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haA, hKw⟩⟩⟩, hCmp⟩
    by_cases hξEmpty : ∀ x, ¬ M.mem x ξ
    · letₛ τ := ⟪P_ξ ∪ K_perp⟫
      have hτNice : Lcoll_nice_sub_d M e₀ κ B_η τ := fun w hw =>
        ((hτ w).mp hw).elim (hPξNice w) (hKperpNice w)
      obtain_dep ⟨α₀, V₀, hα₀η, hV₀, hInV₀⟩ := ZF.v_list_bound_l I hZF hVη hRegη.isLimitOrdinal
        [P_ξ, K_perp] (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hPξV
          · rw [List.mem_singleton.mp hx]; exact hKperpV)
      have hτSubV₀ : M.MemberSubset τ V₀ := fun w hw => by
        rcases (hτ w).mp hw with hwP | hwK
        · exact v_transitive_l I hV₀ P_ξ (hInV₀ P_ξ (by simp)) w hwP
        · exact v_transitive_l I hV₀ K_perp (hInV₀ K_perp (by simp)) w hwK
      have hτV : M.mem τ V_η := (ZF.v_unfold_l I hZF hVη τ).mpr ⟨α₀, V₀, hα₀η, hV₀, hτSubV₀⟩
      exact ⟨τ, hτV, (hXiSpec ξ τ).mpr ⟨hτNice, P_ξ, hPξSound, hPξComp, fun _ => hτ, fun h => (h hξEmpty).elim⟩⟩
    · exact ⟨P_ξ, hPξV, (hXiSpec ξ P_ξ).mpr ⟨hPξNice, P_ξ, hPξSound, hPξComp,
        fun h => (hξEmpty h).elim, fun _ => rfl⟩⟩)
  have hNiceAll : ∀ ξ τ, M.PairMember I ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η := by
    intro ξ τ hξτ
    exact ⟨((hXiSpec ξ τ).mp (hFnSpec ξ τ hξτ)).1, hFn.output_mem_of_pairMember hξτ⟩
  have hSoundAll : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
      Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
      Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q := by
    intro ξ hξ τ hEnt α hα c_α c_ξ q hcα hcξ ⟨w, hKw, hwτ⟩ hqnAp
    obtain_dep ⟨_, P_ξ, hPξSnd, _, hEq0, hNeq0⟩ := (hXiSpec ξ τ).mp
      (hFnSpec ξ τ ((prep_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt))
    have hwP : M.mem w P_ξ := by
      by_cases hξ0 : ∀ x, ¬ M.mem x ξ
      · rcases (hEq0 hξ0 w).mp hwτ with hwP | hwK
        · exact hwP
        · obtain_dep ⟨_, _, a', _, _, ha'Ap, hKw'⟩ := hKperpMem w hwK
          obtain ⟨_, rfl⟩ := kpair_injective_l M hKw hKw'
          exact False.elim (hqnAp ha'Ap)
      · exact (hNeq0 hξ0) ▸ hwτ
    obtain_dep ⟨_, c_α', c_ξ', q', _, hcα', hcξ', hKw', hq'p₀, hq'Frc⟩ := hPξSnd w hwP
    obtain_dep ⟨hcEq, hqEq⟩ := kpair_injective_l M hKw hKw'
    have hEqξ := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ ξ c_ξ c_ξ' hcξ hcξ'
    rw [hcEq, hEqξ, hqEq]
    exact ⟨hq'p₀, (arr_forces_sp_iff_env4_l hZFC.1).mp hq'Frc⟩
  have hCompAll : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
      Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
      Forces_d M B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
      ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q := by
    intro ξ hξ τ hEnt α hα c_ξ c_α r hcξ hcα hr hfrc
    obtain_dep ⟨_, P_ξ, _, hPξCmp, hEq0, hNeq0⟩ := (hXiSpec ξ τ).mp
      (hFnSpec ξ τ ((prep_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt))
    obtain_dep ⟨q, ⟨w, hKw, hwP⟩, hCmp⟩ := hPξCmp α hα c_ξ c_α r hcξ hcα hr
      ((arr_forces_sp_iff_env4_l hZFC.1).mpr hfrc)
    refine ⟨q, ⟨w, hKw, ?_⟩, hCmp⟩
    by_cases hξ0 : ∀ x, ¬ M.mem x ξ
    · exact (hEq0 hξ0 w).mpr (Or.inl hwP)
    · exact (hNeq0 hξ0).symm ▸ hwP
  have hTopCovAll : M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
      ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀ := by
    obtain_dep ⟨τ₀, _, he₀τ₀⟩ := hFn.2.2 e₀ he₀η
    have hEnt₀ := (prep_pm_iff_l hZF.1 I F_n e₀ τ₀).mpr he₀τ₀
    obtain_dep ⟨_, P₀, _, _, hEq0, _⟩ := (hXiSpec e₀ τ₀).mp (hFnSpec e₀ τ₀ he₀τ₀)
    refine ⟨he₀η, τ₀, hEnt₀, fun α hα c_α hcα a haAp => ?_⟩
    obtain_dep ⟨w, hKw, hwK⟩ := hKperpCov α c_α a hα hcα haAp
    exact ⟨w, hKw, (hEq0 he₀ w).mpr (Or.inr hwK)⟩
  exact ⟨F_n, hFn.1, hFn.2.1, hNiceAll, hSoundAll, hCompAll, hTopCovAll⟩

/-- 从 `Coll(ω₁, < η)` 扩张中逐行可由 `e(η)` 满射枚举的 `ω`-序列 `NS_κ⁺` 预稠密族，
回拉构造地模型中的 `Ns_nice_array_d` 阵列 `T_arr`，并在任意接受 `p₀` 的泛型中恢复原族。 -/
theoremₛ ns_nice_array_from_ext_l
    {ω κ η V_η B_η R_η e₀ p₀ α_A α_F c_ω c_κ c_η}
    (hω : M.IsOmega ω) (_hωκ : M.mem ω κ) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber I κ ω) (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal I η) (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η) (hColη : Lcoll_d I ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η) (he₀Bne : e₀ ≠ B_η)
    (hTop : ∀ p, M.mem p B_η → Entry_d M p e₀ R_η) (he₀η : M.mem e₀ η)
    (hp₀B : M.mem p₀ B_η) (hp₀ne : p₀ ≠ B_η)
    (hcω : Check_d M e₀ ω c_ω) (hcκ : Check_d M e₀ κ c_κ) (hcη : Check_d M e₀ η c_η)
    (hAAN : Name_d M B_η α_A) (hAFN : Name_d M B_η α_F)
    (hForceExt : Forces_d M B_η R_η B_η (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
      (arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => B_η)) p₀) :
    ∃ T_arr,
      Ns_nice_array_d I ω κ η V_η e₀ B_η R_η T_arr ∧
      ∀ {U : M.Domain → Prop} (hU : Generic_d M B_η R_η B_η U), U e₀ → U p₀ →
        ∀ {e : M.Domain → (extension_l M Z B_η R_η B_η U).Domain},
          Function.Injective e →
          (∀ a y, (extension_l M Z B_η R_η B_η U).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
          (∀ a s, Check_d M e₀ a s → Qval_d M B_η R_η B_η U s (e a)) →
          ∀ {α_A_val α_F_val},
            Qval_d M B_η R_η B_η U α_A α_A_val →
            Qval_d M B_η R_η B_η U α_F α_F_val →
            ∀ {n F_n A_n A_n_val},
              M.mem n ω → Entry_d M n F_n T_arr →
              Ns_nice_fam_name_d M e₀ η F_n A_n →
              Qval_d M B_η R_η B_η U A_n A_n_val →
              (extension_l M Z B_η R_η B_η U).PairMember
                (kpair_interpretation_l _ (extension_ext_l O Z hU)
                  (internal_pair_l O Z hU))
                (e n) A_n_val α_A_val := by
  classical
  let hZF := Z
  have hBsubV : M.MemberSubset B_η V_η :=
    (lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη).1
  have hcκN : Name_d M B_η c_κ := by balance [check_name_l, check_range_l]
  -- 1. 构造与 `p₀` 不相容的极大反链 `A_perp`
  letₛ D_perp := ⟪a ∈ B_η | a ≠ B_η ∧ ¬ Cmp_d(B_η, R_η, B_η, a, p₀)⟫
  obtain_dep ⟨A_perp, hApSub, hApAnti, hApMax⟩ := antichain_subset_l hZFC O D_perp
  have hPerpD : (∀ a, M.mem a A_perp → M.mem a B_η ∧ a ≠ B_η ∧ ¬ Cmp_d M B_η R_η B_η a p₀) ∧
      ∀ r, M.mem r B_η → r ≠ B_η → ∃ v, Below_d M B_η R_η B_η v r ∧
        (Below_d M B_η R_η B_η v p₀ ∨ ∃ a, M.mem a A_perp ∧ Below_d M B_η R_η B_η v a) := by
    refine ⟨fun a ha => (hD_perp a).mp (hApSub a ha), fun r hrB hrne => ?_⟩
    by_cases hCmp : Cmp_d M B_η R_η B_η r p₀
    · obtain_dep ⟨v, hvr, hvp₀⟩ := hCmp
      exact ⟨v, hvr, Or.inl ⟨hvr.1, hvr.2.1, hvp₀⟩⟩
    · obtain_dep ⟨a, haAp, v, hvr, hva⟩ := hApMax r ((hD_perp r).mpr ⟨hrB, hrne, hCmp⟩) hrB hrne
      exact ⟨v, hvr, Or.inr ⟨a, haAp, ⟨hvr.1, hvr.2.1, hva⟩⟩⟩
  have hApLess := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hApAnti
  obtain_dep ⟨μ_p, hμpη, hApLeq⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hApLess
  -- 2. 将 `{⟨c_α, a⟩ | α ∈ κ ∧ a ∈ A_perp}` 打包成 `K_perp ∈ V_η`
  let ρPerp : Env M 2 := (⟨Fin.elim0, fun _ => A_perp⟩ : Env M 0) |>.push e₀ |>.push A_perp
  let φPerp : BinarySchema 2 := { code := closedₛ arr_perp_piece_m }
  have hPerpSpec α P : φPerp.denote ρPerp α P ↔
      ∃ s, Check_d M e₀ α s ∧ ∀ w, M.mem w P ↔ ∃ a, M.mem a A_perp ∧ KPair_d M w s a := by
    have hRaw : φPerp.denote ρPerp α P ↔ Arr_perp_piece_d P α A_perp e₀ :=
      arr_perp_piece_sat_l hZFC.1 ((ρPerp.push α).push P)
    exact hRaw
  obtain_dep ⟨F_perp, hFperp, hFperpSpec⟩ := ZFC.uniformize_formula_l I hZFC φPerp ρPerp (X := κ) (Y := V_η) (fun α hα => by
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF he₀B α
    obtainₛ (via [I.total s, kpair_unique_l M hZF.1]) P_α, hPα, G_p, hGpFun, hGpSpec :=
      ⟪a ∈ A_perp ↦ w | KPair_d(w, s, a)⟫ using I
    have hsV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α s (hRegη.isCardinal.1.transitive κ hκη α hα) hs
    have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
      obtain_dep ⟨a, haAp, hKw⟩ := (hPα w).mp hw
      balance [wd_pair_mem_l, hBsubV, (hPerpD.1 a haAp).1, hRegη.isLimitOrdinal]
    have hPleq : M.CardinalLessOrEqual I P_α μ_p := by
      have hSurj : M.IsSetSurjectiveOnto I G_p A_perp P_α := fun w hw => by
        obtain_dep ⟨a, haAp, hKw⟩ := (hPα w).mp hw
        exact ⟨a, haAp, (hGpSpec a w).mpr ⟨haAp, hKw⟩⟩
      obtain_dep ⟨gA, hgA⟩ := hApLeq
      balance [ZF.exists_compositionInjection] via [ZFC.surjection_bound_l I hZFC hGpFun hSurj]
    have hPless := arr_card_lt_of_le_mem_l hZFC hRegη hμpη hPleq
    exact ⟨P_α, (by balance [lcoll_small_sub_v_eta_l]), (hPerpSpec α P_α).mpr ⟨s, hs, hPα⟩⟩)
  letₛ K_perp := ⟪⋃ (ranₛ(F_perp) as C_perp)⟫
  have hKperpMem : ∀ w, M.mem w K_perp →
      ∃ α s a, M.mem α κ ∧ Check_d M e₀ α s ∧ M.mem a A_perp ∧ KPair_d M w s a := fun w hw => by
    obtain_dep ⟨P, hPC, hwP⟩ := (hK_perp w).mp hw
    obtain ⟨α, hαP⟩ := (hC_perp P).mp hPC
    obtain_dep ⟨s, hs, hPspec⟩ := (hPerpSpec α P).mp (hFperpSpec α P hαP)
    obtain_dep ⟨a, haAp, hKw⟩ := (hPspec w).mp hwP
    exact_pack ⟨α, s, a, hFperp.input_mem_of_pairMember hαP, hs, haAp, hKw⟩
  have hKperpNice : Lcoll_nice_sub_d M e₀ κ B_η K_perp := fun w hw => by
    obtain_dep ⟨α, s, a, hα, hs, haAp, hKw⟩ := hKperpMem w hw
    exact_pack ⟨α, s, a, hα, hs, (hPerpD.1 a haAp).1, (hPerpD.1 a haAp).2.1, hKw⟩
  have hKperpSubV : M.MemberSubset K_perp V_η := fun w hw => by
    obtain_dep ⟨α, s, a, hα, hs, haAp, hKw⟩ := hKperpMem w hw
    balance [wd_pair_mem_l, lcoll_check_v_mem_l, hRegη.isCardinal.1.transitive, hBsubV,
      (hPerpD.1 a haAp).1, hRegη.isLimitOrdinal]
  have hKperpV := arr_union_in_v_eta_l hZFC hω hωη hκη hRegη hStrη hVη hFperp hC_perp hK_perp hKperpSubV
  have hKperpCov : ∀ α c_α a, M.mem α κ → Check_d M e₀ α c_α → M.mem a A_perp → Entry_d M c_α a K_perp := by
    intro α c_α a hα hcα haAp
    obtain_dep ⟨P, _, hαP⟩ := hFperp.2.2 α hα
    obtain_dep ⟨s, hs, hPspec⟩ := (hPerpSpec α P).mp (hFperpSpec α P hαP)
    have hEqs := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ α s c_α hs hcα
    subst s
    obtain_dep ⟨w, hKw⟩ := I.total c_α a
    exact ⟨w, hKw, (hK_perp w).mpr ⟨P, (hC_perp P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haAp, hKw⟩⟩⟩
  -- 3. 对 `n ∈ ω` 均匀化整张阵列 `T_arr : ω → 𝒫(η × V_η)`
  letₛ P_row := ⟪𝒫((η × V_η as Prod_row))⟫ using I
  let ρT : Env M 8 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
    |>.push p₀ |>.push κ |>.push η |>.push α_F |>.push A_perp
  let φT : BinarySchema 8 := { code := closedₛ arr_row_spec_m }
  have hTSpec n F_n : φT.denote ρT n F_n ↔
      ∃ c_n, Check_d M e₀ n c_n ∧
        M.IsSetFunction I F_n ∧ M.IsDomainOf I η F_n ∧
        (∀ ξ τ, M.mem ξ η → Entry_d M ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ) ∧
        (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
          Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
            Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
              (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
        (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
          Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
          Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
          ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q) ∧
        (M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
          ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀) := by
    have hRaw : φT.denote ρT n F_n ↔ Arr_row_spec_d I F_n n A_perp α_F η κ p₀ e₀ R_η B_η :=
      readₛ arr_row_spec_sat_l I hZFC.1 ((ρT.push n).push F_n)
    dsimp only [Arr_row_spec_d, Arr_sound_d, Arr_comp_d] at hRaw
    refine hRaw.trans (exists_congr fun c_n => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))))))
    · refine forall_congr' fun ξ => imp_congr_right fun _ => forall_congr' fun τ =>
        imp_congr_right fun _ => forall_congr' fun α => imp_congr_right fun _ =>
        forall_congr' fun c_α => forall_congr' fun c_ξ => forall_congr' fun q =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => and_congr Iff.rfl (arr_forces_sp_iff_env4_l hZFC.1)
    · refine forall_congr' fun ξ => imp_congr_right fun _ => forall_congr' fun τ =>
        imp_congr_right fun _ => forall_congr' fun α => imp_congr_right fun _ =>
        forall_congr' fun c_ξ => forall_congr' fun c_α => forall_congr' fun r =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr (arr_forces_sp_iff_env4_l hZFC.1) Iff.rfl
  obtain_dep ⟨T_arr, hT, hTSat⟩ := ZFC.uniformize_formula_l I hZFC φT ρT (X := ω) (Y := P_row) (fun n _ => by
    obtain_dep ⟨c_n, hcn, _, _⟩ := zf_check_l M hZF he₀B n
    obtain_dep ⟨F_n, hFnFun, hFnDom, hNiceAll, hSoundAll, hCompAll, hTopCovAll⟩ :=
      arr_row_build_l hZFC hω _hωκ hωη hκ hκη hRegη hStrη hVη hColη O
        he₀ he₀B he₀η hBsubV hKperpNice hKperpV hKperpMem hKperpCov hcn
    have hFnInRow : M.mem F_n P_row := (hP_row F_n).mpr fun q hq => by
      obtain_dep ⟨ξ, τ, hξτC⟩ := hFnFun.1 q hq
      have hPm : M.PairMember I ξ τ F_n := ⟨q, hξτC, hq⟩
      have hξ := (hFnDom ξ).mpr ⟨τ, hPm⟩
      have hτV := (hNiceAll ξ τ hPm).2
      exact (hProd_row q).mpr ⟨ξ, hξ, τ, hτV, hξτC⟩
    exact ⟨F_n, hFnInRow, (hTSpec n F_n).mpr ⟨c_n, hcn, hFnFun, hFnDom,
      fun ξ τ hξ hEnt => (hNiceAll ξ τ ((prep_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt)).1,
      hSoundAll, hCompAll, hTopCovAll⟩⟩)
  have hRowTauV : ∀ n F_n, M.PairMember I n F_n T_arr → ∀ ξ τ, M.PairMember I ξ τ F_n → M.mem τ V_η := by
    intro n F_n hnFn ξ τ ⟨q, hqPair, hqFn⟩
    have hFnIn : M.mem F_n P_row := hT.output_mem_of_pairMember hnFn
    obtain_dep ⟨ξ', _, τ', hτ'V, hqPair'⟩ := (hProd_row q).mp ((hP_row F_n).mp hFnIn q hqFn)
    exact (kpair_injective_l M ((prep_kpair_iff_l hZF.1 I q ξ τ).mp hqPair)
      ((prep_kpair_iff_l hZF.1 I q ξ' τ').mp hqPair')).2 ▸ hτ'V
  refine ⟨T_arr, ⟨hT.1, hT.2.1, he₀, he₀B, fun n F_n hnFn => ?_⟩, ?_⟩
  · have hnω := hT.input_mem_of_pairMember hnFn
    obtain_dep ⟨c_n, hcn, hFnFun, hFnDom, hNiceRow, hSoundRow, hCompRow, hTopCovRow⟩ :=
      (hTSpec n F_n).mp (hTSat n F_n hnFn)
    obtain_dep ⟨A_n, hFam⟩ := ns_nice_fam_name_exists_l hZF e₀ η F_n
    have hAnN := ns_nice_fam_name_name_l hZF he₀B hNiceRow hFam
    have hForceRow := arr_row_force_predense_l hZFC O he₀B he₀Bne hTop hp₀B hp₀ne hnω
      hcω hcκ hcη hcn hcκN hAAN hAFN hAnN hForceExt hPerpD hFnFun hFnDom hNiceRow hFam
      hSoundRow hCompRow hTopCovRow
    exact_pack ⟨hFnFun, hFnDom,
      fun ξ τ hPm => ⟨hNiceRow ξ τ ((hFnDom ξ).mpr ⟨τ, hPm⟩) ((prep_pm_iff_l hZF.1 I F_n ξ τ).mp hPm),
        by balance [hRowTauV]⟩,
      c_κ, A_n, hcκ, hFam, hForceRow⟩
  · intro U hU he₀U hp₀U e hi he hv α_A_val α_F_val hAAVal hAFVal n F_n A_n A_n_val hnω hnFn hFam hAnVal
    have hUFn : M.PairMember I n F_n T_arr := by balance [Iff.mpr, prep_pm_iff_l, hZF.1]
    obtain_dep ⟨c_n, hcn, _, hFnDom, hNiceRow, hSoundRow, hCompRow, _⟩ :=
      (hTSpec n F_n).mp (hTSat n F_n hUFn)
    let E := extension_l M hZF B_η R_η B_η U
    let hEext := extension_ext_l O hZF hU
    let J := kpair_interpretation_l E hEext (internal_pair_l O hZF hU)
    have hPerpDisj : ∀ a, M.mem a A_perp → ¬ Cmp_d M B_η R_η B_η a p₀ :=
      fun a ha => (hPerpD.1 a ha).2.2
    let σExt : Env M 5 := arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => α_A)
    let ξExt : Env E 5 := arr_env5_d (e ω) (e κ) (e η) α_A_val α_F_val (fun _ => α_A_val)
    have hEnvExt : Env_val_d hZF σExt ξExt := fun v => by
      cases v with
      | free _ => exact hAAVal
      | bound i =>
        obtain_dep ⟨k, _⟩ := i
        match k with
        | 0 => exact hv _ _ hcω
        | 1 => exact hv _ _ hcκ
        | 2 => exact hv _ _ hcη
        | 3 => exact hAAVal
        | _ + 4 => exact hAFVal
    have hForceExt' : Forces_d M B_η R_η B_η
        (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) σExt p₀ :=
      (forces_env_l (B := B_η) (R := R_η) (z := B_η) hZF.1
        (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
        (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
        (arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => B_η)) σExt (fun _ => rfl) p₀).mp hForceExt
    obtain_dep ⟨_, hAADom, hAFFun, hAFDom, hExtAll⟩ :=
      (arr_ext_spec_sat_l hEext J ξExt (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
        ((forcing_truth_l O hZF hU (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
          (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) σExt ξExt hEnvExt).mp ⟨p₀, hp₀U, hForceExt'⟩)
    have henω : E.mem (e n) (e ω) := (he ω (e n)).mpr ⟨n, hnω, rfl⟩
    obtain_dep ⟨A', hPairA'⟩ := (hAADom (e n)).mp henω
    obtain_dep ⟨f', hPairf'⟩ := (hAFDom (e n)).mp henω
    obtain_dep ⟨hPredA', hf'Fn, hf'Surj⟩ := hExtAll (e n) A' f' hPairA' hPairf'
    have hEqA' := arr_row_eval_eq_l hZF O hU (hEKext := hEext) (J := J)
      he₀U hp₀U e hi he hv hPerpDisj hFnDom hNiceRow hFam
      hSoundRow hCompRow hcn hAFN hAFVal hf'Fn hf'Surj hPredA'.1 hPairf' hAFFun hAnVal
    exact hEqA' ▸ hPairA'

end ArrayAssembly

end

end YesMetaZFC.SetTheory.Pmax.Prep
