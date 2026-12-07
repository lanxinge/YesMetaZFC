import YesMetaZFC.SetTheory.Pmax.Prep.SemiproperLift
import YesMetaZFC.SetTheory.FinitaryDirected

/-! # §7.2 半适当坏壳平稳性与可数族联合捕获

对应 `PMAX_MAXIMALITY.md` §7.2 第 4–5 步：
1. `sp_bad_hchi_stationary_l`：若 `A ⊆ 𝒫(κ)` 在核心 `W = V_{κ+ω}` 上非半适当，
   则其在任意含核心的正则 `H(χ)` 上沿任意 club 均残留无法捕获 `A` 的可数壳；
2. `sp_hchi_lift_from_semiproper_l`：利用核心上目击 club `C_W ∈ X` 的迹 `X ∩ W ∈ C_W`
   与 `sp_lift_hchi_l`，将单个半适当族 `A` 的捕获提升至 `H(χ)`；
3. `sp_countable_families_l`：在 `H(χ)` 中先由 `cc_trace_club_l` 命中 `E ∈ NS_κ⁺` 得到
   初壳 `X₀`，再沿 `indexed_choice_l` 逐个捕获可数多半适当族 `(A_n)_{n < ω}` 并取定向并。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

section CoreHelpers

/-- 核心 `W = V_{κ+ω}` 包含整个 `κ`。 -/
private theorem sp_kappa_sub_core_l (hZF : M.Models ZF) {ω κ ℓ W : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W) : M.MemberSubset κ W := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value
    (hω.isLimitOrdinal hKP) hAdd
  obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
  have hκℓ : M.mem κ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr
    (Or.inr ⟨e₀, he₀ω, (ZF.ordinalAddition_zero_iff hZF I he₀).mpr rfl⟩)
  exact fun ξ hξ => ZF.v_ordinal_mem_l I hZF hW (hLim.1.transitive κ hκℓ ξ hξ)

end CoreHelpers

section BadHChiStationary

/-- 若 `A ⊆ 𝒫(κ)` 不半适当，则对任意包含核心 `W = V_{κ+ω}` 的正则 `H(χ)` 与其上 club `C_H`，
    `C_H` 中存在不能在保 `κ`-迹下扩壳捕获 `A` 的可数初等子模型。 -/
theorem sp_bad_hchi_stationary_l (hZFC : M.Models ZFC)
    {ω κ ℓ W χ H cH RH A C_H : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hωκ : M.mem ω κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ W)
    (hSubκ : ∀ B, M.mem B A → M.MemberSubset B κ)
    (hNegSp : ¬ Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ A)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (hMH : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH H RH)
    (hWH : M.mem W H)
    (hCH : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω H C_H) :
    ∃ X, M.mem X C_H ∧ ¬ ∃ Y dY SY,
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH dY H RH Y SY ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cH dY ∧
      M.MemberSubset X Y ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω ∧
      (∀ ξ, M.mem ξ κ → (M.mem ξ Y ↔ M.mem ξ X)) ∧
      Sp_capture_d κ A Y := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hAW : M.mem A W := sp_pow_sub_core_mem_l hZF hω hκ hAdd hW hSubκ
  have hκSubW : M.MemberSubset κ W := sp_kappa_sub_core_l hZF hω hκ hAdd hW
  have hHtr := ZF.h_transitive_l I hZF hH
  have hWtr := v_transitive_l I hW
  have hWitness : ∃ cW RW, Smem_d I cW W RW ∧
      ∀ C, Cc_club_d I ω W C → ∃ X₀, M.mem X₀ C ∧ M.mem A X₀ ∧
        ¬ ∃ Y₀, Sp_hull_ext_d I ω κ cW W RW A X₀ Y₀ := by
    exact Classical.byContradiction fun hNo => hNegSp fun ℓ' W' cW RW hAdd' hW' hMcW _ => by
      obtain_dep ⟨_, _, hUniq⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.isOrdinal hKP)
      have hℓEq : ℓ' = ℓ := (hUniq ℓ' hAdd').trans (hUniq ℓ hAdd).symm
      subst ℓ'
      have hWEq : W' = W := ZF.v_unique_l I hZF hW' hW
      subst W'
      exact Classical.byContradiction fun hNoC => hNo ⟨cW, RW, hMcW, fun C hC =>
        Classical.byContradiction fun hNoX => hNoC ⟨C, hC, fun X₀ hX₀ hAX₀ =>
          Classical.byContradiction fun hNoY => hNoX ⟨X₀, hX₀, hAX₀, hNoY⟩⟩⟩
  obtain_dep ⟨cW, RW, hMcW, hNoClub⟩ := hWitness
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  obtain ⟨U₁, hU₁⟩ := KP.exists_insert hKP e₀ ω
  obtain ⟨U₂, hU₂⟩ := KP.exists_insert hKP U₁ W
  obtain_dep ⟨U, hU⟩ := KP.exists_insert hKP U₂ C_H
  have hUcnt : M.CardinalLessOrEqual I U ω := by
    have h0 := ZF.finite_countable_l I hZF hω (ZF.finite_empty_l I hZF hω he₀)
    have h1 := ZF.countable_insert_l I hZF hω h0 hU₁
    have h2 := ZF.countable_insert_l I hZF hω h1 hU₂
    exact ZF.countable_insert_l I hZF hω h2 hU
  have hUmem x : M.mem x U ↔ x = ω ∨ x = W ∨ x = C_H := by
    simp only [hU, hU₂, hU₁, iff_false_intro (he₀ x), false_or, or_assoc]
  obtain_dep ⟨Θ, H_Θ, hΘ, hωΘ, hH_Θ, hU_Θ⟩ := ZFC.h_cover_l I hZFC hω U
  have hΘtr := ZF.h_transitive_l I hZF hH_Θ
  have hU_sub_Θ : M.MemberSubset U H_Θ := fun x hx => hΘtr U hU_Θ x hx
  have hW_Θ : M.mem W H_Θ := hU_sub_Θ W ((hUmem W).mpr (Or.inr (Or.inl rfl)))
  have hW_sub_Θ : M.MemberSubset W H_Θ := hΘtr W hW_Θ
  have hω_Θ : M.mem ω H_Θ := hU_sub_Θ ω ((hUmem ω).mpr (Or.inl rfl))
  obtain_dep ⟨cΘ, RΘ, hMΘ⟩ := smdl_membership_l I hZF ⟨ω, hω_Θ⟩
  obtain_dep ⟨C_W, hCW, hCW_trace⟩ := selem_trace_club_l I hZFC hω hMΘ.1 hU_sub_Θ hUcnt hW_sub_Θ
  obtain_dep ⟨X₀, hX₀_CW, _, hX₀_bad⟩ := hNoClub C_W hCW
  obtain_dep ⟨Z, dZ, SZ, hSubZ, heZ, hUZ, hZcnt, hX₀Spec⟩ := hCW_trace X₀ hX₀_CW
  obtain_dep ⟨X, hXSpec⟩ := KP.intersection_exists_d hKP Z H
  have hωZ : M.mem ω Z := hUZ ω ((hUmem ω).mpr (Or.inl rfl))
  have hCH_Z : M.mem C_H Z := hUZ C_H ((hUmem C_H).mpr (Or.inr (Or.inr rfl)))
  have hX_CH : M.mem X C_H := selem_club_mem_l hZFC hω hΘ hωΘ hH_Θ hMΘ hSubZ heZ hωZ hCH_Z hZcnt hCH hXSpec
  refine ⟨X, hX_CH, fun ⟨Y, dY, SY, hSubY, heY, hXY, hYcnt, hYκ, hCap⟩ => hX₀_bad ?_⟩
  obtain ⟨Y₀, hY₀Spec⟩ := KP.intersection_exists_d hKP Y W
  have hωH : M.mem ω H := ZF.h_ordinal_l I hZF hχ.isLimitOrdinal hH hωχ
  have hWZ : M.mem W Z := hUZ W ((hUmem W).mpr (Or.inr (Or.inl rfl)))
  have hWY : M.mem W Y := hXY W ((hXSpec W).mpr ⟨hWZ, hWH⟩)
  have hωY : M.mem ω Y := hXY ω ((hXSpec ω).mpr ⟨hωZ, hωH⟩)
  have hY₀_ne : ∃ z, M.mem z Y₀ := ⟨ω, (hY₀Spec ω).mpr ⟨hωY, hκSubW ω hωκ⟩⟩
  obtain_dep ⟨d₀, S₀, hSub₀, he₀'⟩ := selem_restrict_l hZF hω hMH hHtr hMcW hWH (hHtr W hWH)
    hSubY heY hWY hY₀Spec hY₀_ne
  obtain ⟨f₁, hf₁⟩ := ZF.exists_inclusionInjection hZF I (fun z hz => ((hY₀Spec z).mp hz).1)
  obtain ⟨f₂, hf₂⟩ := hYcnt
  obtain_dep ⟨B, b, hBA, hBY, hbSpec, hbB⟩ := hCap
  have hBW : M.mem B W := hWtr A hAW B hBA
  refine_pack ⟨Y₀, fun z hz => ((hY₀Spec z).mp hz).2, ZF.exists_compositionInjection hZF I hf₁ hf₂,
    fun z hz => ?_, fun ξ hξ => ?_, ⟨d₀, S₀, hSub₀, he₀'⟩, B, b, hBA, (hY₀Spec B).mpr ⟨hBY, hBW⟩,
    fun x => (hbSpec x).trans ⟨fun ⟨hxY, hxκ⟩ => ⟨(hY₀Spec x).mpr ⟨hxY, hκSubW x hxκ⟩, hxκ⟩,
      fun ⟨hxY₀, hxκ⟩ => ⟨((hY₀Spec x).mp hxY₀).1, hxκ⟩⟩, hbB⟩
  · obtain_dep ⟨hzZ, hzW⟩ := (hX₀Spec z).mp hz
    exact (hY₀Spec z).mpr ⟨hXY z ((hXSpec z).mpr ⟨hzZ, hHtr W hWH z hzW⟩), hzW⟩
  · have hξW := hκSubW ξ hξ
    have hξH := hHtr W hWH ξ hξW
    exact (hY₀Spec ξ).trans ((and_iff_left hξW).trans ((hYκ ξ hξ).trans
      ((hXSpec ξ).trans ((and_iff_left hξH).trans ((and_iff_left hξW).symm.trans (hX₀Spec ξ).symm)))))

end BadHChiStationary

section SemiproperFamilies

/-- 在已给出目击 club `C_W ∈ X` 时，按迹 `X ∩ W ∈ C_W` 将半适当捕获提升至 `H(χ)`。 -/
theorem sp_hchi_lift_from_semiproper_l (hZFC : M.Models ZFC)
    {ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf cW RW A C_W X : M.Domain}
    (hPack : Sp_pack_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf)
    (hMc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cW W RW)
    (hSubκ : ∀ B, M.mem B A → M.MemberSubset B κ)
    (hCW : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W C_W)
    (hExtCW : ∀ X₀, M.mem X₀ C_W → M.mem A X₀ →
      ∃ Y₀, Sp_hull_ext_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ cW W RW A X₀ Y₀)
    (hCW_X : M.mem C_W X) (hAX : M.mem A X)
    (hSubX : M.MemberSubset X H)
    (hX_cnt : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) X ω)
    (hClosedX : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf X) :
    ∃ Y dY SY,
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH dY H RH Y SY ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cH dY ∧
      M.MemberSubset X Y ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf Y ∧
      (∀ ξ, M.mem ξ κ → (M.mem ξ Y ↔ M.mem ξ X)) ∧
      Sp_capture_d κ A Y := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨dX, SX, hSubX', heX, hωX, _, _, _, _, _, _, _, _, _⟩ :=
    hPack.closed_props_l hZFC hSubX hClosedX
  obtain ⟨X₀, hX₀⟩ := KP.intersection_exists_d hKP X W
  have hX₀_CW : M.mem X₀ C_W := sp_club_trace_mem_l hZFC hPack.omega hPack.reg hPack.omega_lt_chi
    hPack.hset hPack.hmem hSubX' heX hωX hCW_X hX_cnt hCW hX₀
  have hAW : M.mem A W := sp_pow_sub_core_mem_l hZF hPack.omega (hPack.hartogs.isCardinal hZF I).1
    hPack.add hPack.core hSubκ
  obtain ⟨Y₀, hExtY₀⟩ := hExtCW X₀ hX₀_CW ((hX₀ A).mpr ⟨hAX, hAW⟩)
  obtain_dep ⟨Y, dY, SY, hSubY, heY, hXY, _, hYcnt, hClosedY, _, hYκ, hCap⟩ :=
    sp_lift_hchi_l hZFC hPack hMc hSubX hX_cnt hClosedX hX₀ hExtY₀
  exact_pack ⟨Y, dY, SY, hSubY, heY, hXY, hYcnt, hClosedY, hYκ, hCap⟩

/-- 可数个内部半适当族在 `H(χ)` 内于任意地面平稳集 `E` 处可同时被同一个保迹可数初等子模型 `Y` 捕获。 -/
theorem sp_countable_families_l (hZFC : M.Models ZFC)
    {ω κ ℓ W cW RW A_seq E U₀ : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ W)
    (hMc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cW W RW)
    (hA_fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) A_seq ω W)
    (hA_sp : ∀ n A, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) n A A_seq →
      (∀ B, M.mem B A → M.MemberSubset B κ) ∧
        Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ A)
    (hE : Oc_stationary_d κ E)
    (hU₀ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) U₀ ω) :
    ∃ χ H cH RH S_H T_inf D_inf K_inf Y dY SY b,
      Sp_pack_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
        ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf ∧
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH dY H RH Y SY ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cH dY ∧
      M.MemberSubset U₀ Y ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf Y ∧
      M.mem b E ∧ M.mem b κ ∧ (∀ x, M.mem x b ↔ M.mem x Y ∧ M.mem x κ) ∧
      ∀ n A, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) n A A_seq →
        Sp_capture_d κ A Y := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hκOrd := (hκ.isCardinal hZF I).1
  obtain_dep ⟨PW, hPW⟩ := ZF.exists_powerSet hZF W
  obtain_dep ⟨PPW, hPPW⟩ := ZF.exists_powerSet hZF PW
  -- 1. 由 `uniformize_formula_l` 为每个 `n ∈ ω` 选出目击 `Sp_semiproper_d` 的 club `C_n ∈ 𝒫(𝒫(W))`
  let ρC : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ).push cW).push W).push RW).push A_seq
  let φC : BinarySchema 6 := {
    code := closedₛ .existsE (.conj
      (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
      (.conj (cc_club_m kpair_convention_l (.bound 8) (.bound 5) (.bound 1))
        (Formula.forallMem (.bound 1) (.imp (.mem (.bound 1) .newest)
          (.existsE (sp_hull_ext_m (𝒞 := kpair_convention_l) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
            (.bound 2) (.bound 1) .newest)))))) }
  have hφC n C : φC.denote ρC n C ↔
      ∃ A, M.PairMember I n A A_seq ∧ Cc_club_d I ω W C ∧
        ∀ X₀, M.mem X₀ C → M.mem A X₀ → ∃ Y₀, Sp_hull_ext_d I ω κ cW W RW A X₀ Y₀ := by
    simp only [schema_eval, φC, ρC, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, cc_club_sat_l I hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      sp_hull_ext_sat_l (kp_pair_l hKP) hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨C_seq, hCseqFn, hCseqSpec⟩ := ZFC.uniformize_formula_l I hZFC φC ρC (X := ω) (Y := PPW)
    (fun n hn => by
      obtain_dep ⟨A, hAW, hnA⟩ := hA_fn.2.2 n hn
      obtain_dep ⟨_, hSp⟩ := hA_sp n A hnA
      obtain_dep ⟨C, hCW, hExt⟩ := hSp ℓ W cW RW hAdd hW hMc hAW
      have hCPPW : M.mem C PPW := (hPPW C).mpr fun X₀ hX₀ => (hPW X₀).mpr (hCW.members X₀ hX₀).1
      exact ⟨C, hCPPW, (hφC n C).mpr ⟨A, hnA, hCW, hExt⟩⟩)
  -- 2. 将所有参数打入可数种子并取覆盖的正则 `H(χ)` 与全层 Skolem 包 `Sp_pack_d`
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  obtain_dep ⟨e₀', he₀', he₀'ω⟩ := hω.1.1
  have he₀Eq : e₀ = e₀' := hZF.1.eq_of_same_members e₀ e₀' fun z => iff_of_false (he₀ z) (he₀' z)
  have he₀ω : M.mem e₀ ω := he₀Eq ▸ he₀'ω
  obtain ⟨S₁, hS₁⟩ := KP.exists_insert hKP e₀ ω
  obtain ⟨S₂, hS₂⟩ := KP.exists_insert hKP S₁ κ
  obtain ⟨S₃, hS₃⟩ := KP.exists_insert hKP S₂ ℓ
  obtain ⟨S₄, hS₄⟩ := KP.exists_insert hKP S₃ W
  obtain ⟨S₅, hS₅⟩ := KP.exists_insert hKP S₄ PW
  obtain ⟨S₆, hS₆⟩ := KP.exists_insert hKP S₅ PPW
  obtain ⟨S₇, hS₇⟩ := KP.exists_insert hKP S₆ cW
  obtain ⟨S₈, hS₈⟩ := KP.exists_insert hKP S₇ RW
  obtain ⟨S₉, hS₉⟩ := KP.exists_insert hKP S₈ A_seq
  obtain ⟨S₁₀, hS₁₀⟩ := KP.exists_insert hKP S₉ C_seq
  obtain ⟨S₁₁, hS₁₁⟩ := KP.exists_insert hKP S₁₀ E
  obtain_dep ⟨Seed, hSeed⟩ := KP.exists_unionOfTwo hKP U₀ S₁₁
  have hS₁₁_cnt : M.CardinalLessOrEqual I S₁₁ ω := by
    have h0 := ZF.finite_countable_l I hZF hω (ZF.finite_empty_l I hZF hω he₀)
    have h1 := ZF.countable_insert_l I hZF hω h0 hS₁
    have h2 := ZF.countable_insert_l I hZF hω h1 hS₂
    have h3 := ZF.countable_insert_l I hZF hω h2 hS₃
    have h4 := ZF.countable_insert_l I hZF hω h3 hS₄
    have h5 := ZF.countable_insert_l I hZF hω h4 hS₅
    have h6 := ZF.countable_insert_l I hZF hω h5 hS₆
    have h7 := ZF.countable_insert_l I hZF hω h6 hS₇
    have h8 := ZF.countable_insert_l I hZF hω h7 hS₈
    have h9 := ZF.countable_insert_l I hZF hω h8 hS₉
    have h10 := ZF.countable_insert_l I hZF hω h9 hS₁₀
    exact ZF.countable_insert_l I hZF hω h10 hS₁₁
  have hSeed_cnt := ZF.countable_union_two_l I hZF hω hU₀ hS₁₁_cnt hSeed
  have hS₁₁_mem x : M.mem x S₁₁ ↔
      x = ω ∨ x = κ ∨ x = ℓ ∨ x = W ∨ x = PW ∨ x = PPW ∨ x = cW ∨ x = RW ∨ x = A_seq ∨ x = C_seq ∨ x = E := by
    simp only [hS₁₁, hS₁₀, hS₉, hS₈, hS₇, hS₆, hS₅, hS₄, hS₃, hS₂, hS₁, iff_false_intro (he₀ x), false_or, or_assoc]
  have hSeed_s x (hx : M.mem x S₁₁) : M.mem x Seed := (hSeed x).mpr (Or.inr hx)
  obtain_dep ⟨χ, H, hχ, hωχ, hH, hSeedH⟩ := ZFC.h_cover_l I hZFC hω Seed
  have hHtr := ZF.h_transitive_l I hZF hH
  have hSeed_sub_H : M.MemberSubset Seed H := fun x hx => hHtr Seed hSeedH x hx
  have hωH := hSeed_sub_H ω (hSeed_s ω ((hS₁₁_mem ω).mpr (Or.inl rfl)))
  have hκH : M.mem κ H := hSeed_sub_H κ (hSeed_s κ ((hS₁₁_mem κ).mpr (Or.inr (Or.inl rfl))))
  have hκ_sub_H : M.MemberSubset κ H := hHtr κ hκH
  have hWH : M.mem W H := hSeed_sub_H W (hSeed_s W ((hS₁₁_mem W).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  obtain_dep ⟨cH, RH, hMH⟩ := smdl_membership_l I hZF ⟨ω, hωH⟩
  obtain_dep ⟨S_H, T_inf, D_inf, K_inf, hPack⟩ :=
    sp_skolem_pack_exists_l hZFC hω hχ hωχ hH hMH hκ hAdd hW hWH
  -- 3. 在 `H` 的 `K_inf`-闭壳 club 上取迹命中 `E` 的初壳 `X₀`
  obtain_dep ⟨C_all, hC_all, hCallSpec⟩ := ZFC.cc_all_l I hZFC hω H
  obtain_dep ⟨C_above, hC_above, hCabSpec⟩ := Ideal.cc_club_above_l I hZF hω hC_all hSeed_sub_H hSeed_cnt
  obtain_dep ⟨C_fc, hC_fc, hCfcSpec⟩ := ZFC.fc_club_refine_l I hZFC hω hPack.space hPack.domain
    hPack.graph hPack.labels_count hC_above
  obtain_dep ⟨F_tr, C₀, hFtrFn, hC₀, _, hFtrSpec⟩ := Ideal.cc_trace_club_l I hZFC hω hκ hκ_sub_H hC_fc
  obtain_dep ⟨b, hbE, hbC₀⟩ := hE.2 C₀ hC₀
  have hbκ : M.mem b κ := hC₀.1.1 b hbC₀
  obtain_dep ⟨X₀, hX₀_Cfc, hbX₀⟩ := hFtrFn.2.2 b hbκ
  have hX₀_ab : M.mem X₀ C_above := ((hCfcSpec X₀).mp hX₀_Cfc).1
  have hX₀_closed : Fc_closed_d I ω T_inf K_inf X₀ := ((hCfcSpec X₀).mp hX₀_Cfc).2
  have hX₀_sub : M.MemberSubset X₀ H := ((hCallSpec X₀).mp (((hCabSpec X₀).mp hX₀_ab).1)).1
  have hX₀_cnt : M.CardinalLessOrEqual I X₀ ω := ((hCallSpec X₀).mp (((hCabSpec X₀).mp hX₀_ab).1)).2
  have hSeed_X₀ : M.MemberSubset Seed X₀ := ((hCabSpec X₀).mp hX₀_ab).2
  have hbSpec₀ : ∀ ξ, M.mem ξ κ → (M.mem ξ X₀ ↔ M.mem ξ b) := hFtrSpec b X₀ hbC₀ hbX₀
  -- 4. 定义良好可数壳载体 `X_good ⊆ 𝒫(H)`，并用 `indexed_choice_l` 沿 `ω` 迭代提升
  obtain_dep ⟨PowH, hPowH⟩ := ZF.exists_powerSet hZF H
  let ρG : Env M 5 := ((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push T_inf).push K_inf).push X₀).push κ
  let φG : UnarySchema 5 := {
    code := closedₛ .conj (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 5))
      (.conj (fc_closed_m (𝒞 := kpair_convention_l) (.bound 5) (.bound 4) (.bound 3) .newest)
        (.conj (Formula.subset (.bound 2) .newest)
          (Formula.forallMem (.bound 1) (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 3)))))) }
  have hφG x : φG.denote ρG x ↔ M.CardinalLessOrEqual I x ω ∧ Fc_closed_d I ω T_inf K_inf x ∧
      M.MemberSubset X₀ x ∧ ∀ ξ, M.mem ξ κ → (M.mem ξ x ↔ M.mem ξ X₀) := by
    simp only [schema_eval, φG, ρG, Formula.satisfies_conj_iff,
      Formula.satisfies_cardinalLessOrEqual_iff I hZF.1, fc_closed_sat_l I hZF.1,
      Formula.satisfies_subset_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨X_good, hXgood'⟩ := ZF.separation_exists_d hZF φG ρG PowH
  have hXgood x : M.mem x X_good ↔ M.MemberSubset x H ∧ M.CardinalLessOrEqual I x ω ∧
      Fc_closed_d I ω T_inf K_inf x ∧ M.MemberSubset X₀ x ∧ ∀ ξ, M.mem ξ κ → (M.mem ξ x ↔ M.mem ξ X₀) :=
    (hXgood' x).trans (and_congr (hPowH x) (hφG x))
  have hX₀_good : M.mem X₀ X_good :=
    (hXgood X₀).mpr ⟨hX₀_sub, hX₀_cnt, hX₀_closed, fun _ h => h, fun _ _ => Iff.rfl⟩
  let ρStep : Env M 2 := (⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push A_seq
  let φStep : UnarySchema 4 := {
    code := closedₛ .conj (Formula.subset (.bound 1) .newest)
      (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) .newest (.bound 4))
        (sp_capture_m (.bound 5) .newest (.bound 1)))) }
  have hφStep n x y : φStep.denote ((ρStep.push n).push x) y ↔
      M.MemberSubset x y ∧ ∃ A, M.PairMember I n A A_seq ∧ Sp_capture_d κ A y := by
    simp only [schema_eval, φStep, ρStep, Formula.satisfies_conj_iff,
      Formula.satisfies_subset_iff, Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I,
      sp_capture_sat_l, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨F_chain, hFchainFn, hFchainZero, hFchainSucc⟩ := ZFC.indexed_choice_l I hZFC φStep ρStep hω hX₀_good
    (fun n x hn hx => by
      obtain_dep ⟨hxH, hxCnt, hxClosed, hX₀x, hxκ⟩ := (hXgood x).mp hx
      obtain_dep ⟨dX, SX, hSubX, heX, hωX, _, _, _, _, _, _, _, _, _⟩ :=
        hPack.closed_props_l hZFC hxH hxClosed
      have hωSubX := selem_omega_subset_l I hMH.2 hHtr hZF hω hSubX heX hωX
      have hAseq_X : M.mem A_seq x := hX₀x A_seq (hSeed_X₀ A_seq (hSeed_s A_seq
        ((hS₁₁_mem A_seq).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      have hCseq_X : M.mem C_seq x := hX₀x C_seq (hSeed_X₀ C_seq (hSeed_s C_seq
        ((hS₁₁_mem C_seq).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      obtain_dep ⟨A, hAW, hnA⟩ := hA_fn.2.2 n hn
      obtain_dep ⟨C, hCPPW, hnC⟩ := hCseqFn.2.2 n hn
      have hAX : M.mem A x := selem_entry_value_l I hMH.2 hHtr hZF hω hSubX heX hAseq_X
        (hωSubX n hn) hA_fn.1.2 hnA
      have hCX : M.mem C x := selem_entry_value_l I hMH.2 hHtr hZF hω hSubX heX hCseq_X
        (hωSubX n hn) hCseqFn.1.2 hnC
      obtain_dep ⟨A', hnA', hCW, hExtCW⟩ := (hφC n C).mp (hCseqSpec n C hnC)
      have hAEq : A' = A := hA_fn.1.2 n A' A hnA' hnA
      subst A'
      obtain ⟨hSubκ, _⟩ := hA_sp n A hnA
      obtain_dep ⟨Y, dY, SY, hSubY, _, hxY, hYcnt, hYclosed, hYκ, hCap⟩ :=
        sp_hchi_lift_from_semiproper_l hZFC hPack hMc hSubκ hCW hExtCW hCX hAX hxH hxCnt hxClosed
      exact ⟨Y, (hXgood Y).mpr ⟨hSubY.subset, hYcnt, hYclosed,
        fun z hz => hxY z (hX₀x z hz), fun ξ hξ => (hYκ ξ hξ).trans (hxκ ξ hξ)⟩,
        (hφStep n x Y).mpr ⟨hxY, A, hnA, hCap⟩⟩)
  -- 5. 对迭代序列取定向并 `Y = ⋃_{n ∈ ω} F_chain(n)`，由 `closed_props_l` 得 `Y ≺ H`
  obtain_dep ⟨RangeF, hRangeF⟩ := ZF.exists_range_of_setFunction hZF I hFchainFn.1 hFchainFn.2.1
  obtain_dep ⟨Y, hYUnion⟩ := KP.exists_union hKP RangeF
  have hMono : ∀ j, M.mem j ω → ∀ i B C, M.mem i j →
      M.PairMember I i B F_chain → M.PairMember I j C F_chain → M.MemberSubset B C := by
    let ρM : Env M 1 := ⟨fun _ => F_chain, fun _ => F_chain⟩
    let φM : UnarySchema 1 := {
      code := closedₛ .forallE (.forallE (.forallE (.imp (.mem (.bound 2) (.bound 3))
        (.imp (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 4))
          (.imp (Formula.orderedPairMem kpair_convention_l (.bound 3) .newest (.bound 4))
            (Formula.subset (.bound 1) .newest)))))) }
    have hφM j : φM.denote ρM j ↔ ∀ i B C, M.mem i j →
        M.PairMember I i B F_chain → M.PairMember I j C F_chain → M.MemberSubset B C := by
      simp only [schema_eval, φM, ρM, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_subset_iff]
      rfl
    intro j hj
    refine (hφM j).mp (hω.induction _ (ZF.separation_exists_d hZF φM ρM ω)
      (fun e he => (hφM e).mpr fun i _ _ hi => (he i hi).elim)
      (fun k hk ih m hmk => (hφM m).mpr fun i B C him hiB hmC => by
        obtain_dep ⟨D, hkD_good, hkD⟩ := hFchainFn.2.2 k hk
        have hmω : M.mem m ω := by
          obtain_dep ⟨j', hj', hm⟩ := hω.1.2 k hk
          exact (hZF.1.eq_of_same_members m j' fun z => (hmk z).trans (hj' z).symm) ▸ hm
        have ⟨hDC, _⟩ := (hφStep k D C).mp (hFchainSucc k m D C hmk hkD hmC)
        rcases (hmk i).mp him with hik | hiEq
        · have hBD := (hφM k).mp ih i B D hik hiB hkD
          exact fun z hz => hDC z (hBD z hz)
        · have hiEq' : i = k := hZF.1.eq_of_same_members i k hiEq
          subst i
          have hBEq : B = D := hFchainFn.1.2 k B D hiB hkD
          subst B
          exact hDC) j hj)
  have hDir : ∀ B₁ B₂, M.mem B₁ RangeF → M.mem B₂ RangeF →
      ∃ E', M.mem E' RangeF ∧ M.MemberSubset B₁ E' ∧ M.MemberSubset B₂ E' := by
    intro B₁ B₂ hB₁ hB₂
    obtain ⟨i₁, hi₁B₁⟩ := (hRangeF B₁).mp hB₁
    obtain ⟨i₂, hi₂B₂⟩ := (hRangeF B₂).mp hB₂
    have hi₁ := hFchainFn.input_mem_of_pairMember hi₁B₁
    have hi₂ := hFchainFn.input_mem_of_pairMember hi₂B₂
    rcases (hω.members_areOrdinals hKP i₁ hi₁).trichotomy hZF.1 (hω.members_areOrdinals hKP i₂ hi₂)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP i₁ i₂) with hEq | h12 | h21
    · have hiEq := hZF.1.eq_of_same_members i₁ i₂ hEq
      subst i₂
      have hBEq := hFchainFn.1.2 i₁ B₁ B₂ hi₁B₁ hi₂B₂
      subst B₂
      exact ⟨B₁, hB₁, fun _ h => h, fun _ h => h⟩
    · exact ⟨B₂, hB₂, hMono i₂ hi₂ i₁ B₁ B₂ h12 hi₁B₁ hi₂B₂, fun _ h => h⟩
    · exact ⟨B₁, hB₁, fun _ h => h, hMono i₁ hi₁ i₂ B₂ B₁ h21 hi₂B₂ hi₁B₁⟩
  have hY_sub_H : M.MemberSubset Y H := fun z hz => by
    obtain_dep ⟨B, hBR, hzB⟩ := (hYUnion z).mp hz
    obtain_dep ⟨i, hiB⟩ := (hRangeF B).mp hBR
    exact ((hXgood B).mp (hFchainFn.output_mem_of_pairMember hiB)).1 z hzB
  have hY_cu : Cc_union_d I F_chain Y := fun z => (hYUnion z).trans
    ⟨fun ⟨B, hBR, hzB⟩ => let ⟨i, hiB⟩ := (hRangeF B).mp hBR; ⟨i, B, hiB, hzB⟩,
     fun ⟨i, B, hiB, hzB⟩ => ⟨B, (hRangeF B).mpr ⟨i, hiB⟩, hzB⟩⟩
  have hY_cnt : M.CardinalLessOrEqual I Y ω := ZFC.cc_union_countable_l I hZFC hω hFchainFn hY_cu
    fun B hBG => ((hXgood B).mp hBG).2.1
  have hX₀_Range : M.mem X₀ RangeF := (hRangeF X₀).mpr ⟨e₀, hFchainZero e₀ he₀⟩
  have hY_closed : Fc_closed_d I ω T_inf K_inf Y := ZF.fc_directed_union_l I hZF hω
    ⟨X₀, hX₀_Range⟩ hYUnion hDir fun B hBR => by
      obtain_dep ⟨i, hiB⟩ := (hRangeF B).mp hBR
      exact ((hXgood B).mp (hFchainFn.output_mem_of_pairMember hiB)).2.2.1
  obtain_dep ⟨dY, SY, hSubY, heY, _, _, _, _, _, _, _, _, _, _⟩ :=
    hPack.closed_props_l hZFC hY_sub_H hY_closed
  have hX₀_Y : M.MemberSubset X₀ Y := fun z hz => (hYUnion z).mpr ⟨X₀, hX₀_Range, hz⟩
  have hbSpecY : ∀ x, M.mem x b ↔ M.mem x Y ∧ M.mem x κ := fun x => by
    constructor
    · intro hxb
      have hxκ := hκOrd.transitive b hbκ x hxb
      exact ⟨hX₀_Y x ((hbSpec₀ x hxκ).mpr hxb), hxκ⟩
    · rintro ⟨hxY, hxκ⟩
      obtain_dep ⟨B, hBR, hxB⟩ := (hYUnion x).mp hxY
      obtain_dep ⟨i, hiB⟩ := (hRangeF B).mp hBR
      exact (hbSpec₀ x hxκ).mp ((((hXgood B).mp (hFchainFn.output_mem_of_pairMember hiB)).2.2.2.2 x hxκ).mp hxB)
  refine_pack ⟨χ, H, cH, RH, S_H, T_inf, D_inf, K_inf, Y, dY, SY, b, hPack, hSubY, heY,
    fun z hz => hX₀_Y z (hSeed_X₀ z ((hSeed z).mpr (Or.inl hz))), hY_cnt, hY_closed,
    hbE, hbκ, hbSpecY, fun n A hnA => ?_⟩
  have hn := hA_fn.input_mem_of_pairMember hnA
  obtain_dep ⟨n', hSucc, hn'⟩ := hω.1.2 n hn
  obtain_dep ⟨Xn, _, hnXn⟩ := hFchainFn.2.2 n hn
  obtain_dep ⟨Xn', _, hnXn'⟩ := hFchainFn.2.2 n' hn'
  obtain_dep ⟨_, A', hnA', hCap'⟩ := (hφStep n Xn Xn').mp (hFchainSucc n n' Xn Xn' hSucc hnXn hnXn')
  have hAEq : A' = A := hA_fn.1.2 n A' A hnA' hnA
  subst A'
  obtain_dep ⟨B, b', hBA, hBXn', hb'Spec, hb'B⟩ := hCap'
  have hXn'Range : M.mem Xn' RangeF := (hRangeF Xn').mpr ⟨n', hnXn'⟩
  have hBY : M.mem B Y := (hYUnion B).mpr ⟨Xn', hXn'Range, hBXn'⟩
  have hb'Eq : b' = b := hZF.1.eq_of_same_members b' b fun x =>
    (hb'Spec x).trans ⟨fun ⟨hx, hxκ⟩ => (hbSpecY x).mpr ⟨(hYUnion x).mpr ⟨Xn', hXn'Range, hx⟩, hxκ⟩,
      fun hx => ⟨((((hXgood Xn').mp (hFchainFn.output_mem_of_pairMember hnXn')).2.2.2.2 x
        ((hbSpecY x).mp hx).2).mpr ((hbSpec₀ x ((hbSpecY x).mp hx).2).mpr hx)),
        ((hbSpecY x).mp hx).2⟩⟩
  exact_pack ⟨B, b, hBA, hBY, hbSpecY, hb'Eq ▸ hb'B⟩

end SemiproperFamilies

end YesMetaZFC.SetTheory.Pmax.Prep
