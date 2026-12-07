import YesMetaZFC.SetTheory.Pmax.Prep.Semiproper

/-! # §7.2 到任意正则 `H(χ)` 的可数初等提升 `X[Y₀]`

对应 `PMAX_MAXIMALITY.md` §7.2（第 256–265 行）：
1. 证明核心 `W = V_{κ+ω}` 对有限插入和核心有限层间函数图封闭
   （`sp_core_insert_mem_l`、`sp_fun_core_mem_l`）；
2. 利用 `Sp_pack_d` 的全层 currying 司寇伦包构造提升壳
   `Y = { f(y) ∈ H | f ∈ X, f : W → H, y ∈ Y₀ }`（`sp_lift_hchi_l`），
   证明其包含 `X ∪ Y₀`、内部可数、对 `K_inf` 闭合从而 `Y ≺ H`、
   满足 `Y ∩ W = Y₀`、`Y ∩ κ = X ∩ κ` 且捕获目标族 `A`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section LiftHelpers

/-- 核心 `W = V_{κ+ω}` 对单元素插入封闭。 -/
theorem sp_core_insert_mem_l (hZF : M.Models ZF) {ω κ ℓ W r p : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hr : M.mem r W) (hp : M.mem p W) :
    ∃ r', M.mem r' W ∧ ∀ z, M.mem z r' ↔ M.mem z r ∨ z = p := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value
    (hω.isLimitOrdinal hKP) hAdd
  obtain_dep ⟨σ₁, V₁, hσ₁, hV₁, hrV₁⟩ := (ZF.v_limit_mem_l I hZF hW hLim.2.2 r).mp hr
  obtain_dep ⟨σ₂, V₂, hσ₂, hV₂, hpV₂⟩ := (ZF.v_limit_mem_l I hZF hW hLim.2.2 p).mp hp
  have bound : ∃ σ V, M.mem σ ℓ ∧ V_d I σ V ∧ M.mem r V ∧ M.mem p V := by
    rcases (hLim.1.mem hσ₁).trichotomy hZF.1 (hLim.1.mem hσ₂)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP σ₁ σ₂) with hEq | h12 | h21
    · have heq := hZF.1.eq_of_same_members σ₁ σ₂ hEq
      subst σ₂
      exact_pack ⟨σ₁, V₁, hσ₁, hV₁, hrV₁, (ZF.v_unique_l I hZF hV₁ hV₂) ▸ hpV₂⟩
    · exact_pack ⟨σ₂, V₂, hσ₂, hV₂, ZF.v_mono_l I hZF hV₁ hV₂ ((hLim.1.mem hσ₂).transitive.memberSubset h12) r hrV₁, hpV₂⟩
    · exact_pack ⟨σ₁, V₁, hσ₁, hV₁, hrV₁, ZF.v_mono_l I hZF hV₂ hV₁ ((hLim.1.mem hσ₁).transitive.memberSubset h21) p hpV₂⟩
  obtain_dep ⟨σ, V, hσℓ, hV, hrV, hpV⟩ := bound
  obtain_dep ⟨σ', hσ', hσσ'⟩ := hLim.2.2 σ hσℓ
  obtain_dep ⟨V', hV'⟩ := ZF.v_exists_l I hZF (hLim.1.mem hσ')
  obtain_dep ⟨r', hr'⟩ := KP.exists_insert hKP r p
  refine ⟨r', ZF.v_mono_l I hZF hV' hW (hLim.1.transitive.memberSubset hσ') r' ?_, hr'⟩
  refine (ZF.v_unfold_l I hZF hV' r').mpr ⟨σ, V, hσσ', hV, fun z hz => ?_⟩
  rcases (hr' z).mp hz with hzr | hzp
  · exact v_transitive_l I hV r hrV z hzr
  · exact hzp ▸ hpV

/-- 任意连通到两个核心有限秩步之间的函数图均整体落入核心 `W = V_{κ+ω}`。 -/
theorem sp_fun_core_mem_l (hZF : M.Models ZF) {ω κ ℓ W m₁ m₂ σ₁ σ₂ V₁ V₂ F : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (hσ₁ : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) σ₁ κ m₁)
    (hσ₂ : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) σ₂ κ m₂)
    (hV₁ : V_d (kp_pair_l (ZF.modelsKP hZF)) σ₁ V₁)
    (hV₂ : V_d (kp_pair_l (ZF.modelsKP hZF)) σ₂ V₂)
    (hF : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) F V₁ V₂) : M.mem F W := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value
    (hω.isLimitOrdinal hKP) hAdd
  have hσ₁ℓ : M.mem σ₁ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨m₁, hm₁, hσ₁⟩)
  have hσ₂ℓ : M.mem σ₂ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨m₂, hm₂, hσ₂⟩)
  have bound : ∃ m σ Vσ, M.mem m ω ∧ M.IsOrdinalAddition I σ κ m ∧ M.mem σ ℓ ∧ V_d I σ Vσ ∧
      M.MemberSubset V₁ Vσ ∧ M.MemberSubset V₂ Vσ := by
    rcases (hω.members_areOrdinals hKP m₁ hm₁).trichotomy hZF.1 (hω.members_areOrdinals hKP m₂ hm₂)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP m₁ m₂) with hEq | h12 | h21
    · have heqm := hZF.1.eq_of_same_members m₁ m₂ hEq
      subst m₂
      obtain_dep ⟨_, _, hUniq⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₁ hm₁)
      have heqσ := (hUniq σ₁ hσ₁).trans (hUniq σ₂ hσ₂).symm
      subst σ₂
      have heqV := ZF.v_unique_l I hZF hV₁ hV₂
      subst V₂
      exact_pack ⟨m₁, σ₁, V₁, hm₁, hσ₁, hσ₁ℓ, hV₁, fun _ h => h, fun _ h => h⟩
    · have hσ12 : M.mem σ₁ σ₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₂ hm₂) hσ₂).mpr
        (Or.inr ⟨m₁, h12, hσ₁⟩)
      exact_pack ⟨m₂, σ₂, V₂, hm₂, hσ₂, hσ₂ℓ, hV₂, ZF.v_mono_l I hZF hV₁ hV₂ ((hLim.1.mem hσ₂ℓ).transitive.memberSubset hσ12),
        fun _ h => h⟩
    · have hσ21 : M.mem σ₂ σ₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₁ hm₁) hσ₁).mpr
        (Or.inr ⟨m₂, h21, hσ₂⟩)
      exact_pack ⟨m₁, σ₁, V₁, hm₁, hσ₁, hσ₁ℓ, hV₁, fun _ h => h,
        ZF.v_mono_l I hZF hV₂ hV₁ ((hLim.1.mem hσ₁ℓ).transitive.memberSubset hσ21)⟩
  obtain_dep ⟨m, σ, Vσ, hmω, hσAdd, _, hVσ, h1V, h2V⟩ := bound
  obtain_dep ⟨n₁, hn₁, hn₁ω⟩ := hω.1.2 m hmω
  obtain_dep ⟨n₂, hn₂, hn₂ω⟩ := hω.1.2 n₁ hn₁ω
  obtain_dep ⟨n₃, hn₃, hn₃ω⟩ := hω.1.2 n₂ hn₂ω
  obtain_dep ⟨τ₁, hτ₁, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₁ hn₁ω)
  obtain_dep ⟨τ₂, hτ₂, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₂ hn₂ω)
  obtain_dep ⟨τ₃, hτ₃, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₃ hn₃ω)
  have h01 : M.mem σ τ₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₁ hn₁ω) hτ₁).mpr
    (Or.inr ⟨m, (hn₁ m).mpr (Or.inr (fun _ => Iff.rfl)), hσAdd⟩)
  have h12 : M.mem τ₁ τ₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₂ hn₂ω) hτ₂).mpr
    (Or.inr ⟨n₁, (hn₂ n₁).mpr (Or.inr (fun _ => Iff.rfl)), hτ₁⟩)
  have h23 : M.mem τ₂ τ₃ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₃ hn₃ω) hτ₃).mpr
    (Or.inr ⟨n₂, (hn₃ n₂).mpr (Or.inr (fun _ => Iff.rfl)), hτ₂⟩)
  have h3ℓ : M.mem τ₃ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨n₃, hn₃ω, hτ₃⟩)
  have h2ℓ := hLim.1.transitive τ₃ h3ℓ τ₂ h23
  have h1ℓ := hLim.1.transitive τ₂ h2ℓ τ₁ h12
  obtain ⟨W₁, hW₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem h1ℓ)
  obtain ⟨W₂, hW₂⟩ := ZF.v_exists_l I hZF (hLim.1.mem h2ℓ)
  obtain ⟨W₃, hW₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem h3ℓ)
  have hFW₃ : M.mem F W₃ := (ZF.v_unfold_l I hZF hW₃ F).mpr ⟨τ₂, W₂, h23, hW₂, fun p hp => by
    obtain_dep ⟨a, b, hC⟩ := hF.1.1 p hp
    have ha := h1V a (hF.input_mem_of_pairMember ⟨p, hC, hp⟩)
    have hb := h2V b (hF.output_mem_of_pairMember ⟨p, hC, hp⟩)
    obtain_dep ⟨t₁, t₂, ht₁, ht₂, hpt⟩ := (show KPair_d M p a b from hC)
    have ht₁W : M.mem t₁ W₁ := (ZF.v_unfold_l I hZF hW₁ t₁).mpr ⟨σ, Vσ, h01, hVσ, fun z hz => (ht₁ z).mp hz ▸ ha⟩
    have ht₂W : M.mem t₂ W₁ := (ZF.v_unfold_l I hZF hW₁ t₂).mpr ⟨σ, Vσ, h01, hVσ, fun z hz =>
      ((ht₂ z).mp hz).elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
    exact (ZF.v_unfold_l I hZF hW₂ p).mpr ⟨τ₁, W₁, h12, hW₁, fun z hz =>
      ((hpt z).mp hz).elim (fun e => e ▸ ht₁W) (fun e => e ▸ ht₂W)⟩⟩
  exact ZF.v_mono_l I hZF hW₃ hW (hLim.1.transitive.memberSubset h3ℓ) F hFW₃

end LiftHelpers

section HChiLiftTheorem

/-- `sp_lift_hchi_l`：沿核心扩张 `X₀ ⊆ Y₀` 提升构造 `H(χ)` 中的可数初等扩张 `Y = X[Y₀]`。 -/
theorem sp_lift_hchi_l (hZFC : M.Models ZFC)
    {ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf cW RW X X₀ Y₀ A : M.Domain}
    (hPack : Sp_pack_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf)
    (hMc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cW W RW)
    (hSubX : M.MemberSubset X H)
    (hX_cnt : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) X ω)
    (hClosedX : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf X)
    (hX₀ : ∀ z, M.mem z X₀ ↔ M.mem z X ∧ M.mem z W)
    (hExt : Sp_hull_ext_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ cW W RW A X₀ Y₀) :
    ∃ Y dY SY,
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH dY H RH Y SY ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cH dY ∧
      M.MemberSubset X Y ∧ M.MemberSubset Y₀ Y ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf Y ∧
      (∀ z, M.mem z W → (M.mem z Y ↔ M.mem z Y₀)) ∧
      (∀ ξ, M.mem ξ κ → (M.mem ξ Y ↔ M.mem ξ X)) ∧
      Sp_capture_d κ A Y := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hκOrd := (hPack.hartogs.isCardinal hZF I).1
  have hHtr := ZF.h_transitive_l I hZF hPack.hset
  have hWtr := v_transitive_l I hPack.core
  have hW_sub_H : M.MemberSubset W H := hHtr W hPack.core_mem
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκOrd).limit_value
    (hPack.omega.isLimitOrdinal hKP) hPack.add
  obtain_dep ⟨e₀, n₁, n₂, n₃, n₄, n₅, Vseq, u, C, T₀, D₀, B_sp, K_chain, P₀,
    he₀, he₀ω, hn₁, hn₁ω, hn₂, hn₂ω, hn₃, hn₃ω, hn₄, hn₄ω, hn₅, hn₅ω,
    hVseqH, hVseqFn, hVseqSpec, hP₀, hTinf, hBsp, hK₀, hKinf⟩ := hPack.wit
  obtain_dep ⟨K₀, hSsk₀, hChainFn, hChainZero, hChainSucc⟩ := hK₀
  obtain_dep ⟨dX, SX, hSubX', heX, hωX, hκX, hWX, e₀', Vseq', he₀', he₀'X, hVseq'X, hVseq'Fn, hVseq'Spec⟩ :=
    hPack.closed_props_l hZFC hSubX hClosedX
  have he₀Eq : e₀' = e₀ := hZF.1.eq_of_same_members e₀' e₀ fun z =>
    ⟨fun hz => (he₀' z hz).elim, fun hz => (he₀ z hz).elim⟩
  have he₀X : M.mem e₀ X := he₀Eq ▸ he₀'X
  have hVseqEq : Vseq' = Vseq := hZF.1.eq_of_same_members Vseq' Vseq fun p => by
    constructor
    · intro hp
      obtain_dep ⟨m, Vm, hC⟩ := hVseq'Fn.1.1 p hp
      obtain_dep ⟨q, hqC, hq⟩ := (hVseqSpec m Vm).mpr ((hVseq'Spec m Vm).mp ⟨p, hC, hp⟩)
      exact (I.unique hC hqC) ▸ hq
    · intro hp
      obtain_dep ⟨m, Vm, hC⟩ := hVseqFn.1.1 p hp
      obtain_dep ⟨q, hqC, hq⟩ := (hVseq'Spec m Vm).mpr ((hVseqSpec m Vm).mp ⟨p, hC, hp⟩)
      exact (I.unique hC hqC) ▸ hq
  have hVseqX : M.mem Vseq X := hVseqEq ▸ hVseq'X
  have hωκ_mem : M.mem ω κ := (hPack.hartogs.2 ω (hPack.omega.isOrdinal hKP)).mpr
    (ZF.exists_identityBijection hZF I ω |>.imp fun _ h => h.1)
  have hωκ : M.MemberSubset ω κ := hκOrd.transitive ω hωκ_mem
  have hκℓ : M.mem κ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hPack.omega.isOrdinal hKP) hPack.add).mpr
    (Or.inr ⟨e₀, he₀ω, (ZF.ordinalAddition_zero_iff hZF I he₀).mpr rfl⟩)
  have hκ_sub_W : M.MemberSubset κ W := fun ξ hξ => ZF.v_ordinal_mem_l I hZF hPack.core (hLim.1.transitive κ hκℓ ξ hξ)
  have he₀W : M.mem e₀ W := hκ_sub_W e₀ (hωκ e₀ he₀ω)
  have he₀Y₀ : M.mem e₀ Y₀ := hExt.2.2.1 e₀ ((hX₀ e₀).mpr ⟨he₀X, he₀W⟩)
  have hωW : M.mem ω W := hκ_sub_W ω hωκ_mem
  have hωY₀ : M.mem ω Y₀ := hExt.2.2.1 ω ((hX₀ ω).mpr ⟨hωX, hωW⟩)
  -- 分离构造 `Y = { v ∈ H | ∃ f ∈ X, ∃ y ∈ Y₀, f : W → H ∧ (y, v) ∈ f }`
  let ρY : Env M 4 := (((⟨fun _ => X, fun _ => X⟩ : Env M 1).push Y₀).push W).push H
  let φY : UnarySchema 4 := {
    code := closedₛ .existsE (.existsE (.conj (.mem (.bound 1) (.bound 6))
      (.conj (.mem .newest (.bound 5))
        (.conj (Formula.isFunctionFromTo kpair_convention_l (.bound 1) (.bound 4) (.bound 3))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 1)))))) }
  have hφY v : φY.denote ρY v ↔ ∃ f y, M.mem f X ∧ M.mem y Y₀ ∧
      M.IsSetFunctionFromTo I f W H ∧ M.PairMember I y v f := by
    simp only [schema_eval, φY, ρY, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_isFunctionFromTo_iff I hZF.1,
      Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨Y, hY'⟩ := ZF.separation_exists_d hZF φY ρY H
  have hY v : M.mem v Y ↔ M.mem v H ∧ ∃ f y, M.mem f X ∧ M.mem y Y₀ ∧
      M.IsSetFunctionFromTo I f W H ∧ M.PairMember I y v f :=
    (hY' v).trans (and_congr_right fun _ => hφY v)
  have hSubY : M.MemberSubset Y H := fun v hv => ((hY v).mp hv).1
  let L := smdl_structure_l I (R := RH) hPack.hmem.1.2.1
  let Q := smdl_structure_l I (R := SX) hSubX'.target.2.1
  have hEL := smem_ext_l I hPack.hmem.1 hPack.hmem.2 hHtr hZF.1
  have hPL : ∀ a b : L.Domain, ∃ p, Pair_d L p a b := fun a b => by
    obtain_dep ⟨p, hp⟩ := KP.exists_pair hKP a.val b.val
    have hpH := ZFC.h_pair_l hZFC hPack.omega hPack.reg hPack.omega_lt_chi hPack.hset hp a.property b.property
    exact ⟨⟨p, hpH⟩, (smem_pair_l I hPack.hmem.1 hPack.hmem.2 hHtr ⟨p, hpH⟩ a b).mpr hp⟩
  -- 证明 `X ⊆ Y`：对 `x ∈ X` 构造单点 `{x} ∈ X`，并在 `L` 中取常函数 `W → {x}`
  have hXY : M.MemberSubset X Y := by
    intro x hx
    have hxH := hSubX x hx
    obtain_dep ⟨Sx, hSx⟩ := KP.exists_singleton hKP x
    have hSxPair : Pair_d M Sx x x := fun z => (hSx z).trans ⟨Or.inl, fun h => h.elim id id⟩
    have hSxH := ZFC.h_pair_l hZFC hPack.omega hPack.reg hPack.omega_lt_chi hPack.hset hSxPair hxH hxH
    let φS : UnarySchema 1 := { code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (Formula.extensionalEq .newest (.bound 2))) }
    let ρSL : Env L 1 := ⟨fun _ => ⟨x, hxH⟩, fun _ => ⟨x, hxH⟩⟩
    let ρSQ : Env Q 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
    have hφS (S : L.Domain) : φS.denote ρSL S ↔ ∀ z, M.mem z H → (M.mem z S.val ↔ z = x) := by
      simp only [schema_eval, φS, ρSL, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hEL,
        Definitional.Term.eval_newest, Term.eval_bound]
      change (∀ z : L.Domain, L.mem z S ↔ z = ⟨x, hxH⟩) ↔ _
      exact ⟨fun h z hz => (smem_member_l I hPack.hmem.1 hPack.hmem.2 ⟨z, hz⟩ S).symm.trans
        ((h ⟨z, hz⟩).trans ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩),
        fun h z => (smem_member_l I hPack.hmem.1 hPack.hmem.2 z S).trans
        ((h z.val z.property).trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)⟩
    obtain_dep ⟨S', hS'⟩ := selem_witness_l I hZF hPack.omega hSubX' heX φS ρSL ρSQ (fun _ => rfl)
      ⟨⟨Sx, hSxH⟩, (hφS ⟨Sx, hSxH⟩).mpr fun z _ => hSx z⟩
    have hS'Spec := (hφS ⟨S'.val, hSubX'.subset S'.val S'.property⟩).mp hS'
    have hxS' : M.mem x S'.val := (hS'Spec x hxH).mpr rfl
    have hS'SubH : M.MemberSubset S'.val H := fun z hz => hHtr S'.val (hSubX'.subset S'.val S'.property) z hz
    obtain_dep ⟨fc, hfcFn, _⟩ := ZF.exists_constantFunction hZF I (source := W) hxS'
    have hfcH := ZFC.h_function_l hZFC hPack.omega hPack.reg hPack.omega_lt_chi hPack.hset hPack.core_mem
      (hfcFn.mono_target_l I hS'SubH)
    let φc : UnarySchema 2 := { code := closedₛ Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 2) }
    let ρcL : Env L 2 := (⟨fun _ => ⟨S'.val, hSubX'.subset S'.val S'.property⟩,
      fun _ => ⟨S'.val, hSubX'.subset S'.val S'.property⟩⟩ : Env L 1).push ⟨W, hPack.core_mem⟩
    let ρcQ : Env Q 2 := (⟨fun _ => S', fun _ => S'⟩ : Env Q 1).push ⟨W, hWX⟩
    have hφc (f : L.Domain) : φc.denote ρcL f ↔ M.IsSetFunctionFromTo I f.val W S'.val := by
      apply (UnarySchema.read_open _ _ ρcL f).trans
      exact (Formula.satisfies_isFunctionFromTo_iff (kpair_interpretation_l L hEL hPL) hEL _ _ _ _).trans
        (smem_function_l I hPack.hmem.1 hPack.hmem.2 hHtr hZF.1 (KP.exists_pair hKP) hPL f _ _)
    obtain_dep ⟨f, hf⟩ := selem_witness_l I hZF hPack.omega hSubX' heX φc ρcL ρcQ
      (Fin.cases rfl (fun _ => rfl)) ⟨⟨fc, hfcH⟩, (hφc ⟨fc, hfcH⟩).mpr hfcFn⟩
    have hfFn : M.IsSetFunctionFromTo I f.val W S'.val := (hφc ⟨f.val, hSubX'.subset f.val f.property⟩).mp hf
    obtain_dep ⟨y', hy'S, he₀y'⟩ := hfFn.2.2 e₀ he₀W
    have hy'Eq : y' = x := (hS'Spec y' (hS'SubH y' hy'S)).mp hy'S
    subst y'
    exact (hY x).mpr ⟨hxH, f.val, e₀, f.property, he₀Y₀, hfFn.mono_target_l I hS'SubH, he₀y'⟩
  -- 证明 `Y₀ ⊆ Y`：在 `L` 中见证包含自映射 `W → W`
  have hY₀Y : M.MemberSubset Y₀ Y := by
    let φId0 : BinarySchema 0 := { code := closedₛ Formula.extensionalEq (.bound 1) .newest }
    let ρId0 : Env M 0 := ⟨Fin.elim0, fun _ => W⟩
    have hφId0 a b : φId0.denote ρId0 a b ↔ a = b :=
      readₛ Formula.satisfies_extensionalEq_iff_eq hZF.1 _ _ _
    obtain_dep ⟨f_id, hfidFn, hfidSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φId0 ρId0
      (source := W) (target := W)
      (fun w _ => ⟨w, (hφId0 w w).mpr rfl⟩)
      (fun _ _ a b ha hb => ((hφId0 _ _).mp ha).symm.trans ((hφId0 _ _).mp hb))
      (fun w b hw h => ((hφId0 _ _).mp h) ▸ hw)
    have hfidH := ZFC.h_function_l hZFC hPack.omega hPack.reg hPack.omega_lt_chi hPack.hset hPack.core_mem
      (hfidFn.mono_target_l I hW_sub_H)
    let φId : UnarySchema 1 := {
      code := closedₛ .conj (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 1))
        (Formula.forallMem (.bound 1) (entry_m .newest .newest (.bound 1))) }
    let ρIdL : Env L 1 := ⟨fun _ => ⟨W, hPack.core_mem⟩, fun _ => ⟨W, hPack.core_mem⟩⟩
    let ρIdQ : Env Q 1 := ⟨fun _ => ⟨W, hWX⟩, fun _ => ⟨W, hWX⟩⟩
    have hφId (f : L.Domain) : φId.denote ρIdL f ↔
        M.IsSetFunctionFromTo I f.val W W ∧ ∀ w, M.mem w W → Entry_d M w w f.val := by
      simp only [schema_eval, φId, ρIdL, Formula.satisfies_conj_iff,
        Formula.satisfies_forallMem_iff, entry_sat_l L hEL,
        Definitional.Term.eval_newest, Term.eval_bound]
      refine and_congr
        ((Formula.satisfies_isFunctionFromTo_iff (kpair_interpretation_l L hEL hPL) hEL _ _ _ _).trans
          (smem_function_l I hPack.hmem.1 hPack.hmem.2 hHtr hZF.1 (KP.exists_pair hKP) hPL f _ _))
        ⟨fun h w hw => (smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr ⟨w, hW_sub_H w hw⟩
            ⟨w, hW_sub_H w hw⟩ f).mp (h ⟨w, hW_sub_H w hw⟩ ((smem_member_l I hPack.hmem.1 hPack.hmem.2 _ _).mpr hw)),
          fun h w hw => (smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr w w f).mpr
            (h w.val ((smem_member_l I hPack.hmem.1 hPack.hmem.2 w ⟨W, hPack.core_mem⟩).mp hw))⟩
    obtain ⟨f₀, hf₀⟩ := selem_witness_l I hZF hPack.omega hSubX' heX φId ρIdL ρIdQ (fun _ => rfl)
      ⟨⟨f_id, hfidH⟩, (hφId ⟨f_id, hfidH⟩).mpr ⟨hfidFn, fun w hw => (hfidSpec w w).mpr ⟨hw, (hφId0 w w).mpr rfl⟩⟩⟩
    obtain ⟨hf₀Fn, hf₀Spec⟩ := (hφId ⟨f₀.val, hSubX'.subset f₀.val f₀.property⟩).mp hf₀
    intro y hy
    have hyW := hExt.1 y hy
    exact (hY y).mpr ⟨hW_sub_H y hyW, f₀.val, y, f₀.property, hy, hf₀Fn.mono_target_l I hW_sub_H, hf₀Spec y hyW⟩
  -- 证明 `|Y| ≤ ω`：构造 `X × Y₀ → Y` 的满射
  obtain_dep ⟨P_XY, hP_XY⟩ := ZF.exists_cartesianProduct hZF I X Y₀
  have hP_cnt := ZF.countable_product_l I hZF hPack.omega hX_cnt hExt.2.1 hP_XY
  have hY_cnt : M.CardinalLessOrEqual I Y ω := by
    let φE : BinarySchema 3 := {
      code := closedₛ .disj
        (.existsE (.existsE (.conj (kpair_convention_l.code (.bound 3) (.bound 1) .newest)
          (.conj (Formula.isFunctionFromTo kpair_convention_l (.bound 1) (.bound 6) (.bound 5))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 1))))))
        (.conj (.neg (.existsE (.existsE (.conj (kpair_convention_l.code (.bound 3) (.bound 1) .newest)
            (Formula.isFunctionFromTo kpair_convention_l (.bound 1) (.bound 6) (.bound 5))))))
          (Formula.extensionalEq .newest (.bound 2))) }
    let ρE : Env M 3 := ((⟨fun _ => W, fun _ => W⟩ : Env M 1).push H).push e₀
    have hφE q v : φE.denote ρE q v ↔
        (∃ f y, I.Codes q f y ∧ M.IsSetFunctionFromTo I f W H ∧ M.PairMember I y v f) ∨
        ((¬ ∃ f y, I.Codes q f y ∧ M.IsSetFunctionFromTo I f W H) ∧ v = e₀) := by
      simp only [schema_eval, φE, ρE, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, I.satisfies_code_iff,
        Formula.satisfies_isFunctionFromTo_iff I hZF.1, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨Ev, hEvFn, hEvSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φE ρE
      (source := P_XY) (target := Y)
      (fun q hq => by
        obtain_dep ⟨f, hfX, y, hyY₀, hqfy⟩ := (hP_XY q).mp hq
        by_cases hFn : M.IsSetFunctionFromTo I f W H
        · obtain_dep ⟨v, hvH, hyv⟩ := hFn.2.2 y (hExt.1 y hyY₀)
          exact ⟨v, (hφE q v).mpr (Or.inl ⟨f, y, hqfy, hFn, hyv⟩)⟩
        · exact ⟨e₀, (hφE q e₀).mpr (Or.inr ⟨fun ⟨f', y', hq', hFn'⟩ => by
            obtain ⟨rfl, rfl⟩ := I.injective hqfy hq'; exact hFn hFn', rfl⟩)⟩)
      (fun q _ v₁ v₂ h1 h2 => by
        rcases (hφE q v₁).mp h1 with ⟨f₁, y₁, hq₁, hf₁, hyv₁⟩ | ⟨hn₁, hv₁⟩ <;>
          rcases (hφE q v₂).mp h2 with ⟨f₂, y₂, hq₂, hf₂, hyv₂⟩ | ⟨hn₂, hv₂⟩
        · obtain ⟨rfl, rfl⟩ := I.injective hq₁ hq₂
          exact hf₁.1.2 y₁ v₁ v₂ hyv₁ hyv₂
        · exact (hn₂ ⟨f₁, y₁, hq₁, hf₁⟩).elim
        · exact (hn₁ ⟨f₂, y₂, hq₂, hf₂⟩).elim
        · exact hv₁.trans hv₂.symm)
      (fun q v hq h => by
        obtain_dep ⟨f, hfX, y, hyY₀, hqfy⟩ := (hP_XY q).mp hq
        rcases (hφE q v).mp h with ⟨f', y', hq', hFn', hyv'⟩ | ⟨_, hv⟩
        · obtain ⟨rfl, rfl⟩ := I.injective hqfy hq'
          exact (hY v).mpr ⟨hFn'.output_mem_of_pairMember hyv', f, y, hfX, hyY₀, hFn', hyv'⟩
        · exact hv ▸ hXY e₀ he₀X)
    have hEvSurj : M.IsSetSurjectiveOnto I Ev P_XY Y := fun v hv => by
      obtain_dep ⟨hvH, f, y, hfX, hyY₀, hfFn, hyv⟩ := (hY v).mp hv
      obtain_dep ⟨q, hqfy⟩ := I.total f y
      have hqP : M.mem q P_XY := (hP_XY q).mpr ⟨f, hfX, y, hyY₀, hqfy⟩
      exact ⟨q, hqP, (hEvSpec q v).mpr ⟨hqP, (hφE q v).mpr (Or.inl ⟨f, y, hqfy, hfFn, hyv⟩)⟩⟩
    obtain_dep ⟨fY, hfY⟩ := ZFC.surjection_bound_l I hZFC hEvFn hEvSurj
    obtain_dep ⟨gP, hgP⟩ := hP_cnt
    exact ZF.exists_compositionInjection hZF I hfY hgP
  -- 证明 `Y` 对 `K_inf` 闭合
  have hClosedY : Fc_closed_d I ω T_inf K_inf Y := by
    intro x ⟨n, s, l, p, hn, hs, hlT, hp, hpx⟩
    obtain_dep ⟨m, hmω, r, hrP, hlmr⟩ := (hTinf l).mp hlT
    obtain_dep ⟨t, htT, k, hkω, hrtk⟩ := (hP₀ r).mp hrP
    have hsH : M.IsSetFunctionFromTo I s n H := hs.mono_target_l I hSubY
    have hsS : M.mem s S_H := (hPack.space s).mpr ⟨n, hn, hsH⟩
    rcases (hKinf m t k r l s p x hmω htT hkω hsS hrtk hlmr hp).mp hpx with
      ⟨mᵢ, tᵢ, kᵢ, rᵢ, lᵢ, sᵢ, _, _, hrᵢ, hlᵢ, hpᵢ, hb⟩
    obtain_dep ⟨hlEq, hsEq⟩ := I.injective hp hpᵢ
    subst lᵢ; subst sᵢ
    obtain_dep ⟨hmEq, hrEq⟩ := I.injective hlmr hlᵢ
    subst mᵢ; subst rᵢ
    obtain_dep ⟨htEq, hkEq⟩ := I.injective hrtk hrᵢ
    subst tᵢ; subst kᵢ
    rcases hb with ⟨hk0, Km, q, hmKm, hqts, hqx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, _, _, hx⟩
    · have _ := hk0
      let ρQ : Env M 4 := (((⟨fun _ => s, fun _ => s⟩ : Env M 1).push X).push Y₀).push W
      let ρQ' : Env M 5 := ρQ.push H
      let φQ : BinarySchema 5 := {
        code := closedₛ .existsE (.existsE (.conj (kpair_convention_l.code (.bound 2) (.bound 1) .newest)
          (.conj (.mem (.bound 1) (.bound 7)) (.conj (.mem .newest (.bound 6))
            (.conj (Formula.isFunctionFromTo kpair_convention_l (.bound 1) (.bound 5) (.bound 4))
              (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 4) .newest (.bound 9))
                (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2))))))))) }
      have hφQ j u' : φQ.denote ρQ' j u' ↔
          ∃ f y, I.Codes u' f y ∧ M.mem f X ∧ M.mem y Y₀ ∧ M.IsSetFunctionFromTo I f W H ∧
            ∃ v, M.PairMember I j v s ∧ M.PairMember I y v f := by
        simp only [schema_eval, φQ, ρQ', ρQ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          I.satisfies_code_iff, Formula.satisfies_mem_iff, Formula.satisfies_isFunctionFromTo_iff I hZF.1,
          Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨Qfn, hQfn, hQSpec⟩ := ZFC.uniformize_formula_l I hZFC φQ ρQ' (X := n) (Y := P_XY)
        (fun j hj => by
          obtain_dep ⟨v, hvY, hjv⟩ := hs.2.2 j hj
          obtain_dep ⟨_, f, y, hfX, hyY₀, hfFn, hyv⟩ := (hY v).mp hvY
          obtain_dep ⟨q', hq'⟩ := I.total f y
          exact ⟨q', (hP_XY q').mpr ⟨f, hfX, y, hyY₀, hq'⟩, (hφQ j q').mpr ⟨f, y, hq', hfX, hyY₀, hfFn, v, hjv, hyv⟩⟩)
      -- 投射出 `F_seq : n → X` 与 `y_seq : n → Y₀`
      let ρ1 : Env M 1 := ⟨fun _ => Qfn, fun _ => Qfn⟩
      let φF : BinarySchema 1 := {
        code := closedₛ .existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 4))
          (kpair_convention_l.code (.bound 1) (.bound 2) .newest))) }
      have hφF j f : φF.denote ρ1 j f ↔ ∃ u' y, M.PairMember I j u' Qfn ∧ I.Codes u' f y := by
        simp only [schema_eval, φF, ρ1, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨F_seq, hFfn, hFspec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φF ρ1
        (source := n) (target := X)
        (fun j hj => by
          obtain_dep ⟨u', hu'P, hju'⟩ := hQfn.2.2 j hj
          obtain_dep ⟨f, hfX, y, _, hu'⟩ := (hP_XY u').mp hu'P
          exact ⟨f, (hφF j f).mpr ⟨u', y, hju', hu'⟩⟩)
        (fun j _ f₁ f₂ h1 h2 => by
          obtain_dep ⟨u₁, y₁, hju₁, hu₁⟩ := (hφF j f₁).mp h1
          obtain_dep ⟨u₂, y₂, hju₂, hu₂⟩ := (hφF j f₂).mp h2
          have huEq := hQfn.1.2 j u₁ u₂ hju₁ hju₂
          subst u₂
          exact (I.injective hu₁ hu₂).1)
        (fun j f _ h => by
          obtain_dep ⟨u', y, hju', hu'⟩ := (hφF j f).mp h
          obtain_dep ⟨f', hf'X, y', _, hu''⟩ := (hP_XY u').mp (hQfn.output_mem_of_pairMember hju')
          exact (I.injective hu' hu'').1 ▸ hf'X)
      let φY_seq : BinarySchema 1 := {
        code := closedₛ .existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 4))
          (kpair_convention_l.code (.bound 1) .newest (.bound 2)))) }
      have hφY_seq j y : φY_seq.denote ρ1 j y ↔ ∃ u' f, M.PairMember I j u' Qfn ∧ I.Codes u' f y := by
        simp only [schema_eval, φY_seq, ρ1, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨y_seq, hyFn, hySpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φY_seq ρ1
        (source := n) (target := Y₀)
        (fun j hj => by
          obtain_dep ⟨u', hu'P, hju'⟩ := hQfn.2.2 j hj
          obtain_dep ⟨f, _, y, hyY₀, hu'⟩ := (hP_XY u').mp hu'P
          exact ⟨y, (hφY_seq j y).mpr ⟨u', f, hju', hu'⟩⟩)
        (fun j _ y₁ y₂ h1 h2 => by
          obtain_dep ⟨u₁, f₁, hju₁, hu₁⟩ := (hφY_seq j y₁).mp h1
          obtain_dep ⟨u₂, f₂, hju₂, hu₂⟩ := (hφY_seq j y₂).mp h2
          have huEq := hQfn.1.2 j u₁ u₂ hju₁ hju₂
          subst u₂
          exact (I.injective hu₁ hu₂).2)
        (fun j y _ h => by
          obtain_dep ⟨u', f, hju', hu'⟩ := (hφY_seq j y).mp h
          obtain_dep ⟨f', _, y', hy'Y₀, hu''⟩ := (hP_XY u').mp (hQfn.output_mem_of_pairMember hju')
          exact (I.injective hu' hu'').2 ▸ hy'Y₀)
      -- 将 `y_seq : n → Y₀` 收入内部初等模型 `Y₀`
      obtain_dep ⟨d₀, S₀, hSubY₀, heY₀⟩ := hExt.2.2.2.2.1
      have hy_memY₀ : M.mem y_seq Y₀ := selem_fseq_mem_l hZF hPack.omega hMc hWtr
        ⟨e₀, he₀W, he₀⟩
        (fun r' p' hr' hp' _ => sp_core_insert_mem_l hZF hPack.omega hκOrd hPack.add hPack.core hr' hp')
        hSubY₀ heY₀ hωY₀ hn hyFn
      -- 在 `X` 中执行 `succ m` 层的 currying，将结果 `G ∈ X` 求值于 `y_seq ∈ Y₀`
      obtain_dep ⟨m', hm', hm'ω⟩ := hPack.omega.1.2 m hmω
      obtain_dep ⟨Km', hKm'B, hmKm'⟩ := hChainFn.2.2 m' hm'ω
      obtain_dep ⟨r', hr'⟩ := I.total t e₀
      obtain_dep ⟨l', hl'⟩ := I.total m' r'
      obtain_dep ⟨p', hp'⟩ := I.total l' F_seq
      have hFSH : M.mem F_seq S_H := (hPack.space F_seq).mpr ⟨n, hn, hFfn.mono_target_l I hSubX⟩
      have hl'T : M.mem l' T_inf := (hTinf l').mpr ⟨m', hm'ω, r', (hP₀ r').mpr ⟨t, htT, e₀, he₀ω, hr'⟩, hl'⟩
      obtain_dep ⟨q', hq'⟩ := I.total t F_seq
      have hq'D₀ : M.mem q' D₀ := (hSsk₀.domain q').mpr ⟨t, htT, F_seq, hFSH, hq'⟩
      obtain_dep ⟨G, hGH, hGMem⟩ := ((hBsp Km').mp hKm'B).2.2 q' hq'D₀
      have hp'G : M.PairMember I p' G K_inf :=
        (hKinf m' t e₀ r' l' F_seq p' G hm'ω htT he₀ω hFSH hr' hl' hp').mpr
          ⟨m', t, e₀, r', l', F_seq, htT, hFSH, hr', hl', hp', Or.inl ⟨rfl, Km', q', hmKm', hq', hGMem⟩⟩
      have hGX : M.mem G X := hClosedX G ⟨n, F_seq, l', p', hn, hFfn, hl'T, hp', hp'G⟩
      obtain_dep ⟨_, hCurry⟩ := hChainSucc m m' Km Km' hm' hmKm hmKm'
      obtain_dep ⟨hGFn, hGSpec⟩ := hCurry q' G hGMem
      have hCurryVal : Sp_curry_val_d I ω W H u Km q' y_seq x := by
        refine_pack ⟨t, F_seq, n, hq', hn, hFfn.mono_target_l I hSubX, Or.inl ⟨⟨hyFn.mono_target_l I hExt.1, fun j hj => ?_⟩, s, q, hsH, fun j hj => ?_, hqts, hqx⟩⟩
        · obtain_dep ⟨u', _, hju'⟩ := hQfn.2.2 j hj
          obtain_dep ⟨f, y, hu'Code, _, _, hfFn, _, _, _⟩ := (hφQ j u').mp (hQSpec j u' hju')
          have hjf : M.PairMember I j f F_seq := (hFspec j f).mpr ⟨hj, (hφF j f).mpr ⟨u', y, hju', hu'Code⟩⟩
          exact ⟨f, hjf, hfFn⟩
        · obtain_dep ⟨u', _, hju'⟩ := hQfn.2.2 j hj
          obtain_dep ⟨f, y, hu'Code, _, _, _, v, hjv, hyv⟩ := (hφQ j u').mp (hQSpec j u' hju')
          have hjy : M.PairMember I j y y_seq := (hySpec j y).mpr ⟨hj, (hφY_seq j y).mpr ⟨u', f, hju', hu'Code⟩⟩
          have hjf : M.PairMember I j f F_seq := (hFspec j f).mpr ⟨hj, (hφF j f).mpr ⟨u', y, hju', hu'Code⟩⟩
          exact_pack ⟨y, f, v, hjy, hjf, hyv, hjv⟩
      have hGyx : M.PairMember I y_seq x G := (hGSpec y_seq x).mpr ⟨hExt.1 y_seq hy_memY₀, hCurryVal⟩
      exact (hY x).mpr ⟨hPack.graph.output_mem_of_pairMember hpx, G, y_seq, hGX, hy_memY₀, hGFn, hGyx⟩
    · exact hx ▸ hXY e₀ he₀X
    · exact hx ▸ hXY ω hωX
    · exact hx ▸ hXY κ hκX
    · exact hx ▸ hXY W hWX
    · exact hx ▸ hXY Vseq hVseqX
  obtain_dep ⟨dY, SY, hSubY', heY, _, _, _, _, _, _, _, _, _, _⟩ :=
    hPack.closed_props_l hZFC hSubY hClosedY
  -- 证明 `Y ∩ W = Y₀`
  have hYW : ∀ z, M.mem z W → (M.mem z Y ↔ M.mem z Y₀) := by
    intro z hzW
    refine ⟨fun hzY => ?_, fun hzY₀ => hY₀Y z hzY₀⟩
    obtain_dep ⟨_, f, y, hfX, hyY₀, hfFn, hyz⟩ := (hY z).mp hzY
    have hEmptyW : M.IsSetFunctionFromTo I e₀ e₀ W :=
      ⟨⟨fun p hp => (he₀ p hp).elim, fun _ _ _ ⟨p, _, hp⟩ => (he₀ p hp).elim⟩,
        fun i => ⟨fun hi => (he₀ i hi).elim, fun ⟨_, p, _, hp⟩ => (he₀ p hp).elim⟩,
        fun i hi => (he₀ i hi).elim⟩
    obtain_dep ⟨m₁, σ₁, V₁, hm₁ω, hσ₁Add, hσ₁ℓ, hV₁, hyV₁, _, _, _⟩ :=
      sp_v_step_mem_l hZF hPack.omega hκOrd hωκ hPack.add hPack.core he₀ω hEmptyW (hExt.1 y hyY₀)
    obtain_dep ⟨m₂, σ₂, V₂, hm₂ω, hσ₂Add, hσ₂ℓ, hV₂, hzV₂, _, _, _⟩ :=
      sp_v_step_mem_l hZF hPack.omega hκOrd hωκ hPack.add hPack.core he₀ω hEmptyW hzW
    have hV₁W : M.mem V₁ W := ZF.v_mem_l I hZF hV₁ hPack.core hσ₁ℓ
    have hV₂W : M.mem V₂ W := ZF.v_mem_l I hZF hV₂ hPack.core hσ₂ℓ
    have hV₁SubW : M.MemberSubset V₁ W := hWtr V₁ hV₁W
    have hV₂SubW : M.MemberSubset V₂ W := hWtr V₂ hV₂W
    have hωSubX := selem_omega_subset_l I hPack.hmem.2 hHtr hZF hPack.omega hSubX' heX hωX
    have hVseq₁ : M.PairMember I m₁ V₁ Vseq := (hVseqSpec m₁ V₁).mpr ⟨hm₁ω, σ₁, hσ₁Add, hV₁⟩
    have hVseq₂ : M.PairMember I m₂ V₂ Vseq := (hVseqSpec m₂ V₂).mpr ⟨hm₂ω, σ₂, hσ₂Add, hV₂⟩
    have hV₁X : M.mem V₁ X := selem_entry_value_l I hPack.hmem.2 hHtr hZF hPack.omega
      hSubX' heX hVseqX (hωSubX m₁ hm₁ω) hVseqFn.1.2 hVseq₁
    have hV₂X : M.mem V₂ X := selem_entry_value_l I hPack.hmem.2 hHtr hZF hPack.omega
      hSubX' heX hVseqX (hωSubX m₂ hm₂ω) hVseqFn.1.2 hVseq₂
    have he₀V₂ : M.mem e₀ V₂ := by
      have hκσ₂ : M.MemberSubset κ σ₂ := by
        rcases (hPack.omega.members_areOrdinals hKP m₂ hm₂ω).trichotomy hZF.1
            (hPack.omega.members_areOrdinals hKP e₀ he₀ω) (KP.difference_exists_d hKP)
            (KP.intersection_exists_d hKP m₂ e₀) with hEq | hm₂e | he₀m₂
        · have heq := hZF.1.eq_of_same_members m₂ e₀ hEq
          subst m₂
          rw [(ZF.ordinalAddition_zero_iff hZF I he₀).mp hσ₂Add]
          exact fun _ h => h
        · exact (he₀ m₂ hm₂e).elim
        · have hκMem : M.mem κ σ₂ :=
            (ZF.ordinalAddition_mem_iff hZF I (hPack.omega.members_areOrdinals hKP m₂ hm₂ω) hσ₂Add).mpr
              (Or.inr ⟨e₀, he₀m₂, (ZF.ordinalAddition_zero_iff hZF I he₀).mpr rfl⟩)
          exact (hLim.1.mem hσ₂ℓ).transitive κ hκMem
      exact ZF.v_ordinal_mem_l I hZF hV₂ (hκσ₂ e₀ (hωκ e₀ he₀ω))
    let ρg : Env M 3 := ((⟨fun _ => f, fun _ => f⟩ : Env M 1).push V₂).push e₀
    let φg : BinarySchema 3 := {
      code := closedₛ .disj
        (.conj (.mem .newest (.bound 3))
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4)))
        (.conj (Formula.extensionalEq .newest (.bound 2))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5))
            (.neg (.mem .newest (.bound 4)))))) }
    have hφg a b : φg.denote ρg a b ↔
        (M.mem b V₂ ∧ M.PairMember I a b f) ∨ (b = e₀ ∧ ∃ u', M.PairMember I a u' f ∧ ¬ M.mem u' V₂) := by
      simp only [schema_eval, φg, ρg, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff, Formula.satisfies_neg_iff,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨g, hgFn, hgSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φg ρg
      (source := V₁) (target := V₂)
      (fun a ha => by
        obtain_dep ⟨u', _, hau'⟩ := hfFn.2.2 a (hV₁SubW a ha)
        by_cases hu'V₂ : M.mem u' V₂
        · exact ⟨u', (hφg a u').mpr (Or.inl ⟨hu'V₂, hau'⟩)⟩
        · exact ⟨e₀, (hφg a e₀).mpr (Or.inr ⟨rfl, u', hau', hu'V₂⟩)⟩)
      (fun a _ b₁ b₂ h1 h2 => by
        rcases (hφg a b₁).mp h1 with ⟨hb₁V, hab₁⟩ | ⟨hb₁, u₁, hau₁, hn₁⟩ <;>
          rcases (hφg a b₂).mp h2 with ⟨hb₂V, hab₂⟩ | ⟨hb₂, u₂, hau₂, hn₂⟩
        · exact hfFn.1.2 a b₁ b₂ hab₁ hab₂
        · exact (hn₂ ((hfFn.1.2 a b₁ u₂ hab₁ hau₂) ▸ hb₁V)).elim
        · exact (hn₁ ((hfFn.1.2 a u₁ b₂ hau₁ hab₂) ▸ hb₂V)).elim
        · exact hb₁.trans hb₂.symm)
      (fun a b _ h => by
        rcases (hφg a b).mp h with ⟨hbV₂, _⟩ | ⟨hb, _⟩
        · exact hbV₂
        · exact hb ▸ he₀V₂)
    have hgW : M.mem g W := sp_fun_core_mem_l hZF hPack.omega hκOrd hPack.add hPack.core
      hm₁ω hm₂ω hσ₁Add hσ₂Add hV₁ hV₂ hgFn
    have hgH : M.mem g H := hW_sub_H g hgW
    have hfH : M.mem f H := hSubX f hfX
    have hV₁H : M.mem V₁ H := hSubX V₁ hV₁X
    have hV₂H : M.mem V₂ H := hSubX V₂ hV₂X
    let ρgL : Env L 3 := ((⟨fun _ => ⟨f, hfH⟩, fun _ => ⟨f, hfH⟩⟩ : Env L 1).push
      ⟨V₁, hV₁H⟩).push ⟨V₂, hV₂H⟩
    let ρgQ : Env Q 3 := ((⟨fun _ => ⟨f, hfX⟩, fun _ => ⟨f, hfX⟩⟩ : Env Q 1).push ⟨V₁, hV₁X⟩).push ⟨V₂, hV₂X⟩
    let φg' : UnarySchema 3 := {
      code := closedₛ .conj (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 2) (.bound 1))
        (Formula.forallMem (.bound 2) (Formula.forallMem (.bound 2)
          (.imp (entry_m (.bound 1) .newest (.bound 5)) (entry_m (.bound 1) .newest (.bound 2))))) }
    have hφg' (w : L.Domain) : φg'.denote ρgL w ↔
        M.IsSetFunctionFromTo I w.val V₁ V₂ ∧
          ∀ a b, M.mem a V₁ → M.mem b V₂ → Entry_d M a b f → Entry_d M a b w.val := by
      simp only [schema_eval, φg', Formula.satisfies_conj_iff,
        Formula.satisfies_isFunctionFromTo_iff (kpair_interpretation_l L hEL hPL) hEL,
        Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, entry_sat_l L hEL,
        Definitional.Term.eval_newest, Term.eval_bound]
      change (L.IsSetFunctionFromTo (kpair_interpretation_l L hEL hPL) w ⟨V₁, hV₁H⟩ ⟨V₂, hV₂H⟩ ∧
          ∀ (a : L.Domain), L.mem a ⟨V₁, hV₁H⟩ → ∀ (b : L.Domain), L.mem b ⟨V₂, hV₂H⟩ →
            Entry_d L a b ⟨f, hfH⟩ → Entry_d L a b w) ↔ _
      refine and_congr
        (smem_function_l I hPack.hmem.1 hPack.hmem.2 hHtr hZF.1 (KP.exists_pair hKP) hPL w ⟨V₁, hV₁H⟩ ⟨V₂, hV₂H⟩)
        ⟨fun h a b ha hb hab => ?_, fun h a ha b hb hab => ?_⟩
      · have haH := hW_sub_H a (hV₁SubW a ha)
        have hbH := hW_sub_H b (hV₂SubW b hb)
        exact (smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr ⟨a, haH⟩ ⟨b, hbH⟩ w).mp
          (h ⟨a, haH⟩ ((smem_member_l I hPack.hmem.1 hPack.hmem.2 _ _).mpr ha)
            ⟨b, hbH⟩ ((smem_member_l I hPack.hmem.1 hPack.hmem.2 _ _).mpr hb)
            ((smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr ⟨a, haH⟩ ⟨b, hbH⟩ ⟨f, hfH⟩).mpr hab))
      · exact (smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr a b w).mpr
          (h a.val b.val ((smem_member_l I hPack.hmem.1 hPack.hmem.2 a ⟨V₁, hV₁H⟩).mp ha)
            ((smem_member_l I hPack.hmem.1 hPack.hmem.2 b ⟨V₂, hV₂H⟩).mp hb)
            ((smem_entry_l I hPack.hmem.1 hPack.hmem.2 hHtr a b ⟨f, hfH⟩).mp hab))
    obtain_dep ⟨g', hg'⟩ := selem_witness_l I hZF hPack.omega hSubX' heX φg' ρgL ρgQ
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
      ⟨⟨g, hgH⟩, (hφg' ⟨g, hgH⟩).mpr ⟨hgFn, fun a b ha hb hab =>
        (hgSpec a b).mpr ⟨ha, (hφg a b).mpr (Or.inl ⟨hb, hab⟩)⟩⟩⟩
    obtain_dep ⟨hg'Fn, hg'Spec⟩ := (hφg' ⟨g'.val, hSubX'.subset g'.val g'.property⟩).mp hg'
    have hg'W : M.mem g'.val W := sp_fun_core_mem_l hZF hPack.omega hκOrd hPack.add hPack.core
      hm₁ω hm₂ω hσ₁Add hσ₂Add hV₁ hV₂ hg'Fn
    have hg'Y₀ : M.mem g'.val Y₀ := hExt.2.2.1 g'.val ((hX₀ g'.val).mpr ⟨g'.property, hg'W⟩)
    obtain_dep ⟨d₀, S₀, hSubY₀, heY₀⟩ := hExt.2.2.2.2.1
    exact selem_entry_value_l I hMc.2 hWtr hZF hPack.omega hSubY₀ heY₀ hg'Y₀ hyY₀ hg'Fn.1.2
      (hg'Spec y z hyV₁ hzV₂ hyz)
  have hYκ : ∀ ξ, M.mem ξ κ → (M.mem ξ Y ↔ M.mem ξ X) := fun ξ hξ =>
    (hYW ξ (hκ_sub_W ξ hξ)).trans ((hExt.2.2.2.1 ξ hξ).trans
      ((hX₀ ξ).trans ⟨And.left, fun h => ⟨h, hκ_sub_W ξ hξ⟩⟩))
  have hCap : Sp_capture_d κ A Y := by
    obtain_dep ⟨B, b, hBA, hBY₀, hbSpec, hbB⟩ := hExt.2.2.2.2.2
    exact_pack ⟨B, b, hBA, hY₀Y B hBY₀, fun w => (hbSpec w).trans
      ⟨fun ⟨hwY₀, hwκ⟩ => ⟨hY₀Y w hwY₀, hwκ⟩, fun ⟨hwY, hwκ⟩ => ⟨(hYW w (hκ_sub_W w hwκ)).mp hwY, hwκ⟩⟩, hbB⟩
  exact_pack ⟨Y, dY, SY, hSubY', heY, hXY, hY₀Y, hY_cnt, hClosedY, hYW, hYκ, hCap⟩

end HChiLiftTheorem

end YesMetaZFC.SetTheory.Pmax.Prep