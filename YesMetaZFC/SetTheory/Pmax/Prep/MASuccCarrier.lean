import YesMetaZFC.SetTheory.Pmax.Prep.MAContinuumUpper

/-! # 后继基数上的 Martin 公理归约至前驱基数载体

在 ZFC 模型中，若任意载体为无限基数 `κ`、顶元为 `∅` 的 ω-c.c. 偏序对所有大小 `≤ κ`
的稠密集族都有泛行滤子（`Ma_carrier_le_d`），则对任意满足 `IsCardinalSuccessor J η κ`
的后继基数 `η` 都成立完整 Martin 公理 `Ma_d E J ω η`。

本模块复用 `MASyntax.lean` 的小初等子结构截断 `P ∩ N` 与注入缩回技术，仅将基数判据
从 `< κ` 替换为 `|𝒟| < η → |𝒟| ≤ κ`（`card_le_pred_of_lt_succ_l`）。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section SuccCarrier

/-- 载体固定为 `κ`、顶元为 `∅` 且允许稠密集族大小至多 `κ`（含 `= κ`）的 Martin 公理。 -/
noncomputable def Ma_carrier_le_d {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω κ : M.Domain) : Prop :=
  ∀ R 𝒟, (∃ e, (∀ x, ¬ M.mem x e) ∧ ∀ p, M.mem p κ → Entry_d M p e R) →
    Cond_order_d M κ R κ → Ccc_d M I ω κ R κ →
    M.CardinalLessOrEqual I 𝒟 κ →
    (∀ D, M.mem D 𝒟 → Dense_set_d M κ R κ D) →
    ∃ F, Poset_filter_d M κ R κ F ∧ ∀ D, M.mem D 𝒟 → ∃ q, M.mem q F ∧ M.mem q D

/-- 将大小 `≤ κ` 的非空 ω-c.c. 偏序缩回载体 `κ`（顶元 `∅`），并把 `Ma_carrier_le_d` 滤子回传给原偏序。 -/
theorem ma_carrier_le_retract_l {M : Structure.{u}} (hZFC : M.Models ZFC) {ω κ P R 𝒟 : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hMA : Ma_carrier_le_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hne : ∃ p, M.mem p P) (O : Cond_order_d M P R P)
    (hCcc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P R P)
    (hLe : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P κ)
    (hLeD : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) 𝒟 κ)
    (hD : ∀ D, M.mem D 𝒟 → Dense_set_d M P R P D) :
    ∃ F, Poset_filter_d M P R P F ∧ ∀ D, M.mem D 𝒟 → ∃ q, M.mem q F ∧ M.mem q D := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  have hκLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ
  have hωκ := hω.subset_limitOrdinal hKP hκLim
  have he₀κ : M.mem e₀ κ := by
    obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
    exact (hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))) ▸ hωκ e' he'ω
  obtain ⟨F₀, hF₀⟩ := hLe
  -- 1. 构造避开 `e₀` 的单射 `F' : P ↪ κ` (`p ↦ succ(F₀ p)`)
  let ρF' : Env M 1 := ⟨fun _ => F₀, fun _ => F₀⟩
  let φF' : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
      (Formula.isSuccessor (.bound 1) .newest)) }
  have hφF' p s : φF'.denote ρF' p s ↔ ∃ α, M.PairMember I p α F₀ ∧ M.SuccessorOf s α := by
    simp only [schema_eval, φF', Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_isSuccessor_iff]
    rfl
  obtain_dep ⟨F', hF'Fn, hF'⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φF' ρF' (source := P) (target := κ)
    (fun p hp => by
      obtain_dep ⟨α, _, hpα⟩ := hF₀.1.2.2 p hp
      obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP α
      exact ⟨s, (hφF' p s).mpr ⟨α, hpα, hs⟩⟩)
    (fun p _ s₁ s₂ h1 h2 => by
      obtain_dep ⟨α₁, h1α, h1s⟩ := (hφF' p s₁).mp h1
      obtain_dep ⟨α₂, h2α, h2s⟩ := (hφF' p s₂).mp h2
      have rfl_α := hF₀.1.1.2 p α₁ α₂ h1α h2α
      subst α₂
      exact h1s.eq hZF.1 h2s)
    (fun p s _ h => by
      obtain_dep ⟨α, hα, hs⟩ := (hφF' p s).mp h
      exact infinite_cardinal_succ_mem_l hZF I hω hκ (hF₀.1.output_mem_of_pairMember hα) hs)
  have hF'Inj : M.IsSetInjectionFromTo I F' P κ := by
    refine ⟨hF'Fn, fun p q s h1 h2 => ?_⟩
    obtain_dep ⟨α, hpα, hps⟩ := (hφF' p s).mp ((hF' p s).mp h1).2
    obtain_dep ⟨β, hqβ, hqs⟩ := (hφF' q s).mp ((hF' q s).mp h2).2
    have hακ := hF₀.1.output_mem_of_pairMember hpα
    have hβκ := hF₀.1.output_mem_of_pairMember hqβ
    have hαβ : α = β := by
      have h1s : M.mem α s := (hps α).mpr (Or.inr fun _ => Iff.rfl)
      have h2s : M.mem β s := (hqs β).mpr (Or.inr fun _ => Iff.rfl)
      rcases (hqs α).mp h1s with h12 | hsame
      · rcases (hps β).mp h2s with h21 | hsame'
        · exact False.elim (hκLim.1.wellOrder.linear.irrefl α hακ
            (hκLim.1.wellOrder.linear.trans α hακ β hβκ α hακ h12 h21))
        · exact hZF.1.eq_of_same_members α β (fun z => (hsame' z).symm)
      · exact hZF.1.eq_of_same_members α β hsame
    subst β
    exact hF₀.2 p q α hpα hqβ
  have hF'ne {p s} (hps : M.PairMember I p s F') : s ≠ e₀ := by
    intro heq
    subst s
    obtain_dep ⟨α, _, hs⟩ := (hφF' p e₀).mp ((hF' p e₀).mp hps).2
    exact he₀ α ((hs α).mpr (Or.inr (fun _ => Iff.rfl)))
  -- 2. 沿 `F'` 构造缩回函数 `G : κ → P` (`G (F' p) = p`)
  obtain_dep ⟨G, hG, hRet⟩ := ZF.injection_retract_l I hZF hF'Inj (fun _ h => h) hp₀
  -- 3. 在 `κ` 上定义令 `e₀` 为顶元的序关系 `R'`，并验证预序与 ω-c.c.
  let ρR : Env M 3 := ((⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1).push G).push R
  let φR : BinarySchema 3 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 4))
      (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 4)))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 5))
            (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5))
              (entry_m (.bound 1) .newest (.bound 4)))))))) }
  have hφR α β : φR.denote ρR α β ↔
      β = e₀ ∨ (α ≠ e₀ ∧ β ≠ e₀ ∧ ∃ p q, M.PairMember I α p G ∧ M.PairMember I β q G ∧ Entry_d M p q R) := by
    simp only [schema_eval, φR, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I, entry_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨R', _, hR'⟩ := ZF.exists_setRelationOn_of_denote hZF I φR ρR κ
  have specR α β : Entry_d M α β R' ↔ M.mem α κ ∧ M.mem β κ ∧
      (β = e₀ ∨ (α ≠ e₀ ∧ β ≠ e₀ ∧ ∃ p q, M.PairMember I α p G ∧ M.PairMember I β q G ∧ Entry_d M p q R)) :=
    (hR' α β).trans (and_congr_right fun _ => and_congr_right fun _ => hφR α β)
  have hO' : Cond_order_d M κ R' κ := by
    refine ⟨fun α hα => (specR α α).mpr ⟨hα, hα, ?_⟩, fun α β γ hα hβ hγ hαβ hβγ => ?_,
      fun α _ hακ => False.elim (KP.mem_irrefl_d hKP κ ((specR α κ).mp hακ).2.1)⟩
    · by_cases hae : α = e₀
      · exact Or.inl hae
      · obtain_dep ⟨p, hp, hαp⟩ := hG.2.2 α hα
        exact Or.inr ⟨hae, hae, p, p, hαp, hαp, O.refl p hp⟩
    · refine (specR α γ).mpr ⟨hα, hγ, ?_⟩
      rcases ((specR β γ).mp hβγ).2.2 with rfl | ⟨hβe, hγe, q, r, hβq, hγr, hqr⟩
      · exact Or.inl rfl
      · rcases ((specR α β).mp hαβ).2.2 with rfl | ⟨hαe, _, p, q', hαp, hβq', hpq⟩
        · exact False.elim (hβe rfl)
        · have heq := hG.1.2 β q q' hβq hβq'
          subst q'
          exact Or.inr ⟨hαe, hγe, p, r, hαp, hγr, O.trans p q r
            (hG.output_mem_of_pairMember hαp) (hG.output_mem_of_pairMember hβq)
            (hG.output_mem_of_pairMember hγr) hpq hqr⟩
  have hCcc' : Ccc_d M I ω κ R' κ := by
    intro A hA
    by_cases he₀A : M.mem e₀ A
    · obtain_dep ⟨e₁, he₁, he₁ω⟩ := hω.1.1
      have hsub : M.MemberSubset A ω := by
        intro α hαA
        have hακ := (hA.1 α hαA).1
        have hcmp : Cmp_d M κ R' κ α e₀ := ⟨α, ⟨hακ, (hA.1 α hαA).2, hO'.refl α hακ⟩,
          (specR α e₀).mpr ⟨hακ, he₀κ, Or.inl rfl⟩⟩
        have rfl_α := hA.2 α e₀ hαA he₀A hcmp
        subst α
        exact (hZF.1.eq_of_same_members e₀ e₁ (fun x => iff_of_false (he₀ x) (he₁ x))) ▸ he₁ω
      exact ZF.exists_inclusionInjection hZF I hsub
    · let ρA : Env M 2 := (⟨fun _ => G, fun _ => G⟩ : Env M 1).push A
      let φA : UnarySchema 2 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))) }
      obtain_dep ⟨A', hA'⟩ := ZF.separation_exists_d hZF φA ρA P
      have specA' p : M.mem p A' ↔ M.mem p P ∧ ∃ α, M.mem α A ∧ M.PairMember I α p G := by
        refine (hA' p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φA, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      have hAntA' : Antichain_d M P R P A' := by
        refine ⟨fun p hp => ⟨((specA' p).mp hp).1, fun hpe => KP.mem_irrefl_d hKP P (hpe ▸ ((specA' p).mp hp).1)⟩,
          fun p₁ p₂ hp1 hp2 ⟨r, hr, hr2⟩ => ?_⟩
        obtain_dep ⟨_, α₁, hα1A, h1G⟩ := (specA' p₁).mp hp1
        obtain_dep ⟨_, α₂, hα2A, h2G⟩ := (specA' p₂).mp hp2
        have hα1ne : α₁ ≠ e₀ := fun he => he₀A (he ▸ hα1A)
        have hα2ne : α₂ ≠ e₀ := fun he => he₀A (he ▸ hα2A)
        obtain_dep ⟨γ, hγκ, hrγ⟩ := hF'Inj.1.2.2 r hr.1
        have hγne := hF'ne hrγ
        have hγr := hRet r γ hrγ
        have hcmp : Cmp_d M κ R' κ α₁ α₂ :=
          ⟨γ, ⟨hγκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hγκ),
            (specR γ α₁).mpr ⟨hγκ, (hA.1 α₁ hα1A).1, Or.inr ⟨hγne, hα1ne, r, p₁, hγr, h1G, hr.2.2⟩⟩⟩,
            (specR γ α₂).mpr ⟨hγκ, (hA.1 α₂ hα2A).1, Or.inr ⟨hγne, hα2ne, r, p₂, hγr, h2G, hr2⟩⟩⟩
        have heq := hA.2 α₁ α₂ hα1A hα2A hcmp
        subst α₂
        exact hG.1.2 α₁ p₁ p₂ h1G h2G
      obtain_dep ⟨J_A', hJ_A'⟩ := hCcc A' hAntA'
      let φJ : BinarySchema 1 := { code := closedₛ Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2) }
      have hφJ α p : φJ.denote (⟨fun _ => G, fun _ => G⟩ : Env M 1) α p ↔ M.PairMember I α p G :=
        readₛ Formula.satisfies_orderedPairMem_iff I _ _ _ _
      obtain_dep ⟨J_AG, hJ_AG, hPairs⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φJ
        (⟨fun _ => G, fun _ => G⟩ : Env M 1) (source := A) (target := A')
        (fun α _ => let ⟨p, _, hαp⟩ := hG.2.2 α (hA.1 α ‹_›).1; ⟨p, (hφJ α p).mpr hαp⟩)
        (fun α _ p₁ p₂ h1 h2 => hG.1.2 α p₁ p₂ ((hφJ α p₁).mp h1) ((hφJ α p₂).mp h2))
        (fun α p hα h => let hpG := (hφJ α p).mp h; (specA' p).mpr ⟨hG.output_mem_of_pairMember hpG, α, hα, hpG⟩)
      have hInj_AG : M.IsSetInjectionFromTo I J_AG A A' := by
        refine ⟨hJ_AG, fun α₁ α₂ p h1 h2 => ?_⟩
        have hα1A := hJ_AG.input_mem_of_pairMember h1
        have hα2A := hJ_AG.input_mem_of_pairMember h2
        have h1G := (hφJ α₁ p).mp ((hPairs α₁ p).mp h1).2
        have h2G := (hφJ α₂ p).mp ((hPairs α₂ p).mp h2).2
        have hpP := hG.output_mem_of_pairMember h1G
        exact hA.2 α₁ α₂ hα1A hα2A ⟨α₁, ⟨(hA.1 α₁ hα1A).1, (hA.1 α₁ hα1A).2, hO'.refl α₁ (hA.1 α₁ hα1A).1⟩,
          (specR α₁ α₂).mpr ⟨(hA.1 α₁ hα1A).1, (hA.1 α₂ hα2A).1, Or.inr
            ⟨fun h => he₀A (h ▸ hα1A), fun h => he₀A (h ▸ hα2A), p, p, h1G, h2G, O.refl p hpP⟩⟩⟩
      exact ZF.exists_compositionInjection hZF I hInj_AG hJ_A'
  -- 4. 构造搬运后的稠密集族 `𝒟'`（大小仍 `≤ κ`）
  obtain ⟨Powκ, hPowκ⟩ := ZF.exists_powerSet hZF κ
  let ρD : Env M 3 := ((⟨fun _ => G, fun _ => G⟩ : Env M 1).push e₀).push κ
  let φD : BinarySchema 3 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 3))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 6))
            (.mem .newest (.bound 3))))))) }
  have hφD D D' : φD.denote ρD D D' ↔ ∀ α, M.mem α D' ↔
      M.mem α κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ M.mem p D := by
    simp only [schema_eval, φD, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain_dep ⟨Ψ, hΨFn, hΨ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φD ρD (source := 𝒟) (target := Powκ)
    (fun D _ => by
      let ψD : UnarySchema 4 := {
        code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 3)))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
            (.mem .newest (.bound 2)))) }
      obtain_dep ⟨D', hD'⟩ := ZF.separation_exists_d hZF ψD (ρD.push D) κ
      refine ⟨D', (hφD D D').mpr fun α => (hD' α).trans (and_congr_right fun _ => ?_)⟩
      simp only [schema_read, ψD, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
        Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff]
      rfl)
    (fun D _ D₁ D₂ h1 h2 => hZF.1.eq_of_same_members D₁ D₂ fun α =>
      ((hφD D D₁).mp h1 α).trans ((hφD D D₂).mp h2 α).symm)
    (fun D D' _ h => (hPowκ D').mpr fun α hα => ((hφD D D').mp h α).mp hα |>.1)
  obtain ⟨𝒟₀, h𝒟₀⟩ := ZF.exists_range_of_setFunction hZF I hΨFn.1 hΨFn.2.1
  let ψAll : UnarySchema 1 := { code := closedₛ .neg (Formula.extensionalEq .newest (.bound 1)) }
  obtain_dep ⟨D_all, hD_all⟩ := ZF.separation_exists_d hZF ψAll (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1) κ
  have specAll α : M.mem α D_all ↔ M.mem α κ ∧ α ≠ e₀ := by
    refine (hD_all α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψAll, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain ⟨𝒟', h𝒟'⟩ := KP.exists_insert hKP 𝒟₀ D_all
  have hΨinto : M.IsSetFunctionFromTo I Ψ 𝒟 𝒟₀ :=
    ⟨hΨFn.1, hΨFn.2.1, fun D hD0 =>
      let ⟨D', _, hPD'⟩ := hΨFn.2.2 D hD0; ⟨D', (h𝒟₀ D').mpr ⟨D, hPD'⟩, hPD'⟩⟩
  have hLe' : M.CardinalLessOrEqual I 𝒟' κ := by
    have h𝒟₀_𝒟 := ZFC.surjection_bound_l I hZFC hΨinto fun E hE =>
      let ⟨D, hPD⟩ := (h𝒟₀ E).mp hE; ⟨D, hΨFn.input_mem_of_pairMember hPD, hPD⟩
    obtain ⟨f₁, hf₁⟩ := h𝒟₀_𝒟
    obtain ⟨f₂, hf₂⟩ := id hLeD
    exact ZF.infinite_insert_l I hZF hω hκ (ZF.exists_compositionInjection hZF I hf₁ hf₂) h𝒟'
  have hDen' : ∀ E, M.mem E 𝒟' → Dense_set_d M κ R' κ E := by
    intro E hE
    rcases (h𝒟' E).mp hE with hE0 | rfl
    · obtain_dep ⟨D, hPD⟩ := (h𝒟₀ E).mp hE0
      obtain_dep ⟨hDmem, hDspec⟩ := (hΨ D E).mp hPD
      have specE α : M.mem α E ↔ M.mem α κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ M.mem p D :=
        (hφD D E).mp hDspec α
      refine ⟨fun α hα => ⟨((specE α).mp hα).1, fun he => KP.mem_irrefl_d hKP κ (he ▸ ((specE α).mp hα).1)⟩,
        fun α hα _ => ?_⟩
      by_cases hae : α = e₀
      · subst α
        have hDenD := hD D hDmem
        obtain_dep ⟨q, hqB, hqD⟩ := hDenD.2 p₀ hp₀ (fun he => KP.mem_irrefl_d hKP P (he ▸ hp₀))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        have hβne := hF'ne hqβ
        have hβq := hRet q β hqβ
        refine ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩, (specE β).mpr ⟨hβκ, hβne, q, hβq, hqD⟩⟩
      · obtain_dep ⟨p, hpP, hαp⟩ := hG.2.2 α hα
        obtain_dep ⟨q, hqB, hqD⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d hKP P (he ▸ hpP))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        have hβne := hF'ne hqβ
        have hβq := hRet q β hqβ
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β α).mpr ⟨hβκ, hα, Or.inr ⟨hβne, hae, q, p, hβq, hαp, hqB.2.2⟩⟩⟩,
          (specE β).mpr ⟨hβκ, hβne, q, hβq, hqD⟩⟩
    · refine ⟨fun α hα => ⟨((specAll α).mp hα).1, fun he => KP.mem_irrefl_d hKP κ (he ▸ ((specAll α).mp hα).1)⟩,
        fun α hα _ => ?_⟩
      obtain_dep ⟨β, hβκ, hp₀β⟩ := hF'Inj.1.2.2 p₀ hp₀
      have hβne := hF'ne hp₀β
      by_cases hae : α = e₀
      · subst α
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩, (specAll β).mpr ⟨hβκ, hβne⟩⟩
      · exact ⟨α, ⟨hα, fun he => KP.mem_irrefl_d hKP κ (he ▸ hα), hO'.refl α hα⟩, (specAll α).mpr ⟨hα, hae⟩⟩
  obtain_dep ⟨F_κ, hF_κ, hMeet_κ⟩ := hMA R' 𝒟' ⟨e₀, he₀, fun α hα => (specR α e₀).mpr ⟨hα, he₀κ, Or.inl rfl⟩⟩
    hO' hCcc' hLe' hDen'
  -- 5. 将 `F_κ` 推前并在 P 中向上封闭为滤子 `F`
  let ρFil : Env M 4 := (((⟨fun _ => F_κ, fun _ => F_κ⟩ : Env M 1).push e₀).push G).push R
  let φFil : UnarySchema 4 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 5))
      (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
        (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4))
          (entry_m .newest (.bound 2) (.bound 3)))))) }
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF φFil ρFil P
  have specFil q : M.mem q F ↔ M.mem q P ∧
      ∃ α, M.mem α F_κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ Entry_d M p q R := by
    refine (hF q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φFil, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Formula.satisfies_orderedPairMem_iff I, entry_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact ⟨((specFil q).mp hq).1, fun he => KP.mem_irrefl_d hKP P (he ▸ ((specFil q).mp hq).1)⟩
  · obtain_dep ⟨α₀, hα₀F, hα₀All⟩ := hMeet_κ D_all ((h𝒟' D_all).mpr (Or.inr rfl))
    obtain ⟨hα₀κ, hα₀ne⟩ := (specAll α₀).mp hα₀All
    obtain_dep ⟨p, hpP, hα₀p⟩ := hG.2.2 α₀ hα₀κ
    exact ⟨p, (specFil p).mpr ⟨hpP, α₀, hα₀F, hα₀ne, p, hα₀p, O.refl p hpP⟩⟩
  · intro q r hq hr hqr
    obtain_dep ⟨hqP, α, hαF, hαne, p, hαp, hpq⟩ := (specFil q).mp hq
    exact (specFil r).mpr ⟨hr, α, hαF, hαne, p, hαp, O.trans p q r (hG.output_mem_of_pairMember hαp) hqP hr hpq hqr⟩
  · intro q₁ q₂ hq₁ hq₂
    obtain_dep ⟨hq₁P, α₁, hα₁F, hα₁ne, p₁, hα₁p₁, hp₁q₁⟩ := (specFil q₁).mp hq₁
    obtain_dep ⟨hq₂P, α₂, hα₂F, hα₂ne, p₂, hα₂p₂, hp₂q₂⟩ := (specFil q₂).mp hq₂
    obtain_dep ⟨γ, hγF, hγα₁, hγα₂⟩ := hF_κ.2.2.2 α₁ α₂ hα₁F hα₂F
    rcases ((specR γ α₁).mp hγα₁).2.2 with rfl | ⟨hγne, _, s, p₁', hγs, hα₁p₁', hsp₁⟩
    · exact False.elim (hα₁ne rfl)
    · rcases ((specR γ α₂).mp hγα₂).2.2 with rfl | ⟨_, _, s', p₂', hγs', hα₂p₂', hsp₂⟩
      · exact False.elim (hα₂ne rfl)
      · have hs' := hG.1.2 γ s s' hγs hγs'; subst s'
        have hp₁' := hG.1.2 α₁ p₁ p₁' hα₁p₁ hα₁p₁'; subst p₁'
        have hp₂' := hG.1.2 α₂ p₂ p₂' hα₂p₂ hα₂p₂'; subst p₂'
        have hsP := hG.output_mem_of_pairMember hγs
        exact ⟨s, (specFil s).mpr ⟨hsP, γ, hγF, hγne, s, hγs, O.refl s hsP⟩,
          O.trans s p₁ q₁ hsP (hG.output_mem_of_pairMember hα₁p₁) hq₁P hsp₁ hp₁q₁,
          O.trans s p₂ q₂ hsP (hG.output_mem_of_pairMember hα₂p₂) hq₂P hsp₂ hp₂q₂⟩
  · intro D hDm
    obtain_dep ⟨D', _, hPD'⟩ := hΨFn.2.2 D hDm
    have hD'mem : M.mem D' 𝒟' := (h𝒟' D').mpr (Or.inl ((h𝒟₀ D').mpr ⟨D, hPD'⟩))
    obtain_dep ⟨α, hαF, hαD'⟩ := hMeet_κ D' hD'mem
    obtain_dep ⟨_, hαne, p, hαp, hpD⟩ := (hφD D D').mp ((hΨ D D').mp hPD').2 α |>.mp hαD'
    have hpP := (hD D hDm).1 p hpD |>.1
    exact ⟨p, (specFil p).mpr ⟨hpP, α, hαF, hαne, p, hαp, O.refl p hpP⟩, hpD⟩

/-- 从前驱基数上的 `Ma_carrier_le_d` 推出后继基数上的完整 `Ma_d E J ω_E η_E`。 -/
theorem ma_succ_from_kappa_carrier_l {E : Structure.{u}} (hE : E.Models ZFC)
    {ω_E κ_E η_E : E.Domain}
    (hωE : E.IsOmega ω_E)
    (hκE : E.IsInfiniteCardinal (kpair_interpretation_l E hE.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))) ω_E κ_E)
    (hηE : E.IsCardinalSuccessor (kpair_interpretation_l E hE.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))) η_E κ_E)
    (hMA : Ma_carrier_le_d (kpair_interpretation_l E hE.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))) ω_E κ_E) :
    Ma_d E (kpair_interpretation_l E hE.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))) ω_E η_E := by
  classical
  let hZF := ZFC.models_zf_l hE
  let hKP := ZF.modelsKP hZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hKP)
  intro P R 𝒟 ⟨p₀, hp₀⟩ O hCcc hSm hD
  have h𝒟κ : E.CardinalLessOrEqual J 𝒟 κ_E := card_le_pred_of_lt_succ_l hE J hηE hκE.1 hSm
  obtain ⟨A₁, hA₁⟩ := KP.exists_insert hKP 𝒟 ω_E
  obtain ⟨A₂, hA₂⟩ := KP.exists_insert hKP A₁ κ_E
  obtain ⟨A₃, hA₃⟩ := KP.exists_insert hKP A₂ P
  obtain ⟨A₄, hA₄⟩ := KP.exists_insert hKP A₃ R
  obtain_dep ⟨A, hA⟩ := KP.exists_insert hKP A₄ p₀
  have hAκ : E.CardinalLessOrEqual J A κ_E := ZF.infinite_insert_l J hZF hωE hκE
    (ZF.infinite_insert_l J hZF hωE hκE (ZF.infinite_insert_l J hZF hωE hκE
      (ZF.infinite_insert_l J hZF hωE hκE (ZF.infinite_insert_l J hZF hωE hκE h𝒟κ hA₁) hA₂) hA₃) hA₄) hA
  have hA_mem x : E.mem x A ↔ E.mem x 𝒟 ∨ x = ω_E ∨ x = κ_E ∨ x = P ∨ x = R ∨ x = p₀ := by
    simp only [hA, hA₄, hA₃, hA₂, hA₁, or_assoc]
  obtain_dep ⟨χ, H, hχ, hωχ, hH, hAH⟩ := ZFC.h_cover_l J hE hωE A
  have hHtr := ZF.h_transitive_l J hZF hH
  have hA_sub : E.MemberSubset A H := fun x hx => hHtr A hAH x hx
  have hωH : E.mem ω_E H := hA_sub ω_E ((hA_mem ω_E).mpr (Or.inr (Or.inl rfl)))
  obtain_dep ⟨c, T, hModel, hMem⟩ := smdl_membership_l J hZF ⟨ω_E, hωH⟩
  obtain_dep ⟨u, C_sk, S_sk, T_sk, D_sk, K_sk, N, hSsk, hHull, hNκ, huN, hClosed⟩ :=
    ssk_hull_bound_l J hE hωE hκE hModel hA_sub hAκ
  obtain_dep ⟨d, S', hSubN, hElem⟩ := selem_of_skolem_l J hZF hωE hModel hSsk.codes hHull.2.1 huN hClosed
  have hAN : E.MemberSubset A N := fun x hx => hHull.1 x hx
  have hPN : E.mem P N := hAN P ((hA_mem P).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hRN : E.mem R N := hAN R ((hA_mem R).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hp₀N : E.mem p₀ N := hAN p₀ ((hA_mem p₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  -- 1. 取交偏序 `(P_N, R_N)`，大小不超过 `κ_E`
  obtain_dep ⟨P_N, hP_N⟩ := ZF.separation_exists_d hZF { code := .mem 0 1 }
    (⟨fun _ => N, fun _ => N⟩ : Env E 1) P
  have specPN x : E.mem x P_N ↔ E.mem x P ∧ E.mem x N := hP_N x
  obtain_dep ⟨R_N, _, hR_N⟩ := ZF.exists_setRelationOn_of_denote hZF J
    { code := closedₛ entry_m (.bound 1) .newest (.bound 2) } (⟨fun _ => R, fun _ => R⟩ : Env E 1) P_N
  have specRN a b : Entry_d E a b R_N ↔ E.mem a P_N ∧ E.mem b P_N ∧ Entry_d E a b R :=
    (hR_N a b).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ entry_sat_l E hZF.1 _ _ _ _)
  have hON : Cond_order_d E P_N R_N P_N :=
    ⟨fun a ha => (specRN a a).mpr ⟨ha, ha, O.refl a ((specPN a).mp ha).1⟩,
     fun a b c ha hb hc hab hbc => (specRN a c).mpr ⟨ha, hc, O.trans a b c
       ((specPN a).mp ha).1 ((specPN b).mp hb).1 ((specPN c).mp hc).1
       ((specRN a b).mp hab).2.2 ((specRN b c).mp hbc).2.2⟩,
     fun a _ haP => False.elim (KP.mem_irrefl_d hKP P_N ((specRN a P_N).mp haP).2.1)⟩
  have hPN_le : E.CardinalLessOrEqual J P_N κ_E := by
    obtain ⟨J₁, hJ₁⟩ := ZF.exists_inclusionInjection hZF J (fun x hx => ((specPN x).mp hx).2)
    obtain ⟨J₂, hJ₂⟩ := hNκ
    exact ZF.exists_compositionInjection hZF J hJ₁ hJ₂
  -- 2. 由初等性 `N ≺ H` 导出 `(P_N, R_N)` 继承 ω-c.c.
  have hMSrcExt := smem_ext_l J hSubN.source hMem hHtr hZF.1
  have hCccN : Ccc_d E J ω_E P_N R_N P_N := by
    intro B hB
    apply hCcc B
    refine ⟨fun p hp => ⟨((specPN p).mp (hB.1 p hp).1).1, fun he =>
      KP.mem_irrefl_d hKP P (he ▸ ((specPN p).mp (hB.1 p hp).1).1)⟩,
      fun p q hp hq ⟨r, hr, hrq⟩ => ?_⟩
    obtain_dep ⟨hpP, hpN⟩ := (specPN p).mp (hB.1 p hp).1
    obtain_dep ⟨hqP, hqN⟩ := (specPN q).mp (hB.1 q hq).1
    have hrH : E.mem r H := hHtr P (hSubN.subset P hPN) r hr.1
    let ρW : Env (smdl_structure_l J (R := T) hSubN.source.2.1) 4 :=
      (((⟨fun _ => ⟨P, hSubN.subset P hPN⟩, fun _ => ⟨P, hSubN.subset P hPN⟩⟩ :
        Env (smdl_structure_l J (R := T) hSubN.source.2.1) 1).push
        ⟨R, hSubN.subset R hRN⟩).push ⟨p, hSubN.subset p hpN⟩).push ⟨q, hSubN.subset q hqN⟩
    let ηW : Env (smdl_structure_l J (R := S') hSubN.target.2.1) 4 :=
      (((⟨fun _ => ⟨P, hPN⟩, fun _ => ⟨P, hPN⟩⟩ :
        Env (smdl_structure_l J (R := S') hSubN.target.2.1) 1).push
        ⟨R, hRN⟩).push ⟨p, hpN⟩).push ⟨q, hqN⟩
    let φW : UnarySchema 4 := {
      code := closedₛ .conj (.mem .newest (.bound 4))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.conj (entry_m .newest (.bound 2) (.bound 3)) (entry_m .newest (.bound 1) (.bound 3)))) }
    have hφW (x' : (smdl_structure_l J (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
        E.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d E x'.val p R ∧ Entry_d E x'.val q R := by
      simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
        entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound]
      refine and_congr (smem_member_l J hSubN.source hMem x' ⟨P, hSubN.subset P hPN⟩)
        (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
          (and_congr (smem_entry_l J hSubN.source hMem hHtr x' ⟨p, hSubN.subset p hpN⟩ ⟨R, hSubN.subset R hRN⟩)
            (smem_entry_l J hSubN.source hMem hHtr x' ⟨q, hSubN.subset q hqN⟩ ⟨R, hSubN.subset R hRN⟩)))
    obtain_dep ⟨r', hr'⟩ := selem_witness_l J hZF hωE hSubN hElem φW ρW ηW
      (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
      ⟨⟨r, hrH⟩, (hφW ⟨r, hrH⟩).mpr ⟨hr.1, hr.2.1, hr.2.2, hrq⟩⟩
    obtain_dep ⟨hr'P, _, hr'p, hr'q⟩ := (hφW ⟨r'.val, hSubN.subset r'.val r'.property⟩).mp hr'
    have hr'PN : E.mem r'.val P_N := (specPN r'.val).mpr ⟨hr'P, r'.property⟩
    exact hB.2 p q hp hq ⟨r'.val, ⟨hr'PN, fun he => KP.mem_irrefl_d hKP P_N (he ▸ hr'PN),
      (specRN r'.val p).mpr ⟨hr'PN, (specPN p).mpr ⟨hpP, hpN⟩, hr'p⟩⟩,
      (specRN r'.val q).mpr ⟨hr'PN, (specPN q).mpr ⟨hqP, hqN⟩, hr'q⟩⟩
  -- 3. 映入截断稠密集族 `𝒟_N = { D ∩ P_N : D ∈ 𝒟 }`
  obtain_dep ⟨PowN, hPowN⟩ := ZF.exists_powerSet hZF P_N
  let ρΨ : Env E 1 := ⟨fun _ => P_N, fun _ => P_N⟩
  let φΨ1 : BinarySchema 1 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 2)))) }
  have hφΨ D E₀ : φΨ1.denote ρΨ D E₀ ↔ ∀ x, E.mem x E₀ ↔ E.mem x P_N ∧ E.mem x D := by
    simp only [schema_eval, φΨ1, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨Ψ, hΨFn, hΨ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF J φΨ1 ρΨ (source := 𝒟) (target := PowN)
    (fun D _ => by
      obtain ⟨E₀, hE₀⟩ := ZF.separation_exists_d hZF { code := .mem 0 1 } (⟨fun _ => D, fun _ => D⟩ : Env E 1) P_N
      exact ⟨E₀, (hφΨ D E₀).mpr fun x => hE₀ x⟩)
    (fun D _ E₁ E₂ h1 h2 => hZF.1.eq_of_same_members E₁ E₂ fun x => ((hφΨ D E₁).mp h1 x).trans ((hφΨ D E₂).mp h2 x).symm)
    (fun D E₀ _ h => (hPowN E₀).mpr fun x hx => ((hφΨ D E₀).mp h x).mp hx |>.1)
  obtain ⟨𝒟_N, h𝒟_N⟩ := ZF.exists_range_of_setFunction hZF J hΨFn.1 hΨFn.2.1
  have hΨinto : E.IsSetFunctionFromTo J Ψ 𝒟 𝒟_N :=
    ⟨hΨFn.1, hΨFn.2.1, fun D hD0 => let ⟨E₀, _, hDE⟩ := hΨFn.2.2 D hD0; ⟨E₀, (h𝒟_N E₀).mpr ⟨D, hDE⟩, hDE⟩⟩
  have hLeN : E.CardinalLessOrEqual J 𝒟_N κ_E := by
    have h𝒟N_𝒟 := ZFC.surjection_bound_l J hE hΨinto fun E₀ hE₀ =>
      let ⟨D, hDE⟩ := (h𝒟_N E₀).mp hE₀; ⟨D, hΨFn.input_mem_of_pairMember hDE, hDE⟩
    obtain ⟨f₁, hf₁⟩ := h𝒟N_𝒟
    obtain ⟨f₂, hf₂⟩ := id h𝒟κ
    exact ZF.exists_compositionInjection hZF J hf₁ hf₂
  have hDenN : ∀ E₀, E.mem E₀ 𝒟_N → Dense_set_d E P_N R_N P_N E₀ := by
    intro E₀ hE₀
    obtain_dep ⟨D, hDE⟩ := (h𝒟_N E₀).mp hE₀
    obtain_dep ⟨hDmem, hEspec⟩ := (hΨ D E₀).mp hDE
    have specE x : E.mem x E₀ ↔ E.mem x P_N ∧ E.mem x D := (hφΨ D E₀).mp hEspec x
    refine ⟨fun x hx => ⟨((specE x).mp hx).1, fun he => KP.mem_irrefl_d hKP P_N (he ▸ ((specE x).mp hx).1)⟩,
      fun p hp _ => ?_⟩
    obtain_dep ⟨hpP, hpN⟩ := (specPN p).mp hp
    have hDN : E.mem D N := hAN D ((hA_mem D).mpr (Or.inl hDmem))
    obtain_dep ⟨r₀, hr₀, hr₀D⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d hKP P (he ▸ hpP))
    have hr₀H : E.mem r₀ H := hHtr P (hSubN.subset P hPN) r₀ hr₀.1
    let ρW : Env (smdl_structure_l J (R := T) hSubN.source.2.1) 4 :=
      (((⟨fun _ => ⟨P, hSubN.subset P hPN⟩, fun _ => ⟨P, hSubN.subset P hPN⟩⟩ :
        Env (smdl_structure_l J (R := T) hSubN.source.2.1) 1).push
        ⟨R, hSubN.subset R hRN⟩).push ⟨D, hSubN.subset D hDN⟩).push ⟨p, hSubN.subset p hpN⟩
    let ηW : Env (smdl_structure_l J (R := S') hSubN.target.2.1) 4 :=
      (((⟨fun _ => ⟨P, hPN⟩, fun _ => ⟨P, hPN⟩⟩ :
        Env (smdl_structure_l J (R := S') hSubN.target.2.1) 1).push
        ⟨R, hRN⟩).push ⟨D, hDN⟩).push ⟨p, hpN⟩
    let φW : UnarySchema 4 := {
      code := closedₛ .conj (.mem .newest (.bound 4))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.conj (entry_m .newest (.bound 1) (.bound 3)) (.mem .newest (.bound 2)))) }
    have hφW (x' : (smdl_structure_l J (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
        E.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d E x'.val p R ∧ E.mem x'.val D := by
      simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
        entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound]
      refine and_congr (smem_member_l J hSubN.source hMem x' ⟨P, hSubN.subset P hPN⟩)
        (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
          (and_congr (smem_entry_l J hSubN.source hMem hHtr x' ⟨p, hSubN.subset p hpN⟩ ⟨R, hSubN.subset R hRN⟩)
            (smem_member_l J hSubN.source hMem x' ⟨D, hSubN.subset D hDN⟩)))
    obtain_dep ⟨r, hr⟩ := selem_witness_l J hZF hωE hSubN hElem φW ρW ηW
      (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
      ⟨⟨r₀, hr₀H⟩, (hφW ⟨r₀, hr₀H⟩).mpr ⟨hr₀.1, hr₀.2.1, hr₀.2.2, hr₀D⟩⟩
    obtain_dep ⟨hrP, _, hrp, hrD⟩ := (hφW ⟨r.val, hSubN.subset r.val r.property⟩).mp hr
    have hrPN : E.mem r.val P_N := (specPN r.val).mpr ⟨hrP, r.property⟩
    exact ⟨r.val, ⟨hrPN, fun he => KP.mem_irrefl_d hKP P_N (he ▸ hrPN), (specRN r.val p).mpr ⟨hrPN, hp, hrp⟩⟩,
      (specE r.val).mpr ⟨hrPN, hrD⟩⟩
  -- 4. 召回 `ma_carrier_le_retract_l` 得到 `F_N`，向上封闭成 `(P, R)` 滤子 `F`
  obtain_dep ⟨F_N, hF_N, hMeet_N⟩ := ma_carrier_le_retract_l hE hωE hκE hMA ⟨p₀, (specPN p₀).mpr ⟨hp₀, hp₀N⟩⟩
    hON hCccN hPN_le hLeN hDenN
  let ρF : Env E 2 := (⟨fun _ => F_N, fun _ => F_N⟩ : Env E 1).push R
  let φF : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))) }
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF φF ρF P
  have specF q : E.mem q F ↔ E.mem q P ∧ ∃ p, E.mem p F_N ∧ Entry_d E p q R := by
    refine (hF q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      entry_sat_l E hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  refine ⟨F, ⟨fun q hq => ⟨((specF q).mp hq).1, fun he => KP.mem_irrefl_d hKP P (he ▸ ((specF q).mp hq).1)⟩,
    ?_, ?_, ?_⟩, fun D hDm => ?_⟩
  · obtain_dep ⟨p, hp⟩ := hF_N.2.1
    have hpP := ((specPN p).mp (hF_N.1 p hp).1).1
    exact ⟨p, (specF p).mpr ⟨hpP, p, hp, O.refl p hpP⟩⟩
  · intro q r hq hr hqr
    obtain_dep ⟨hqP, p, hp, hpq⟩ := (specF q).mp hq
    exact (specF r).mpr ⟨hr, p, hp, O.trans p q r ((specPN p).mp (hF_N.1 p hp).1).1 hqP hr hpq hqr⟩
  · intro q₁ q₂ hq₁ hq₂
    obtain_dep ⟨hq₁P, p₁, hp₁, hp₁q₁⟩ := (specF q₁).mp hq₁
    obtain_dep ⟨hq₂P, p₂, hp₂, hp₂q₂⟩ := (specF q₂).mp hq₂
    obtain_dep ⟨r, hrF, hrp₁, hrp₂⟩ := hF_N.2.2.2 p₁ p₂ hp₁ hp₂
    have hrP := ((specPN r).mp (hF_N.1 r hrF).1).1
    exact ⟨r, (specF r).mpr ⟨hrP, r, hrF, O.refl r hrP⟩,
      O.trans r p₁ q₁ hrP ((specPN p₁).mp (hF_N.1 p₁ hp₁).1).1 hq₁P ((specRN r p₁).mp hrp₁).2.2 hp₁q₁,
      O.trans r p₂ q₂ hrP ((specPN p₂).mp (hF_N.1 p₂ hp₂).1).1 hq₂P ((specRN r p₂).mp hrp₂).2.2 hp₂q₂⟩
  · obtain_dep ⟨E₀, hEN, hDE⟩ := hΨinto.2.2 D hDm
    obtain_dep ⟨q, hqF, hqE⟩ := hMeet_N E₀ hEN
    obtain_dep ⟨_, hEspec⟩ := (hΨ D E₀).mp hDE
    have hqPN := ((hφΨ D E₀).mp hEspec q).mp hqE |>.1
    have hqP := ((specPN q).mp hqPN).1
    exact ⟨q, (specF q).mpr ⟨hqP, q, hqF, O.refl q hqP⟩, ((hφΨ D E₀).mp hEspec q).mp hqE |>.2⟩

end SuccCarrier

end YesMetaZFC.SetTheory.Pmax.Prep
