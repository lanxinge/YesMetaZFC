import YesMetaZFC.SetTheory.Ideal.CCCGenerated
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # CCC 强迫中的正则基数、旧 club 捕获与生成非平稳理想

利用 ω-c.c. 的函数覆盖引理与正则基数共尾度界，在任意内部 ZFC 模型 M 中证明：
1. ω-c.c. 强迫保持 ω 以上的正则基数 κ；
2. 扩张中 κ 的任意 club 都包含某个地模型 club 的规范像；
3. 若地模型与扩张各自构成非平稳理想，则扩张的 NS 恰由地模型 NS 向下生成，且迹不变。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u

private theorem image_limitOrdinal_l {M N : Structure.{u}} (hEM : Extensional M)
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hFN : ∀ X : N.Domain, (∃ x, N.mem x X) →
      ∃ x, N.mem x X ∧ ∀ y, N.mem y X → ¬ N.mem y x) {α : M.Domain}
    (hα : M.IsLimitOrdinal α) : N.IsLimitOrdinal (e α) := by
  have hord := image_ordinal_l e hi he hEM hFN hα.1
  obtain ⟨x₀, hx₀⟩ := hα.2.1
  refine ⟨hord, ⟨e x₀, (image_member_l e hi he).mpr hx₀⟩, fun p hp => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (he α p).mp hp
  obtain_dep ⟨b, hb, hab⟩ := hα.2.2 a ha
  exact ⟨e b, (image_member_l e hi he).mpr hb, (image_member_l e hi he).mpr hab⟩

private theorem countable_subset_bounded_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω κ C : M.Domain} (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ)
    (hCκ : M.MemberSubset C κ)
    (hCω : M.CardinalLessOrEqual (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) C ω) :
    M.IsBoundedSubsetOfOrdinal C κ := by
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  classical
  by_cases hne : ∃ c₀, M.mem c₀ C
  · obtain ⟨c₀, hc₀⟩ := hne
    obtain_dep ⟨inj, hinj⟩ := hCω
    let φ : BinarySchema 3 := {
      code := closedₛ .disj (.conj (.mem .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4)))
        (.conj (.neg (.existsE (.conj (.mem .newest (.bound 3))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 5)))))
          (Formula.extensionalEq .newest (.bound 3))) }
    let ρ : Env M 3 := ((⟨Fin.elim0, fun _ => inj⟩ : Env M 0).push inj).push c₀ |>.push C
    have hφ n c : φ.denote ρ n c ↔
        (M.mem c C ∧ M.PairMember I c n inj) ∨
        ((¬ ∃ c', M.mem c' C ∧ M.PairMember I c' n inj) ∧ c = c₀) := by
      simp only [schema_eval, φ, ρ, Formula.satisfies_disj_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_neg_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push]
    obtain_dep ⟨s, hs, hsread⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
      (source := ω) (target := κ)
      (fun n _ => by
        by_cases hh : ∃ c', M.mem c' C ∧ M.PairMember I c' n inj
        · obtain_dep ⟨c', hc'C, hc'n⟩ := hh
          exact ⟨c', (hφ n c').mpr (Or.inl ⟨hc'C, hc'n⟩)⟩
        · exact ⟨c₀, (hφ n c₀).mpr (Or.inr ⟨hh, rfl⟩)⟩)
      (fun n _ c₁ c₂ h₁ h₂ => by
        rcases (hφ n c₁).mp h₁ with h₁ | h₁ <;> rcases (hφ n c₂).mp h₂ with h₂ | h₂
        · exact hinj.2 c₁ c₂ n h₁.2 h₂.2
        · exact False.elim (h₂.1 ⟨c₁, h₁⟩)
        · exact False.elim (h₁.1 ⟨c₂, h₂⟩)
        · exact h₁.2.trans h₂.2.symm)
      (fun n c _ h => by
        rcases (hφ n c).mp h with h | h
        · exact hCκ c h.1
        · exact h.2 ▸ hCκ c₀ hc₀)
    obtain_dep ⟨ran, hran⟩ := ZF.exists_range_of_setFunction hZF I hs.1 hs.2.1
    obtain_dep ⟨b, hbκ, hb⟩ := (hκ.range_bounded_of_domain_mem hZF I hωκ hs hran).exists_bound
    refine ⟨hκ.isCardinal.1, hCκ, b, hbκ, fun c hcC => hb c ((hran c).mpr ?_)⟩
    obtain_dep ⟨n, hnω, hcn⟩ := hinj.1.2.2 c hcC
    obtain_dep ⟨c', hc'κ, hnc'⟩ := hs.2.2 n hnω
    have hcc' : c' = c := by
      rcases (hφ n c').mp ((hsread n c').mp hnc').2 with h | h
      · exact hinj.2 c' c n h.2 hcn
      · exact False.elim (h.1 ⟨c, hcC, hcn⟩)
    exact ⟨n, hcc' ▸ hnc'⟩
  · obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
    exact ⟨hκ.isCardinal.1, hCκ, o, hκ.isCardinal.1.transitive ω hωκ o hoω,
      fun c hcC => False.elim (hne ⟨c, hcC⟩)⟩

/-- ω-c.c. 强迫保持 ω 以上的正则基数。 -/
theorem ccc_regular_cardinal_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hκ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ) :
    (extension_l M (ZFC.models_zf_l hZFC) B R z U).IsRegularCardinal
      (kpair_interpretation_l (extension_l M (ZFC.models_zf_l hZFC) B R z U)
        (extension_ext_l O (ZFC.models_zf_l hZFC) hU)
        (internal_pair_l O (ZFC.models_zf_l hZFC) hU)) (e κ) := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U
  have hE := preserves_zf_l O hZF hU
  have hEKP := ZF.modelsKP hE
  let I_E := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
  have hInf : M.IsInfiniteCardinal I ω κ :=
    ⟨hκ.isCardinal, ZF.exists_inclusionInjection hZF I (hκ.isCardinal.1.transitive ω hωκ)⟩
  have hCardE := (ccc_infinite_cardinal_l O hZFC hU hω hc hInf hb e hi he hv).1
  have hκLimE := image_limitOrdinal_l hZF.1 e hi he (internal_foundation_l O hZF hU)
    hκ.isLimitOrdinal
  let φId : BinarySchema 0 := { code := closedₛ Formula.extensionalEq (.bound 1) .newest }
  let ρId : Env E 0 := ⟨Fin.elim0, fun _ => e κ⟩
  have hφId x y : φId.denote ρId x y ↔ x = y := by
    simp only [schema_eval, φId, Formula.satisfies_extensionalEq_iff_eq hE.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push]
    rfl
  obtain_dep ⟨idE, hidE, hidRead⟩ := ZF.exists_setFunctionFromTo_of_denote hE I_E φId ρId
    (source := e κ) (target := e κ)
    (fun x hx => ⟨x, (hφId x x).mpr rfl⟩)
    (fun _ _ y₁ y₂ h₁ h₂ => ((hφId _ y₁).mp h₁).symm.trans ((hφId _ y₂).mp h₂))
    (fun x y hx h => ((hφId x y).mp h).symm ▸ hx)
  have hSeqId : E.IsSequenceOfLength I_E idE (e κ) := ⟨hCardE.1, hidE.1, hidE.2.1⟩
  have hidRange : E.IsRangeOf I_E (e κ) idE := fun y =>
    ⟨fun hy => ⟨y, (hidRead y y).mpr ⟨hy, (hφId y y).mpr rfl⟩⟩,
      fun ⟨x, hxy⟩ => by
        obtain_dep ⟨hx, heq⟩ := (hidRead x y).mp hxy
        exact ((hφId x y).mp heq).symm ▸ hx⟩
  have hidUnion : E.IsUnionOf (e κ) (e κ) := fun v =>
    ⟨fun hv => by obtain_dep ⟨w, hw, hvw⟩ := hκLimE.2.2 v hv; exact ⟨w, hw, hvw⟩,
      fun ⟨w, hw, hvw⟩ => hCardE.1.transitive w hw v hvw⟩
  have hCofSelf : E.HasCofinalOrdinalSequence I_E (e κ) (e κ) := by
    refine ⟨idE, hκLimE, ⟨⟨hSeqId, fun idx hidx v hiv =>
      (((hφId idx v).mp ((hidRead idx v).mp hiv).2).symm ▸ hCardE.1.mem hidx)⟩,
      fun l hl r hr hlr vl vr hlv hrv => by
        have el := (hφId l vl).mp ((hidRead l vl).mp hlv).2
        have er := (hφId r vr).mp ((hidRead r vr).mp hrv).2
        exact el ▸ er ▸ hlr⟩,
      ⟨hCardE.1, ⟨hSeqId, fun idx hidx v hiv =>
        (((hφId idx v).mp ((hidRead idx v).mp hiv).2).symm ▸ hCardE.1.mem hidx)⟩,
        e κ, hidRange, hidUnion⟩,
      fun idx hidx v hiv => (((hφId idx v).mp ((hidRead idx v).mp hiv).2).symm ▸ hidx)⟩
  refine ⟨hCardE, hCofSelf, fun lenE hlen => ?_⟩
  obtain_dep ⟨seqE, hseqE⟩ := hlen
  rcases hseqE.2.1.1.1.1.trichotomy hE.1 hCardE.1
      (KP.difference_exists_d hEKP) (KP.intersection_exists_d hEKP lenE (e κ)) with
      hSame | hlt | hgt
  · exact Or.inl (hE.1.eq_of_same_members lenE (e κ) hSame).symm
  · exfalso
    obtain ⟨δ, hδκ, rfl⟩ := (he κ lenE).mp hlt
    have hseqFn : E.IsSetFunctionFromTo I_E seqE (e δ) (e κ) :=
      ⟨hseqE.2.1.1.1.2.1, hseqE.2.1.1.1.2.2, fun i hi => by
        obtain_dep ⟨v, hiv⟩ := (hseqE.2.1.1.1.2.2 i).mp hi
        exact ⟨v, hseqE.2.2.2 i hi v hiv, hiv⟩⟩
    obtain_dep ⟨P, K, hP, hK, hKcov⟩ := ccc_fn_cover_l O hZFC hU hc hb e hi he hv
      (fn0_of_function_l hEKP hseqFn)
    obtain_dep ⟨K_int, hK_int, readK⟩ := fn0_to_interp_l I hZF hK
    have hKSeq : M.IsSequenceOfLength I K_int δ :=
      ⟨hκ.isCardinal.1.mem hδκ, hK_int.1, hK_int.2.1⟩
    obtain_dep ⟨ranK, hranK⟩ := ZF.exists_range_of_setFunction hZF I hK_int.1 hK_int.2.1
    obtain_dep ⟨U_K, hU_K⟩ := KP.exists_union hKP ranK
    have hEachBnd : ∀ i, M.mem i δ → ∀ C, M.PairMember I i C K_int →
        M.IsBoundedSubsetOfOrdinal C κ := fun i hiδ C hiC => by
      have hiC0 := (readK i C).mp hiC
      exact countable_subset_bounded_l hZF hω hωκ hκ
        ((hP C).mp (hK.bound_l hiC0).2) (hKcov i C hiδ hiC0).1
    have hUKBnd := hκ.familyUnion_bounded_of_length_mem hZF I hδκ hKSeq hranK hU_K hEachBnd
    obtain_dep ⟨β, hβκ, hβ⟩ := hUKBnd.exists_bound
    obtain_dep ⟨β₁, hβ₁κ, hββ₁⟩ := hκ.isLimitOrdinal.2.2 β hβκ
    obtain_dep ⟨ranE, hranE, hunionE⟩ := hseqE.2.2.1.2.2
    obtain_dep ⟨v, hvran, hβ₁v⟩ := (hunionE (e β₁)).mp ((image_member_l e hi he).mpr hβ₁κ)
    obtain_dep ⟨i_E, hi_E⟩ := (hranE v).mp hvran
    have hiδE : E.mem i_E (e δ) := hseqFn.input_mem_of_pairMember hi_E
    obtain ⟨i, hiδ, rfl⟩ := (he δ i_E).mp hiδE
    obtain_dep ⟨C, _, hiC⟩ := hK.2.1 i hiδ
    have hi_E0 : Rd_entry_d (e i) v seqE := by
      obtain_dep ⟨p, hp, hpi⟩ := hi_E
      exact ⟨p, hp, hpi⟩
    have hvC := (hKcov i C hiδ hiC).2 v hi_E0
    obtain ⟨v₀, hv₀C, rfl⟩ := (he C v).mp hvC
    have hv₀UK : M.mem v₀ U_K := (hU_K v₀).mpr ⟨C, (hranK C).mpr ⟨i, (readK i C).mpr hiC⟩, hv₀C⟩
    have hβ₁v₀ : M.mem β₁ v₀ := (image_member_l e hi he).mp hβ₁v
    rcases hβ v₀ hv₀UK with rfl | hv₀β
    · have hself : M.mem β₁ β₁ := (hκ.isCardinal.1.mem hβ₁κ).transitive v₀ hββ₁ β₁ hβ₁v₀
      exact (hκ.isCardinal.1.mem hβ₁κ).wellOrder.linear.irrefl β₁ hself hself
    · have hβ₁β : M.mem β₁ β := (hκ.isCardinal.1.mem hβκ).transitive v₀ hv₀β β₁ hβ₁v₀
      have hself : M.mem β₁ β₁ := (hκ.isCardinal.1.mem hβ₁κ).transitive β hββ₁ β₁ hβ₁β
      exact (hκ.isCardinal.1.mem hβ₁κ).wellOrder.linear.irrefl β₁ hself hself
  · exact Or.inr hgt

/-- ω-c.c. 强迫下，扩张中正则基数 κ 的任意新 club 都包含某个旧 club 的规范像。 -/
theorem ccc_club_ground_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b : M.Domain}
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
    {C_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hCE : Oc_club_d (e κ) C_E) :
    ∃ C₀, Oc_club_d κ C₀ ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U).MemberSubset (e C₀) C_E := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U
  have hE := preserves_zf_l O hZF hU
  have hEKP := ZF.modelsKP hE
  have hκE := ccc_regular_cardinal_l O hZFC hU hω hωκ hc hb e hi he hv hκ
  have hωE := image_omega_l (hEN := hE.1) e hi he hZF (internal_foundation_l O hZF hU) hω
    (fun T => KP.difference_exists_d hEKP T (e ω))
  have hωκE : E.mem (e ω) (e κ) := (image_member_l e hi he).mpr hωκ
  let φC : BinarySchema 1 := { code := closedₛ .conj (.mem .newest (.bound 2)) (.mem (.bound 1) .newest) }
  let ρC : Env E 1 := (⟨Fin.elim0, fun _ => C_E⟩ : Env E 0).push C_E
  have hφC α β : φC.denote ρC α β ↔ E.mem β C_E ∧ E.mem α β := by
    simp only [schema_eval, φC, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨f_E, hf_E, readf⟩ := zf_least_in_ordinal_l hE φC ρC hκE.isCardinal.1 (fun α hα => by
    obtain_dep ⟨β, hβ, hαβ⟩ := hCE.2 α hα
    exact ⟨β, hCE.1.1 β hβ, (hφC α β).mpr ⟨hβ, hαβ⟩⟩)
  obtain_dep ⟨P, K, hP, hK, hKcov⟩ := ccc_fn_cover_l O hZFC hU hc hb e hi he hv hf_E
  let φg : BinarySchema 1 := {
    code := closedₛ .conj (.mem (.bound 1) .newest) (.existsE (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.forallMem .newest (.disj (Formula.extensionalEq .newest (.bound 2))
        (.mem .newest (.bound 2)))))) }
  let ρg : Env M 1 := (⟨Fin.elim0, fun _ => K⟩ : Env M 0).push K
  have hφg α γ : φg.denote ρg α γ ↔
      M.mem α γ ∧ ∃ C, Rd_entry_d α C K ∧ ∀ ξ, M.mem ξ C → ξ = γ ∨ M.mem ξ γ := by
    simp only [schema_eval, φg, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨g, hg, readg⟩ := zf_least_in_ordinal_l hZF φg ρg hκ.isCardinal.1 (fun α hα => by
    obtain_dep ⟨C, _, hαC⟩ := hK.2.1 α hα
    have hCκ := (hP C).mp (hK.bound_l hαC).2
    obtain_dep ⟨β, hβκ, hβ⟩ := (countable_subset_bounded_l hZF hω hωκ hκ hCκ
      (hKcov α C hα hαC).1).exists_bound
    have hmax : ∃ m, M.mem m κ ∧ (α = m ∨ M.mem α m) ∧ (β = m ∨ M.mem β m) := by
      rcases (hκ.isCardinal.1.mem hα).trichotomy hZF.1 (hκ.isCardinal.1.mem hβκ)
          (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP α β) with
          he | hlt | hgt
      · have heq := hZF.1.eq_of_same_members α β he
        exact ⟨β, hβκ, Or.inl heq, Or.inl rfl⟩
      · exact ⟨β, hβκ, Or.inr hlt, Or.inl rfl⟩
      · exact ⟨α, hα, Or.inl rfl, Or.inr hgt⟩
    obtain_dep ⟨m, hmκ, ham, hbm⟩ := hmax
    obtain_dep ⟨γ, hγκ, hmγ⟩ := hκ.isLimitOrdinal.2.2 m hmκ
    have hαγ : M.mem α γ := by
      rcases ham with rfl | ham
      · exact hmγ
      · exact (hκ.isCardinal.1.mem hγκ).transitive m hmγ α ham
    have hβγ : M.mem β γ := by
      rcases hbm with rfl | hbm
      · exact hmγ
      · exact (hκ.isCardinal.1.mem hγκ).transitive m hmγ β hbm
    refine ⟨γ, hγκ, (hφg α γ).mpr ⟨hαγ, C, hαC, fun ξ hξC => Or.inr ?_⟩⟩
    rcases hβ ξ hξC with rfl | hξβ
    · exact hβγ
    · exact (hκ.isCardinal.1.mem hγκ).transitive β hβγ ξ hξβ)
  obtain_dep ⟨C₀, hC₀, specC₀⟩ := oc_fn_club_l I hZF hω hωκ hκ hg
  refine ⟨C₀, hC₀, fun y hy => ?_⟩
  obtain ⟨δ, hδC₀, rfl⟩ := (he C₀ y).mp hy
  obtain_dep ⟨hδκ, hδLim, hδClosed⟩ := (specC₀ δ).mp hδC₀
  have hstep : ∀ ξE, E.mem ξE (e δ) →
      ∃ βE, E.mem βE (e δ) ∧ E.mem ξE βE ∧ E.mem βE C_E := fun ξE hξE => by
    obtain ⟨α, hαδ, rfl⟩ := (he δ ξE).mp hξE
    have hακ := hκ.isCardinal.1.transitive δ hδκ α hαδ
    obtain_dep ⟨βE, hβEκ, hαβE⟩ := hf_E.2.1 (e α) ((image_member_l e hi he).mpr hακ)
    have ⟨hβCE, hαβlt⟩ := (hφC (e α) βE).mp (readf (e α) βE hαβE).2.2
    obtain_dep ⟨C, _, hαC⟩ := hK.2.1 α hακ
    obtain ⟨β, hβC, rfl⟩ := (he C βE).mp ((hKcov α C hακ hαC).2 βE hαβE)
    obtain_dep ⟨γ, _, hαγ⟩ := hg.2.1 α hακ
    have ⟨_, C', hαC', hC'γ⟩ := (hφg α γ).mp (readg α γ hαγ).2.2
    have hCC' : C = C' := hK.2.2 α hακ C (hK.bound_l hαC).2 C' (hK.bound_l hαC').2 hαC hαC'
    have hγδ : M.mem γ δ := hδClosed α γ hαδ hαγ
    have hβδ : M.mem β δ := by
      rcases hC'γ β (hCC' ▸ hβC) with rfl | hβγ
      · exact hγδ
      · exact hδLim.1.transitive γ hγδ β hβγ
    exact ⟨e β, (image_member_l e hi he).mpr hβδ, hαβlt, hβCE⟩
  refine hCE.1.2 (e δ) ((image_member_l e hi he).mpr hδκ) ⟨?_, hstep⟩
  obtain ⟨x₀, hx₀⟩ := hδLim.2.1
  obtain_dep ⟨βE, hβδ, _, hβCE⟩ := hstep (e x₀) ((image_member_l e hi he).mpr hx₀)
  exact ⟨βE, hβδ, hβCE⟩

/-- ω-c.c. 下，旧正则基数上的 club 镜像在扩张中仍是 club。 -/
private theorem oc_club_image_l {M : Structure.{u}} {B R z : M.Domain}
    {hZF : M.Models ZF} {U : M.Domain → Prop}
    (e : M.Domain → (extension_l M hZF B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    {κ C : M.Domain} (hC : Oc_club_d κ C) :
    Oc_club_d (e κ) (e C) := by
  refine ⟨⟨fun y hy => ?_, fun y hy hacc => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨δ, hδC, rfl⟩ := (he C y).mp hy
    exact (image_member_l e hi he).mpr (hC.1.1 δ hδC)
  · obtain ⟨δ, hδκ, rfl⟩ := (he κ y).mp hy
    have haccM : Oc_acc_d C δ := ⟨by
        obtain_dep ⟨ξ, hξδ, hξC⟩ := hacc.1
        obtain ⟨α, hαδ, rfl⟩ := (he δ ξ).mp hξδ
        exact ⟨α, hαδ, (image_member_l e hi he).mp hξC⟩,
      fun α hαδ => by
        obtain_dep ⟨w, hwδ, hαw, hwC⟩ := hacc.2 (e α) ((image_member_l e hi he).mpr hαδ)
        obtain ⟨γ, hγδ, rfl⟩ := (he δ w).mp hwδ
        exact ⟨γ, hγδ, (image_member_l e hi he).mp hαw, (image_member_l e hi he).mp hwC⟩⟩
    exact (image_member_l e hi he).mpr (hC.1.2 δ hδκ haccM)
  · obtain ⟨α, hακ, rfl⟩ := (he κ y).mp hy
    obtain_dep ⟨δ, hδC, hαδ⟩ := hC.2 α hακ
    exact ⟨e δ, (image_member_l e hi he).mpr hδC, (image_member_l e hi he).mpr hαδ⟩

/-- ω-c.c. 强迫下，扩张的 NS_κ 恰好由地模型的 NS_κ 向下生成，且旧集迹不变。 -/
theorem ccc_ns_generated_l {M : Structure.{u}} {B R z : M.Domain}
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
    (hNSM : Ns_ideal_d κ NS_M)
    {NS_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hNSE : Ns_ideal_d (e κ) NS_E) :
    Id_gen_d e κ NS_M NS_E ∧
      ∀ A, M.mem A NS_M ↔
        (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem (e A) NS_E := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  have hGen : Id_gen_d e κ NS_M NS_E := by
    intro A
    constructor
    · intro hA
      obtain_dep ⟨hAκ, C_E, hCE, hav⟩ := (hNSE A).mp hA
      obtain_dep ⟨C₀, hC₀, hC₀E⟩ := ccc_club_ground_l O hZFC hU hω hωκ hc hb e hi he hv hκ hCE
      obtain ⟨B₀, hB₀⟩ := KP.difference_exists_d hKP C₀ κ
      refine ⟨hAκ, B₀, (hNSM B₀).mpr ⟨fun x hx => ((hB₀ x).mp hx).1, C₀, hC₀,
        fun x hxB hxC => ((hB₀ x).mp hxB).2 hxC⟩, fun y hy => ?_⟩
      obtain ⟨x, hxκ, rfl⟩ := (he κ y).mp (hAκ y hy)
      refine (image_member_l e hi he).mpr ((hB₀ x).mpr ⟨hxκ, fun hxC₀ => ?_⟩)
      exact hav (e x) hy (hC₀E (e x) ((image_member_l e hi he).mpr hxC₀))
    · rintro ⟨hAκ, B, hBM, hAB⟩
      obtain_dep ⟨_, C₀, hC₀, hav⟩ := (hNSM B).mp hBM
      refine (hNSE A).mpr ⟨hAκ, e C₀, oc_club_image_l e hi he hC₀,
        fun y hy hyC₀ => ?_⟩
      obtain ⟨x, hxB, rfl⟩ := (he B y).mp (hAB y hy)
      exact hav x hxB ((image_member_l e hi he).mp hyC₀)
  refine ⟨hGen, fun A => ⟨fun hA => (hGen (e A)).mpr ⟨fun y hy => ?_, A, hA, fun _ h => h⟩, ?_⟩⟩
  · obtain ⟨x, hxA, rfl⟩ := (he A y).mp hy
    exact (image_member_l e hi he).mpr (((hNSM A).mp hA).1 x hxA)
  · intro hA
    obtain_dep ⟨hAκE, B, hBM, hAB⟩ := (hGen (e A)).mp hA
    obtain_dep ⟨hBκ, C₀, hC₀, hav⟩ := (hNSM B).mp hBM
    exact (hNSM A).mpr ⟨fun x hxA => (image_member_l e hi he).mp (hAκE (e x) ((image_member_l e hi he).mpr hxA)),
      C₀, hC₀, fun x hxA => hav x ((image_member_l e hi he).mp (hAB (e x) ((image_member_l e hi he).mpr hxA)))⟩

end YesMetaZFC.SetTheory.Ideal
