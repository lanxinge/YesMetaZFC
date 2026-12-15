import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.CountableDirected
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # ω₁ 上的连续可数初等闭滤与迹 club

在 ZF 中先证明任意可数闭无界集族可加细到包含固定可数集，随后在 ZFC 中对
κ = ω₁ = h(ω) 与含 ω ∪ κ 的可数子集 club K，以超限递归构造连续增大列 F : κ → K
及 κ-club C₀，使每个 δ ∈ C₀ 均为极限序数且 F(δ) ∩ κ = δ。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 纯 ZF 中将可数子集 club 限制到包含给定可数子集 A 的上段。 -/
theoremₛ cc_club_above_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω X K A : M.Domain} (hω : M.IsOmega ω)
    (hK : Cc_club_d I ω X K) (hAX : M.MemberSubset A X) (hAc : M.CardinalLessOrEqual I A ω) :
    ∃ K', Cc_club_d I ω X K' ∧ ∀ N, M.mem N K' ↔ M.mem N K ∧ M.MemberSubset A N := by
  letₛ K' := ⟪N ∈ K | A ⊆ N⟫ with spec
  refine ⟨K', ⟨fun N hN => hK.members N ((spec N).mp hN).1, ?_, ?_⟩, spec⟩
  · intro B hBX hBc
    letₛ U := ⟪A ∪ B⟫
    have hUX : M.MemberSubset U X := fun x hx => ((hU x).mp hx).elim (hAX x) (hBX x)
    have hUc := ZF.countable_union_two_l I hZF hω hAc hBc hU
    obtain_dep ⟨N, hNK, hUN⟩ := hK.unbounded U hUX hUc
    exact ⟨N, (spec N).mpr ⟨hNK, fun x hx => hUN x ((hU x).mpr (Or.inl hx))⟩,
      fun x hx => hUN x ((hU x).mpr (Or.inr hx))⟩
  · intro S U hS hc hU
    obtain_dep ⟨_, _, hKch⟩ := hK
    obtain_dep ⟨z, _, hzω⟩ := hω.1.1
    obtain_dep ⟨B, hBK', hzB⟩ := hS.2.2 z hzω
    refine (spec U).mpr ⟨hKch S U ⟨hS.1, hS.2.1, fun n hn =>
        let ⟨A₀, hAK', hnA₀⟩ := hS.2.2 n hn; ⟨A₀, ((spec A₀).mp hAK').1, hnA₀⟩⟩ hc hU,
      fun x hx => (hU x).mpr ⟨z, B, hzB, ((spec B).mp hBK').2 x hx⟩⟩

section ZFC

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Trace_is_w_d / trace_is_w_m[𝒞] (X f W) in M using I :=
  ⟪∀ x, x ∈ W ↔ x ∈ X ∧ ((∃ i M', Formula.satisfies_orderedPairMem_iff(i, M', f) ∧ x ∈ M') ∨
    ∃ M', Formula.satisfies_orderedPairMem_iff(x, M', f))⟫

private set_predicate Trace_step_d / trace_step_m[𝒞] (X K Sel N₀ f N) in M using I :=
  ⟪∃ W, Trace_is_w_d(X, f, W) ∧
    ((W ∈ K ∧ Formula.satisfies_extensionalEq_iff_eq(N, W)) ∨ (¬ W ∈ K ∧
      ∃ T, (∀ M', M' ∈ T ↔ M' ∈ K ∧ W ⊆ M') ∧
        ((N ∈ T ∧ Formula.satisfies_orderedPairMem_iff(T, N, Sel)) ∨
          ((∀ Y, ¬ Y ∈ T) ∧ Formula.satisfies_extensionalEq_iff_eq(N, N₀)))))⟫

private set_predicate Trace_bound_d / trace_bound_m[𝒞] (κ F α γ) in M using I :=
  ⟪∃ N, Formula.satisfies_orderedPairMem_iff(α, N, F) ∧ ∀ ξ ∈ N, ξ ∈ κ → ξ ∈ γ⟫

end

/-- 在 ZFC 中沿 Hartogs 基数 κ = ω₁ 构造连续可数初等闭列并提取 κ-club 迹。 -/
theoremₛ cc_trace_club_l .. (I)
    (hZFC : M.Models ZFC) {ω κ X K} (hω)
    (hκ : M.IsHartogsNumber I κ ω) (hκX : M.MemberSubset κ X)
    (hK) :
    ∃ F C₀, M.IsSetFunctionFromTo I F κ K ∧ Oc_club_d κ C₀ ∧
      (∀ δ, M.mem δ C₀ → M.IsLimitOrdinal δ) ∧
      ∀ δ N, M.mem δ C₀ → M.PairMember I δ N F → ∀ α, M.mem α κ → (M.mem α N ↔ M.mem α δ) := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  letₛ o := ⟪∅[M]⟫
  obtain_dep ⟨N₀, hN₀K, _⟩ := hK.unbounded o (fun x hx => False.elim (ho x hx))
    (ZF.exists_inclusionInjection hZF I fun x hx => False.elim (ho x hx))
  obtain_dep ⟨Sel, hSel⟩ := ZFC.selector_l hZFC I K
  let φS : BinarySchema 4 := {
    code := closedₛ trace_step_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 4 := (((⟨Fin.elim0, fun _ => X⟩ : Env M 0).push X).push K).push Sel |>.push N₀
  have hsat f N : φS.denote ρ f N ↔ Trace_step_d I X K Sel N₀ f N := readₛ trace_step_sat_l I hZF.1 ..
  have hop : M.IsClassFunctionOnTransfiniteSequences I (φS.denote ρ) := by
    intro f _
    letₛ W := ⟪x ∈ X | ((∃ i M', ⟨i, M'⟩[_] ∈ f ∧ x ∈ M') ∨ ∃ M', ⟨x, M'⟩[_] ∈ f)⟫ using I with specW
    have uniqW {V} (hV : Trace_is_w_d I X f V) : V = W :=
      hZF.1.eq_of_same_members V W fun x => (hV x).trans (specW x).symm
    by_cases hWK : M.mem W K
    · refine ⟨W, (hsat f W).mpr ⟨W, specW, Or.inl ⟨hWK, rfl⟩⟩, fun N hN => ?_⟩
      obtain_dep ⟨V, hV, hcases⟩ := (hsat f N).mp hN
      have := uniqW hV; subst V
      exact hcases.elim And.right (fun k => False.elim (k.1 hWK))
    · letₛ T := ⟪M' ∈ K | W ⊆ M'⟫ with specT
      have uniqT {S} (hS : ∀ M', M.mem M' S ↔ M.mem M' K ∧ M.MemberSubset W M') : S = T :=
        hZF.1.eq_of_same_members S T fun M' => (hS M').trans (specT M').symm
      by_cases hTn : ∃ M', M.mem M' T
      · obtain_dep ⟨N, hNT, hSelN, huniqN⟩ := hSel T (fun M' hM' => ((specT M').mp hM').1) hTn
        refine ⟨N, (hsat f N).mpr ⟨W, specW, Or.inr ⟨hWK, T, specT, Or.inl ⟨hNT, hSelN⟩⟩⟩,
          fun Y hY => ?_⟩
        obtain_dep ⟨V, hV, hcases⟩ := (hsat f Y).mp hY
        have := uniqW hV; subst V
        rcases hcases with ⟨h, _⟩ | ⟨_, S, hS, hSc⟩
        · exact False.elim (hWK h)
        · have := uniqT hS; subst S
          exact hSc.elim (fun k => huniqN Y k.1 k.2) (fun k => False.elim (k.1 N hNT))
      · refine ⟨N₀, (hsat f N₀).mpr ⟨W, specW, Or.inr ⟨hWK, T, specT,
            Or.inr ⟨fun M' hM' => hTn ⟨M', hM'⟩, rfl⟩⟩⟩, fun Y hY => ?_⟩
        obtain_dep ⟨V, hV, hcases⟩ := (hsat f Y).mp hY
        have := uniqW hV; subst V
        rcases hcases with ⟨h, _⟩ | ⟨_, S, hS, hSc⟩
        · exact False.elim (hWK h)
        · have := uniqT hS; subst S
          exact hSc.elim (fun k => False.elim (hTn ⟨Y, k.1⟩)) And.right
  obtain_dep ⟨F, hF⟩ := ZF.recursiveSequence_exists hZF I ρ φS hop hκ.1
  have hGood : ∀ β, M.mem β κ → ∃ N, M.PairMember I β N F ∧ M.mem N K ∧
      ∀ x, M.mem x X → ((∃ α M', M.mem α β ∧ M.PairMember I α M' F ∧ M.mem x M') ∨ M.mem x β) →
        M.mem x N := by
    letₛ Bad := ⟪β ∈ κ |
      ¬ ∃ N, ⟨β, N⟩[_] ∈ F ∧ N ∈ K ∧ ∀ x ∈ X, ((∃ α M', α ∈ β ∧
        ⟨α, M'⟩[_] ∈ F ∧ x ∈ M') ∨ x ∈ β) → x ∈ N⟫ using I with specBad
    by_cases hne : ∃ β, M.mem β Bad
    · obtain_dep ⟨β₀, hβ₀Bad, hmin⟩ := hκ.1.least_eq_l hZF.1 (fun β hβ => ((specBad β).mp hβ).1) hne
      obtain ⟨hβ₀κ, hnβ₀⟩ := (specBad β₀).mp hβ₀Bad
      have hih : ∀ α, M.mem α β₀ → ∃ M', M.PairMember I α M' F ∧ M.mem M' K := fun α hα => by
        refine Classical.byContradiction fun hno => ?_
        have hαBad : M.mem α Bad := (specBad α).mpr
          ⟨hκ.1.transitive β₀ hβ₀κ α hα, fun ⟨M', hM', hM'K, _⟩ => hno ⟨M', hM', hM'K⟩⟩
        exact (hmin α hαBad).elim (fun he => KP.mem_irrefl_d hKP α (he ▸ hα))
          (fun hβα => KP.mem_irrefl_d hKP β₀ ((hκ.1.mem hβ₀κ).transitive α hα β₀ hβα))
      obtain_dep ⟨N, hβ₀N⟩ := (hF.1.2.2 β₀).mp hβ₀κ
      obtain_dep ⟨f, hf, hstep⟩ := hF.2 β₀ hβ₀κ N hβ₀N
      obtain_dep ⟨W, specW, hWcases⟩ := (hsat f N).mp hstep
      have hf_fn : M.IsSetFunction I f :=
        ⟨hf.1, fun x y z hxy hxz => hF.1.2.1.2 x y z ((hf.2 x y).mp hxy).2 ((hf.2 x z).mp hxz).2⟩
      have hf_dom : M.IsDomainOf I β₀ f := fun x =>
        ⟨fun hx => let ⟨y, hy⟩ := (hF.1.2.2 x).mp (hκ.1.transitive β₀ hβ₀κ x hx)
                   ⟨y, (hf.2 x y).mpr ⟨hx, hy⟩⟩,
         fun ⟨y, hy⟩ => ((hf.2 x y).mp hy).1⟩
      letₛ U₀ := ⟪⋃(ranₛ(f) as A)⟫
      have hAK : M.MemberSubset A K := fun M' hM' => by
        obtain_dep ⟨α, hαf⟩ := (hA M').mp hM'
        obtain ⟨hαβ₀, hαF⟩ := (hf.2 α M').mp hαf
        obtain_dep ⟨M₀, hαM₀, hM₀K⟩ := hih α hαβ₀
        exact (hF.1.2.1.2 α M' M₀ hαF hαM₀).symm ▸ hM₀K
      have hfSub : M.IsSetFunctionFromTo I f β₀ A := ⟨hf_fn, hf_dom, fun α hα => by
        obtain_dep ⟨M', hM'⟩ := (hf_dom α).mp hα
        exact ⟨M', (hA M').mpr ⟨α, hM'⟩, hM'⟩⟩
      obtain_dep ⟨gA, hgA⟩ := ZFC.surjection_bound_l I hZFC hfSub (fun M' hM' => by
        obtain_dep ⟨α, hαM'⟩ := (hA M').mp hM'
        exact ⟨α, ((hf.2 α M').mp hαM').1, hαM'⟩)
      obtain_dep ⟨gβ₀, hgβ₀⟩ := (hκ.2 β₀ (hκ.1.mem hβ₀κ)).mp hβ₀κ
      have hAc : M.CardinalLessOrEqual I A ω := by balance [ZF.exists_compositionInjection]
      have hU₀c : M.CardinalLessOrEqual I U₀ ω := ZFC.countable_union_l I hZFC hω hAc hU₀
        (fun M' hM' => (hK.members M' (hAK M' hM')).2)
      have hWUnion : ∀ x, M.mem x W ↔ M.mem x U₀ ∨ M.mem x β₀ := by
        intro x
        refine (specW x).trans ⟨fun ⟨_, h⟩ => h.elim
          (fun ⟨i, M', hiM', hxM'⟩ => Or.inl ((hU₀ x).mpr ⟨M', (hA M').mpr ⟨i, hiM'⟩, hxM'⟩))
          (fun ⟨M', hxM'⟩ => Or.inr ((hf.2 x M').mp hxM').1), fun h => ?_⟩
        rcases h with hxU₀ | hxβ₀
        · obtain_dep ⟨M', hM'A, hxM'⟩ := (hU₀ x).mp hxU₀
          obtain_dep ⟨i, hiM'⟩ := (hA M').mp hM'A
          exact ⟨(hK.members M' (hAK M' hM'A)).1 x hxM', Or.inl ⟨i, M', hiM', hxM'⟩⟩
        · obtain_dep ⟨M', hxM'⟩ := (hf_dom x).mp hxβ₀
          exact ⟨by balance [hκX, hκ.1.transitive] , Or.inr ⟨M', hxM'⟩⟩
      have hWc := ZF.countable_union_two_l I hZF hω hU₀c ((hκ.2 β₀ (hκ.1.mem hβ₀κ)).mp hβ₀κ) hWUnion
      obtain_dep ⟨Mub, hMubK, hWMub⟩ := hK.unbounded W (fun x hx => ((specW x).mp hx).1) hWc
      have hNK : M.mem N K ∧ M.MemberSubset W N := by
        rcases hWcases with ⟨hWK, rfl⟩ | ⟨_, T, hT, hTcases⟩
        · exact ⟨hWK, fun _ h => h⟩
        · have hMubT : M.mem Mub T := (hT Mub).mpr ⟨hMubK, hWMub⟩
          rcases hTcases with ⟨hNT, _⟩ | ⟨hempty, _⟩
          · exact ((hT N).mp hNT)
          · exact False.elim (hempty Mub hMubT)
      refine False.elim (hnβ₀ ⟨N, hβ₀N, hNK.1, fun x hxX hmem => hNK.2 x ((specW x).mpr ⟨hxX, ?_⟩)⟩)
      rcases hmem with ⟨α, M', hαβ₀, hαM', hxM'⟩ | hxβ₀
      · exact Or.inl ⟨α, M', (hf.2 α M').mpr ⟨hαβ₀, hαM'⟩, hxM'⟩
      · obtain_dep ⟨M', hxM'⟩ := (hf_dom x).mp hxβ₀
        exact Or.inr ⟨M', hxM'⟩
    · exact fun β hβκ => Classical.byContradiction fun hno => hne ⟨β, (specBad β).mpr ⟨hβκ, hno⟩⟩
  have hFκK : M.IsSetFunctionFromTo I F κ K := ⟨hF.1.2.1, hF.1.2.2, fun β hβ =>
    let ⟨N, hβN, hNK, _⟩ := hGood β hβ; ⟨N, hNK, hβN⟩⟩
  have hLimEq : ∀ δ N, M.mem δ κ → M.IsLimitOrdinal δ → M.PairMember I δ N F →
      ∀ x, M.mem x N ↔ ∃ α M', M.mem α δ ∧ M.PairMember I α M' F ∧ M.mem x M' := by
    intro δ N hδκ hδLim hδN x
    obtain_dep ⟨f, hf, hstep⟩ := hF.2 δ hδκ N hδN
    obtain_dep ⟨W, specW, hWcases⟩ := (hsat f N).mp hstep
    have hWU : ∀ y, M.mem y W ↔ M.mem y X ∧ ∃ α M', M.mem α δ ∧ M.PairMember I α M' F ∧ M.mem y M' := by
      intro y
      refine (specW y).trans (and_congr_right fun hyX => ⟨fun h => h.elim
        (fun ⟨α, M', hαM', hyM'⟩ => let k := (hf.2 α M').mp hαM'; ⟨α, M', k.1, k.2, hyM'⟩)
        (fun ⟨M', hyM'⟩ => by
          have hyδ := ((hf.2 y M').mp hyM').1
          obtain_dep ⟨β, hβδ, hyβ⟩ := hδLim.2.2 y hyδ
          obtain_dep ⟨M'', hβM'', _, hsub⟩ := hGood β (hκ.1.transitive δ hδκ β hβδ)
          exact ⟨β, M'', hβδ, hβM'', hsub y hyX (Or.inr hyβ)⟩),
        fun ⟨α, M', hαδ, hαM', hyM'⟩ => Or.inl ⟨α, M', (hf.2 α M').mpr ⟨hαδ, hαM'⟩, hyM'⟩⟩)
    have hf_fn : M.IsSetFunction I f :=
      ⟨hf.1, fun a b c hab hac => hF.1.2.1.2 a b c ((hf.2 a b).mp hab).2 ((hf.2 a c).mp hac).2⟩
    have hf_dom : M.IsDomainOf I δ f := fun α =>
      ⟨fun hα => let ⟨M', _, hαM'⟩ := hFκK.2.2 α (hκ.1.transitive δ hδκ α hα)
                 ⟨M', (hf.2 α M').mpr ⟨hα, hαM'⟩⟩,
       fun ⟨M', hM'⟩ => ((hf.2 α M').mp hM').1⟩
    letₛ A := ⟪ranₛ(f)⟫
    have hAK : M.MemberSubset A K := fun M' hM' => by
      obtain_dep ⟨α, hαM'⟩ := (hA M').mp hM'
      obtain_dep ⟨M₀, hM₀K, hαM₀⟩ := hFκK.2.2 α (hκ.1.transitive δ hδκ α ((hf.2 α M').mp hαM').1)
      exact (hF.1.2.1.2 α M' M₀ ((hf.2 α M').mp hαM').2 hαM₀).symm ▸ hM₀K
    have hfSub : M.IsSetFunctionFromTo I f δ A := ⟨hf_fn, hf_dom, fun α hα => by
      obtain_dep ⟨M', hM'⟩ := (hf_dom α).mp hα
      exact ⟨M', (hA M').mpr ⟨α, hM'⟩, hM'⟩⟩
    obtain_dep ⟨gA, hgA⟩ := ZFC.surjection_bound_l I hZFC hfSub (fun M' hM' => by
      obtain_dep ⟨α, hαM'⟩ := (hA M').mp hM'
      exact ⟨α, ((hf.2 α M').mp hαM').1, hαM'⟩)
    obtain_dep ⟨gδ, hgδ⟩ := (hκ.2 δ (hκ.1.mem hδκ)).mp hδκ
    have hAc : M.CardinalLessOrEqual I A ω := by balance [ZF.exists_compositionInjection]
    obtain_dep ⟨α₀, hα₀⟩ := hδLim.2.1
    obtain_dep ⟨M₀, hα₀M₀⟩ := (hf_dom α₀).mp hα₀
    have hAne : ∃ M', M.mem M' A := ⟨M₀, (hA M₀).mpr ⟨α₀, hα₀M₀⟩⟩
    have hAdir : ∀ M₁ M₂, M.mem M₁ A → M.mem M₂ A →
        ∃ M₃, M.mem M₃ A ∧ M.MemberSubset M₁ M₃ ∧ M.MemberSubset M₂ M₃ := by
      intro M₁ M₂ hM₁ hM₂
      obtain_dep ⟨α₁, hα₁M₁⟩ := (hA M₁).mp hM₁
      obtain_dep ⟨α₂, hα₂M₂⟩ := (hA M₂).mp hM₂
      have hα₁δ := ((hf.2 α₁ M₁).mp hα₁M₁).1
      have hα₂δ := ((hf.2 α₂ M₂).mp hα₂M₂).1
      rcases hδLim.1.compare_eq_l hZF.1 hα₁δ hα₂δ with rfl | h₁₂ | h₂₁
      · have hMeq := hF.1.2.1.2 α₁ M₁ M₂ ((hf.2 α₁ M₁).mp hα₁M₁).2 ((hf.2 α₁ M₂).mp hα₂M₂).2
        subst M₂
        exact ⟨M₁, hM₁, fun _ h => h, fun _ h => h⟩
      · obtain_dep ⟨M₂', hα₂M₂', _, hsub⟩ := hGood α₂ (hκ.1.transitive δ hδκ α₂ hα₂δ)
        have hMeq := hF.1.2.1.2 α₂ M₂ M₂' ((hf.2 α₂ M₂).mp hα₂M₂).2 hα₂M₂'
        refine ⟨M₂, hM₂, fun y hy => ?_, fun _ h => h⟩
        have hyX := (hK.members M₁ (hAK M₁ hM₁)).1 y hy
        exact hMeq ▸ hsub y hyX (Or.inl ⟨α₁, M₁, h₁₂, ((hf.2 α₁ M₁).mp hα₁M₁).2, hy⟩)
      · obtain_dep ⟨M₁', hα₁M₁', _, hsub⟩ := hGood α₁ (hκ.1.transitive δ hδκ α₁ hα₁δ)
        have hMeq := hF.1.2.1.2 α₁ M₁ M₁' ((hf.2 α₁ M₁).mp hα₁M₁).2 hα₁M₁'
        refine ⟨M₁, hM₁, fun _ h => h, fun y hy => ?_⟩
        have hyX := (hK.members M₂ (hAK M₂ hM₂)).1 y hy
        exact hMeq ▸ hsub y hyX (Or.inl ⟨α₂, M₂, h₂₁, ((hf.2 α₂ M₂).mp hα₂M₂).2, hy⟩)
    have hWUn : M.IsUnionOf W A := fun y => ⟨fun hy => by
      obtain_dep ⟨_, α, M', hαδ, hαM', hyM'⟩ := (hWU y).mp hy
      exact ⟨M', (hA M').mpr ⟨α, (hf.2 α M').mpr ⟨hαδ, hαM'⟩⟩, hyM'⟩,
      fun ⟨M', hM'A, hyM'⟩ => by
      obtain_dep ⟨α, hαM'⟩ := (hA M').mp hM'A
      obtain ⟨hαδ, hαM'F⟩ := (hf.2 α M').mp hαM'
      exact (hWU y).mpr ⟨(hK.members M' (hAK M' hM'A)).1 y hyM', α, M', hαδ, hαM'F, hyM'⟩⟩
    have hWK : M.mem W K := by balance [ZFC.cc_club_directed_l]
    have hNW : N = W := hWcases.elim And.right (fun k => False.elim (k.1 hWK))
    refine ⟨fun hxN => ?_, fun ⟨α, M', hαδ, hαM', hxM'⟩ => ?_⟩
    · exact ((hWU x).mp (hNW ▸ hxN)).2
    · have hxX := (hK.members M' (hFκK.output_mem_of_pairMember hαM')).1 x hxM'
      exact hNW ▸ (hWU x).mpr ⟨hxX, α, M', hαδ, hαM', hxM'⟩
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr
    (ZF.exists_inclusionInjection hZF I fun _ h => h)
  have hωInf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I hZF hω, ZF.exists_inclusionInjection hZF I fun _ h => h⟩
  have hκReg : M.IsRegularCardinal I κ := by balance [ZFC.hartogs_regular_l]
  let φB : BinarySchema 2 := {
    code := closedₛ trace_bound_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρB : Env M 2 := ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ).push F
  have hφB α γ : φB.denote ρB α γ ↔ Trace_bound_d I κ F α γ := readₛ trace_bound_sat_l I ..
  obtain_dep ⟨G, hG, readG⟩ := zf_least_in_ordinal_l hZF φB ρB hκ.1 (fun α hακ => by
    obtain_dep ⟨N, hNK, hαN⟩ := hFκK.2.2 α hακ
    letₛ B := ⟪ξ ∈ N | ξ ∈ κ⟫ with specB
    letₛ gB := ⟪B ↪ N⟫ using I via (fun ξ hξ => ((specB ξ).mp hξ).1)
    obtain_dep ⟨gN, hgN⟩ := (hK.members N hNK).2
    have hBc : M.CardinalLessOrEqual I B ω := by balance [ZF.exists_compositionInjection]
    obtain_dep ⟨b, hbκ, hb⟩ := (ZF.small_subset_bounded_l I hZF hκReg
      (fun ξ hξ => ((specB ξ).mp hξ).2) hωκ hBc).exists_bound
    obtain_dep ⟨γ, hγκ, hbγ⟩ := hκReg.isLimitOrdinal.2.2 b hbκ
    exact ⟨γ, hγκ, (hφB α γ).mpr ⟨N, hαN, fun ξ hξN hξκ =>
      (hb ξ ((specB ξ).mpr ⟨hξN, hξκ⟩)).elim (fun heq => heq ▸ hbγ)
        (fun hξb => (hκ.1.mem hγκ).transitive b hbγ ξ hξb)⟩⟩)
  obtain_dep ⟨C₀, hC₀, specC₀⟩ := oc_fn_club_l I hZF hω hωκ hκReg hG
  refine_pack ⟨F, C₀, hFκK, hC₀, fun δ hδ => ((specC₀ δ).mp hδ).2.1, fun δ N hδ hδN α hακ => ?_⟩
  obtain_dep ⟨hδκ, hδLim, hδcl⟩ := (specC₀ δ).mp hδ
  constructor
  · intro hαN
    obtain_dep ⟨ξ, M', hξδ, hξM', hαM'⟩ := (hLimEq δ N hδκ hδLim hδN α).mp hαN
    have hξκ := hκ.1.transitive δ hδκ ξ hξδ
    obtain_dep ⟨γ, _, hξγ⟩ := hG.2.1 ξ hξκ
    obtain_dep ⟨N', hξN', hbound⟩ := (hφB ξ γ).mp (readG ξ γ hξγ).2.2
    have hMN : M' = N' := by balance [hF.1.2.1.2]
    have hαγ : M.mem α γ := hbound α (hMN ▸ hαM') hακ
    have hγδ := hδcl ξ γ hξδ hξγ
    exact (hκ.1.mem hδκ).transitive γ hγδ α hαγ
  · intro hαδ
    obtain_dep ⟨N', hδN', _, hsub⟩ := hGood δ hδκ
    have heq : N = N' := by balance [hF.1.2.1.2]
    exact heq ▸ hsub α (hκX α hακ) (Or.inr hαδ)

end ZFC

end YesMetaZFC.SetTheory.Ideal
