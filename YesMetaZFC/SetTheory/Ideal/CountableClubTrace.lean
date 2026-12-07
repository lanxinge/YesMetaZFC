import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.CountableDirected
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Notation.Predicate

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
theorem cc_club_above_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω X K A : M.Domain} (hω : M.IsOmega ω)
    (hK : Cc_club_d I ω X K) (hAX : M.MemberSubset A X) (hAc : M.CardinalLessOrEqual I A ω) :
    ∃ K', Cc_club_d I ω X K' ∧ ∀ N, M.mem N K' ↔ M.mem N K ∧ M.MemberSubset A N := by
  let φ : UnarySchema 1 := { code := closedₛ Formula.subset (.bound 1) .newest }
  obtain_dep ⟨K', hK'⟩ := ZF.separation_exists_d hZF φ
    ((⟨Fin.elim0, fun _ => A⟩ : Env M 0).push A) K
  have spec N : M.mem N K' ↔ M.mem N K ∧ M.MemberSubset A N := by
    refine (hK' N).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push]
    rfl
  refine ⟨K', ⟨fun N hN => hK.members N ((spec N).mp hN).1, ?_, ?_⟩, spec⟩
  · intro B hBX hBc
    obtain_dep ⟨U, hU⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A B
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

private set_predicate trace_is_w_native_d / trace_is_w_m[𝒞] (X f W) in M using I satisfies trace_is_w_native_sat_l :=
  ⟪∀ x3, x3 ∈ W ↔ x3 ∈ X ∧ ((∃ x4 x5, Formula.satisfies_orderedPairMem_iff(x4, x5, f) ∧
    x3 ∈ x5) ∨ ∃ x6, Formula.satisfies_orderedPairMem_iff(x3, x6, f))⟫

end

private theorem trace_is_w_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {n} (ρ : Env M n) (X f W : Term n) :
    Formula.satisfies ρ (trace_is_w_m 𝒞 X f W) ↔
      ∀ x, M.mem x (W.eval ρ) ↔ M.mem x (X.eval ρ) ∧
        ((∃ i N, M.PairMember I i N (f.eval ρ) ∧ M.mem x N) ∨ ∃ N, M.PairMember I x N (f.eval ρ)) :=
  trace_is_w_native_sat_l I ρ X f W

private noncomputable def trace_step_schema_l (𝒞 : OrderedPairConvention) : BinarySchema 4 where
  code := closedₛ .existsE (.conj (trace_is_w_m 𝒞 (.bound 6) (.bound 2) .newest)
    (.disj (.conj (.mem .newest (.bound 5)) (Formula.extensionalEq (.bound 1) .newest))
      (.conj (.neg (.mem .newest (.bound 5)))
        (.existsE (.conj
          (.forallE (.iff (.mem .newest (.bound 1))
            (.conj (.mem .newest (.bound 7)) (Formula.subset (.bound 2) .newest))))
          (.disj (.conj (.mem (.bound 2) .newest)
              (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 5)))
            (.conj (.forallE (.neg (.mem .newest (.bound 1))))
              (Formula.extensionalEq (.bound 2) (.bound 4)))))))))

private theorem trace_step_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hE : Extensional M) (X K Sel N₀ f N : M.Domain) :
    let ρ : Env M 4 := (((⟨Fin.elim0, fun _ => X⟩ : Env M 0).push X).push K).push Sel |>.push N₀
    (trace_step_schema_l 𝒞).denote ρ f N ↔
      ∃ W, (∀ x, M.mem x W ↔ M.mem x X ∧
          ((∃ i M', M.PairMember I i M' f ∧ M.mem x M') ∨ ∃ M', M.PairMember I x M' f)) ∧
        ((M.mem W K ∧ N = W) ∨ (¬ M.mem W K ∧
          ∃ T, (∀ M', M.mem M' T ↔ M.mem M' K ∧ M.MemberSubset W M') ∧
            ((M.mem N T ∧ M.PairMember I T N Sel) ∨ ((∀ Y, ¬ M.mem Y T) ∧ N = N₀)))) := by
  simp only [schema_eval, trace_step_schema_l, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, trace_is_w_sat_l I, Formula.satisfies_disj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hE, Formula.satisfies_neg_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_subset_iff,
    Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
    Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
    Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
    Term.eval_bound_six_push]
  rfl

/-- 在 ZFC 中沿 Hartogs 基数 κ = ω₁ 构造连续可数初等闭列并提取 κ-club 迹。 -/
theorem cc_trace_club_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω κ X K : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (hκX : M.MemberSubset κ X)
    (hK : Cc_club_d I ω X K) :
    ∃ F C₀, M.IsSetFunctionFromTo I F κ K ∧ Oc_club_d κ C₀ ∧
      (∀ δ, M.mem δ C₀ → M.IsLimitOrdinal δ) ∧
      ∀ δ N, M.mem δ C₀ → M.PairMember I δ N F → ∀ α, M.mem α κ → (M.mem α N ↔ M.mem α δ) := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨o, ho⟩ := KP.exists_empty hKP
  obtain_dep ⟨N₀, hN₀K, _⟩ := hK.unbounded o (fun x hx => False.elim (ho x hx))
    (ZF.exists_inclusionInjection hZF I fun x hx => False.elim (ho x hx))
  obtain_dep ⟨Sel, hSel⟩ := ZFC.selector_l hZFC I K
  let ρ : Env M 4 := (((⟨Fin.elim0, fun _ => X⟩ : Env M 0).push X).push K).push Sel |>.push N₀
  have hsat := trace_step_sat_l I hZF.1 X K Sel N₀
  have hop : M.IsClassFunctionOnTransfiniteSequences I ((trace_step_schema_l 𝒞).denote ρ) := by
    intro f _
    let φW : UnarySchema 1 := {
      code := closedₛ .disj (.existsE (.existsE (.conj
        (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))))
        (.existsE (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))) }
    obtain_dep ⟨W, hW⟩ := ZF.separation_exists_d hZF φW
      ((⟨Fin.elim0, fun _ => f⟩ : Env M 0).push f) X
    have specW x : M.mem x W ↔ M.mem x X ∧
        ((∃ i M', M.PairMember I i M' f ∧ M.mem x M') ∨ ∃ M', M.PairMember I x M' f) := by
      refine (hW x).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φW, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push]
      rfl
    have uniqW {V} (hV : ∀ x, M.mem x V ↔ M.mem x X ∧
        ((∃ i M', M.PairMember I i M' f ∧ M.mem x M') ∨ ∃ M', M.PairMember I x M' f)) : V = W :=
      hZF.1.eq_of_same_members V W fun x => (hV x).trans (specW x).symm
    by_cases hWK : M.mem W K
    · refine ⟨W, (hsat f W).mpr ⟨W, specW, Or.inl ⟨hWK, rfl⟩⟩, fun N hN => ?_⟩
      obtain_dep ⟨V, hV, hcases⟩ := (hsat f N).mp hN
      have := uniqW hV; subst V
      exact hcases.elim And.right (fun k => False.elim (k.1 hWK))
    · let φT : UnarySchema 1 := { code := closedₛ Formula.subset (.bound 1) .newest }
      obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF φT
        ((⟨Fin.elim0, fun _ => W⟩ : Env M 0).push W) K
      have specT M' : M.mem M' T ↔ M.mem M' K ∧ M.MemberSubset W M' := by
        refine (hT M').trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φT, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
          Term.eval_bound_one_push]
        rfl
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
  obtain_dep ⟨F, hF⟩ := ZF.recursiveSequence_exists hZF I ρ (trace_step_schema_l 𝒞) hop hκ.1
  have hGood : ∀ β, M.mem β κ → ∃ N, M.PairMember I β N F ∧ M.mem N K ∧
      ∀ x, M.mem x X → ((∃ α M', M.mem α β ∧ M.PairMember I α M' F ∧ M.mem x M') ∨ M.mem x β) →
        M.mem x N := by
    let φBad : UnarySchema 3 := {
      code := closedₛ .neg (.existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4))
        (.conj (.mem .newest (.bound 3)) (Formula.forallMem (.bound 2) (.imp
          (.disj (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
            (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 7)) (.mem (.bound 2) .newest)))))
            (.mem .newest (.bound 2)))
          (.mem .newest (.bound 1))))))) }
    let ρBad : Env M 3 := (((⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F).push K).push X
    obtain_dep ⟨Bad, hBad⟩ := ZF.separation_exists_d hZF φBad ρBad κ
    have specBad β : M.mem β Bad ↔ M.mem β κ ∧ ¬ ∃ N, M.PairMember I β N F ∧ M.mem N K ∧
        ∀ x, M.mem x X → ((∃ α M', M.mem α β ∧ M.PairMember I α M' F ∧ M.mem x M') ∨ M.mem x β) →
          M.mem x N := by
      refine (hBad β).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φBad, ρBad, Formula.satisfies_neg_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
        Formula.satisfies_disj_iff, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
        Term.eval_bound_seven_push]
    by_cases hne : ∃ β, M.mem β Bad
    · obtain_dep ⟨β₀, hβ₀Bad, hmin⟩ := hκ.1.wellOrder.least Bad (fun β hβ => ((specBad β).mp hβ).1) hne
      obtain ⟨hβ₀κ, hnβ₀⟩ := (specBad β₀).mp hβ₀Bad
      have hih : ∀ α, M.mem α β₀ → ∃ M', M.PairMember I α M' F ∧ M.mem M' K := fun α hα => by
        refine Classical.byContradiction fun hno => ?_
        have hαBad : M.mem α Bad := (specBad α).mpr
          ⟨hκ.1.transitive β₀ hβ₀κ α hα, fun ⟨M', hM', hM'K, _⟩ => hno ⟨M', hM', hM'K⟩⟩
        exact (hmin α hαBad).elim
          (fun he => KP.mem_irrefl_d hKP α ((hZF.1.eq_of_same_members β₀ α he).symm ▸ hα))
          (fun hβα => KP.mem_irrefl_d hKP β₀ ((hκ.1.mem hβ₀κ).transitive α hα β₀ hβα))
      obtain ⟨N, hβ₀N⟩ := (hF.1.2.2 β₀).mp hβ₀κ
      obtain_dep ⟨f, hf, hstep⟩ := hF.2 β₀ hβ₀κ N hβ₀N
      obtain_dep ⟨W, specW, hWcases⟩ := (hsat f N).mp hstep
      have hf_fn : M.IsSetFunction I f :=
        ⟨hf.1, fun x y z hxy hxz => hF.1.2.1.2 x y z ((hf.2 x y).mp hxy).2 ((hf.2 x z).mp hxz).2⟩
      have hf_dom : M.IsDomainOf I β₀ f := fun x =>
        ⟨fun hx => let ⟨y, hy⟩ := (hF.1.2.2 x).mp (hκ.1.transitive β₀ hβ₀κ x hx)
                   ⟨y, (hf.2 x y).mpr ⟨hx, hy⟩⟩,
         fun ⟨y, hy⟩ => ((hf.2 x y).mp hy).1⟩
      obtain_dep ⟨A, hA⟩ := ZF.exists_range_of_setFunction hZF I hf_fn hf_dom
      have hAK : M.MemberSubset A K := fun M' hM' => by
        obtain ⟨α, hαf⟩ := (hA M').mp hM'
        obtain ⟨hαβ₀, hαF⟩ := (hf.2 α M').mp hαf
        obtain_dep ⟨M₀, hαM₀, hM₀K⟩ := hih α hαβ₀
        exact (hF.1.2.1.2 α M' M₀ hαF hαM₀).symm ▸ hM₀K
      have hfSub : M.IsSetFunctionFromTo I f β₀ A := ⟨hf_fn, hf_dom, fun α hα => by
        obtain_dep ⟨M', hM'⟩ := (hf_dom α).mp hα
        exact ⟨M', (hA M').mpr ⟨α, hM'⟩, hM'⟩⟩
      obtain ⟨gA, hgA⟩ := ZFC.surjection_bound_l I hZFC hfSub (fun M' hM' => by
        obtain ⟨α, hαM'⟩ := (hA M').mp hM'
        exact ⟨α, ((hf.2 α M').mp hαM').1, hαM'⟩)
      obtain ⟨gβ₀, hgβ₀⟩ := (hκ.2 β₀ (hκ.1.mem hβ₀κ)).mp hβ₀κ
      have hAc : M.CardinalLessOrEqual I A ω := ZF.exists_compositionInjection hZF I hgA hgβ₀
      obtain ⟨U₀, hU₀⟩ := KP.exists_union hKP A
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
          exact ⟨hκX x (hκ.1.transitive β₀ hβ₀κ x hxβ₀), Or.inr ⟨M', hxM'⟩⟩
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
    obtain_dep ⟨A, hA⟩ := ZF.exists_range_of_setFunction hZF I hf_fn hf_dom
    have hAK : M.MemberSubset A K := fun M' hM' => by
      obtain ⟨α, hαM'⟩ := (hA M').mp hM'
      obtain_dep ⟨M₀, hM₀K, hαM₀⟩ := hFκK.2.2 α (hκ.1.transitive δ hδκ α ((hf.2 α M').mp hαM').1)
      exact (hF.1.2.1.2 α M' M₀ ((hf.2 α M').mp hαM').2 hαM₀).symm ▸ hM₀K
    have hfSub : M.IsSetFunctionFromTo I f δ A := ⟨hf_fn, hf_dom, fun α hα => by
      obtain_dep ⟨M', hM'⟩ := (hf_dom α).mp hα
      exact ⟨M', (hA M').mpr ⟨α, hM'⟩, hM'⟩⟩
    obtain ⟨gA, hgA⟩ := ZFC.surjection_bound_l I hZFC hfSub (fun M' hM' => by
      obtain ⟨α, hαM'⟩ := (hA M').mp hM'
      exact ⟨α, ((hf.2 α M').mp hαM').1, hαM'⟩)
    obtain ⟨gδ, hgδ⟩ := (hκ.2 δ (hκ.1.mem hδκ)).mp hδκ
    have hAc : M.CardinalLessOrEqual I A ω := ZF.exists_compositionInjection hZF I hgA hgδ
    obtain ⟨α₀, hα₀⟩ := hδLim.2.1
    obtain ⟨M₀, hα₀M₀⟩ := (hf_dom α₀).mp hα₀
    have hAne : ∃ M', M.mem M' A := ⟨M₀, (hA M₀).mpr ⟨α₀, hα₀M₀⟩⟩
    have hAdir : ∀ M₁ M₂, M.mem M₁ A → M.mem M₂ A →
        ∃ M₃, M.mem M₃ A ∧ M.MemberSubset M₁ M₃ ∧ M.MemberSubset M₂ M₃ := by
      intro M₁ M₂ hM₁ hM₂
      obtain ⟨α₁, hα₁M₁⟩ := (hA M₁).mp hM₁
      obtain ⟨α₂, hα₂M₂⟩ := (hA M₂).mp hM₂
      have hα₁δ := ((hf.2 α₁ M₁).mp hα₁M₁).1
      have hα₂δ := ((hf.2 α₂ M₂).mp hα₂M₂).1
      rcases hδLim.1.wellOrder.linear.compare α₁ hα₁δ α₂ hα₂δ with he | h₁₂ | h₂₁
      · have heq := hZF.1.eq_of_same_members α₁ α₂ he
        subst α₂
        have hMeq := hF.1.2.1.2 α₁ M₁ M₂ ((hf.2 α₁ M₁).mp hα₁M₁).2 ((hf.2 α₁ M₂).mp hα₂M₂).2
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
      obtain ⟨α, hαM'⟩ := (hA M').mp hM'A
      obtain ⟨hαδ, hαM'F⟩ := (hf.2 α M').mp hαM'
      exact (hWU y).mpr ⟨(hK.members M' (hAK M' hM'A)).1 y hyM', α, M', hαδ, hαM'F, hyM'⟩⟩
    have hWK : M.mem W K := ZFC.cc_club_directed_l I hZFC hω hK hAK hAc hAne hAdir hWUn
    have hNW : N = W := hWcases.elim And.right (fun k => False.elim (k.1 hWK))
    refine ⟨fun hxN => ?_, fun ⟨α, M', hαδ, hαM', hxM'⟩ => ?_⟩
    · exact ((hWU x).mp (hNW ▸ hxN)).2
    · have hxX := (hK.members M' (hFκK.output_mem_of_pairMember hαM')).1 x hxM'
      exact hNW ▸ (hWU x).mpr ⟨hxX, α, M', hαδ, hαM', hxM'⟩
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr
    (ZF.exists_inclusionInjection hZF I fun _ h => h)
  have hωInf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I hZF hω, ZF.exists_inclusionInjection hZF I fun _ h => h⟩
  have hκReg : M.IsRegularCardinal I κ := ZFC.hartogs_regular_l I hZFC hω hωInf hκ
  let φB : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3))
      (Formula.forallMem .newest (.imp (.mem .newest (.bound 5)) (.mem .newest (.bound 2))))) }
  let ρB : Env M 2 := ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ).push F
  have hφB α γ : φB.denote ρB α γ ↔
      ∃ N, M.PairMember I α N F ∧ ∀ ξ, M.mem ξ N → M.mem ξ κ → M.mem ξ γ := by
    simp only [schema_eval, φB, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_five_push]
    rfl
  obtain_dep ⟨G, hG, readG⟩ := zf_least_in_ordinal_l hZF φB ρB hκ.1 (fun α hακ => by
    obtain_dep ⟨N, hNK, hαN⟩ := hFκK.2.2 α hακ
    let φN : UnarySchema 1 := { code := .mem 0 1 }
    obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φN
      ((⟨Fin.elim0, fun _ => κ⟩ : Env M 0).push κ) N
    have specB ξ : M.mem ξ B ↔ M.mem ξ N ∧ M.mem ξ κ := hB ξ
    obtain_dep ⟨gB, hgB⟩ := ZF.exists_inclusionInjection hZF I
      (show M.MemberSubset B N from fun ξ hξ => ((specB ξ).mp hξ).1)
    obtain_dep ⟨gN, hgN⟩ := (hK.members N hNK).2
    have hBc : M.CardinalLessOrEqual I B ω := ZF.exists_compositionInjection hZF I hgB hgN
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
    have hMN : M' = N' := hF.1.2.1.2 ξ M' N' hξM' hξN'
    have hαγ : M.mem α γ := hbound α (hMN ▸ hαM') hακ
    have hγδ := hδcl ξ γ hξδ hξγ
    exact (hκ.1.mem hδκ).transitive γ hγδ α hαγ
  · intro hαδ
    obtain_dep ⟨N', hδN', _, hsub⟩ := hGood δ hδκ
    have heq : N = N' := hF.1.2.1.2 δ N N' hδN hδN'
    exact heq ▸ hsub α (hκX α hακ) (Or.inr hαδ)

end ZFC

end YesMetaZFC.SetTheory.Ideal
