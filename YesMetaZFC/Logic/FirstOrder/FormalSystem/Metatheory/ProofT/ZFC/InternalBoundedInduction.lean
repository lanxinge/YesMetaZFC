import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectBoundedReflection
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalQuantifierReflection

section _merged_0_InternalBoundedRules
/-! # 有界全称证明的零点与后继组合 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceNumerals PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature} {free : SetContext}

theorem boundedAt_satisfies (env : Env 𝒩 [] free) (body : SetFormula [.set] free) (limit : SetOpenTerm free) :
    (ObjectBoundedReflection.allAt body limit).satisfies env ↔
      ∀ input, mem 𝒩 input (limit.eval env) → body.satisfies (env.pushBound input) := by
  simp only [ObjectBoundedReflection.allAt, Formula.satisfies, Arguments.eval, Term.eval_weakenBound]
  rfl

theorem boundedBody_satisfies (env : Env 𝒩 [] free) (body : SetOpenFormula (.set :: free)) (limit : 𝒩.Carrier .set) :
    (ObjectBoundedReflection.allBody body).satisfies (env.pushFree limit) ↔
      ∀ input, mem 𝒩 input limit → body.satisfies (env.pushFree input) := by
  rw [ObjectBoundedReflection.allBody, boundedAt_satisfies]
  apply forall_congr'; intro input
  apply imp_congr_right; intro _
  change (body.abstractFreeTop.weakenFree SetSort.set).satisfies ((env.pushBound input).pushFree limit) ↔ _
  rw [Formula.satisfies_weakenFree, Formula.satisfies_abstractFreeTop]

theorem boundedNext_satisfies (env : Env 𝒩 [] free) (body : SetOpenFormula (.set :: free)) (limit : 𝒩.Carrier .set) :
    (ObjectBoundedReflection.nextBody body).satisfies (env.pushFree limit) ↔
      ∀ input, mem 𝒩 input (suc 𝒩 limit) → body.satisfies (env.pushFree input) := by
  rw [ObjectBoundedReflection.nextBody, boundedAt_satisfies]
  apply forall_congr'; intro input
  apply imp_congr_right; intro _
  change (body.abstractFreeTop.weakenFree SetSort.set).satisfies ((env.pushBound input).pushFree limit) ↔ _
  rw [Formula.satisfies_weakenFree, Formula.satisfies_abstractFreeTop]

theorem bounded_zero_derives (body : SetOpenFormula (.set :: free)) :
    Derives intrinsic_zfc_theory [] (ObjectBoundedReflection.zeroBody body) := by
  apply source_complete
  intro 𝒩 h𝒩 env
  apply (boundedAt_satisfies _ _ _).mpr
  intro input hi
  exact False.elim (empty_spec h𝒩 input hi)

theorem bounded_step_derives (body : SetOpenFormula (.set :: free)) :
    Derives intrinsic_zfc_theory [] (.imp (ObjectBoundedReflection.allBody body)
      (.imp body (ObjectBoundedReflection.nextBody body))) := by
  apply source_complete
  intro 𝒩 h𝒩 env
  let tail : Env 𝒩 [] free := ⟨env.boundVal, fun entry => env.freeVal (.there entry)⟩
  have he : tail.pushFree (env.freeVal .here) = env := by
    apply Env.ext
    · intro sort entry; cases entry
    · intro sort entry; cases entry <;> rfl
  rw [← he]
  simp only [Formula.satisfies, boundedBody_satisfies, boundedNext_satisfies]
  intro hAll hBody input hi
  rcases (successor_spec h𝒩 _ input).mp hi with hi | rfl
  · exact hAll input hi
  · exact hBody

theorem boundedBody_code (body : SetOpenFormula (.set :: free)) (values : Nat → 𝒩.Carrier .set) (named : 𝒩.Carrier .set) :
    formula 𝒩 (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.allBody body) =
      ObjectBoundedReflection.allCode (node 𝒩) (formula 𝒩 values body.abstractFreeTop) named := by
  change ObjectBoundedReflection.allCode (node 𝒩)
    (ObjectCodeInstantiation.formula _ _ (body.abstractFreeTop.weakenFree SetSort.set)) named = _
  rw [ObjectCodeInstantiation.formula_weakenFree]

theorem boundedNext_code (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (body : SetOpenFormula (.set :: free)) (values : Nat → 𝒩.Carrier .set) (named : 𝒩.Carrier .set) :
    formula 𝒩 (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.nextBody body) =
      formula 𝒩 (ObjectCodeInstantiation.prepend (PureSourceNumeralSyntax.next 𝒩 named) values) (ObjectBoundedReflection.allBody body) := by
  rw [boundedBody_code]
  change ObjectBoundedReflection.allCode (node 𝒩)
    (ObjectCodeInstantiation.formula _ _ (body.abstractFreeTop.weakenFree SetSort.set))
    (node 𝒩 2 [(node 𝒩 FunctionSymbol.successor.ctorIdx []), named]) = _
  rw [ObjectCodeInstantiation.formula_weakenFree, successor_symbol h𝒩]
  rfl

theorem bounded_zero (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (body : SetOpenFormula (.set :: free)) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {named : 𝒩.Carrier .set} (hn : mem 𝒩 named (w 𝒩)) (hg : PureSourceNumeralSyntax.Graph 𝒩 (z 𝒩) named) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.allBody body)) := by
  have he := (PureSourceNumeralSyntax.zero_iff h𝒩 hn).mp hg
  rw [he, boundedBody_code]
  have hp := specialize_values h𝒩 _ (bounded_zero_derives body) hv
  have hc : formula 𝒩 values (ObjectBoundedReflection.zeroBody body) =
      ObjectBoundedReflection.allCode (node 𝒩) (formula 𝒩 values body.abstractFreeTop) (numeral 𝒩 ObjectNumeralSyntax.zeroCode) := by
    change ObjectBoundedReflection.allCode (node 𝒩) (formula 𝒩 values body.abstractFreeTop)
      (node 𝒩 2 [node 𝒩 FunctionSymbol.emptySet.ctorIdx []]) = _
    have hz := zero_term_code h𝒩
    rw [hz]
  rwa [hc] at hp

theorem bounded_step (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (body : SetOpenFormula (.set :: free)) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {input named : 𝒩.Carrier .set} (hi : mem 𝒩 input (w 𝒩)) (hn : mem 𝒩 named (w 𝒩))
    (hg : PureSourceNumeralSyntax.Graph 𝒩 input named)
    (hAll : ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.allBody body)))
    (hBody : ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named values) body)) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend (PureSourceNumeralSyntax.next 𝒩 named) values)
      (ObjectBoundedReflection.allBody body)) := by
  have he := numeralValues_prepend hv hi hn hg
  have hp := values_modus_ponens (values := ObjectCodeInstantiation.prepend named values) h𝒩 body _ he hBody
    (reflection_rule h𝒩 _ he (bounded_step_derives body) hAll)
  rwa [boundedNext_code h𝒩] at hp

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_0_InternalBoundedRules

section _merged_1_InternalBoundedInduction
/-! # 内部自然数界下逐点证明的组合

归纳性质是实际数码图和证明图组成的公式。前提中的逐点证明可随界增长，
因此不假设模型内部区间在外部有限，也不对任意外部谓词作归纳。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceNumerals PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation RelationalTranslation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxHeartbeats 300000
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature} {free parameters : SetContext}

theorem implication_satisfies {bound : SetContext} (env : Env 𝒩 bound parameters) (left right : SetFormula bound parameters) :
    (Formula.imp left right).satisfies env ↔ (left.satisfies env → right.satisfies env) := Iff.rfl

theorem bundleAt_satisfies (env : Env 𝒩 [] parameters) (body : SetOpenFormula (.set :: free))
    (names : Nat → SetOpenTerm parameters) (limit : SetOpenTerm parameters) :
    (ObjectBoundedReflection.bundleAt ReducedProofPresentation.presentation.graph body names limit).satisfies env ↔
      ((∀ input, mem 𝒩 input (w 𝒩) → mem 𝒩 input (limit.eval env) →
        ∀ named, mem 𝒩 named (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 input named →
          ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named (fun i => (names i).eval env)) body)) →
        ∀ named, mem 𝒩 named (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (limit.eval env) named →
          ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named (fun i => (names i).eval env))
            (ObjectBoundedReflection.allBody body))) := by
  simp only [ObjectBoundedReflection.bundleAt, implication_satisfies, membership_satisfies, forallNatural_satisfies, forallNumeral_satisfies,
    provableCode_satisfies, formula_eval, Term.eval_weakenFree, ObjectNumeralReflection.map_prepend]
  rfl

theorem instance_provability_agrees (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {source target : Nat → 𝒩.Carrier .set} (hs : ∀ i, mem 𝒩 (source i) (w 𝒩)) (he : source = target)
    (body : SetOpenFormula free) :
    ProvableCode 𝒩 (formula 𝒩 source body) ↔ ProvableCode (canonical h𝒩) (formula (canonical h𝒩) target body) := by
  subst target
  exact (PureSourceLocalTests.provableCode_agreement h𝒩 (formula_natural h𝒩 hs body)).trans
    (iff_of_eq (congrArg (fun code : 𝒩.Carrier .set => ProvableCode (canonical h𝒩) code) (formula_agrees h𝒩 hs body)))

theorem weakened_parameter_eval (args : Values 𝒩.Carrier parameters) (value : 𝒩.Carrier .set)
    (input : SetOpenTerm parameters) :
    (input.weakenFree SetSort.set).eval (templateEnv (.cons value args) : Env 𝒩 [] _) = input.eval (templateEnv args) := by
  rw [ModelClosure.templateEnv_cons, Term.eval_weakenFree]

theorem bundleAt_agrees (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (args : Values 𝒩.Carrier parameters) (body : SetOpenFormula (.set :: free))
    (names : Nat → SetOpenTerm parameters)
    (hv : ∀ i, mem 𝒩 ((names i).eval (templateEnv args)) (w 𝒩))
    (he : ∀ i, (names i).eval (templateEnv args : Env 𝒩 [] parameters) =
      (names i).eval (templateEnv args : Env (canonical h𝒩) [] parameters))
    {limit : 𝒩.Carrier .set} (hl : mem 𝒩 limit (w 𝒩)) :
    (ObjectBoundedReflection.bundleAt ReducedProofPresentation.presentation.graph body
      (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).satisfies (templateEnv (.cons limit args) : Env 𝒩 [] _) ↔
    (ObjectBoundedReflection.bundleAt ReducedProofPresentation.presentation.graph body
      (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).satisfies (templateEnv (.cons limit args) : Env (canonical h𝒩) [] _) := by
  rw [bundleAt_satisfies, bundleAt_satisfies]
  apply imp_congr
  · apply forall_congr'; intro input
    change (mem 𝒩 input (w 𝒩) → _) ↔ (mem 𝒩 input (w (canonical h𝒩)) → _)
    rw [← omega_agrees h𝒩]
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro _
    apply forall_congr'; intro named
    apply imp_congr_right; intro hn
    apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hi hn)
    apply instance_provability_agrees h𝒩
    · intro i; cases i with
      | zero => exact hn
      | succ i => exact Eq.mpr (congrArg (fun value => mem 𝒩 value (w 𝒩))
          (weakened_parameter_eval (𝒩 := 𝒩) args limit (names i))) (hv i)
    · apply congrArg (ObjectCodeInstantiation.prepend named)
      funext i
      exact (weakened_parameter_eval (𝒩 := 𝒩) args limit (names i)).trans
        ((he i).trans (weakened_parameter_eval (𝒩 := canonical h𝒩) args limit (names i)).symm)
  · apply forall_congr'; intro named
    change (mem 𝒩 named (w 𝒩) → _) ↔ (mem 𝒩 named (w (canonical h𝒩)) → _)
    rw [← omega_agrees h𝒩]
    apply imp_congr_right; intro hn
    apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hl hn)
    apply instance_provability_agrees h𝒩
    · intro i; cases i with
      | zero => exact hn
      | succ i => exact Eq.mpr (congrArg (fun value => mem 𝒩 value (w 𝒩))
          (weakened_parameter_eval (𝒩 := 𝒩) args limit (names i))) (hv i)
    · apply congrArg (ObjectCodeInstantiation.prepend named)
      funext i
      exact (weakened_parameter_eval (𝒩 := 𝒩) args limit (names i)).trans
        ((he i).trans (weakened_parameter_eval (𝒩 := canonical h𝒩) args limit (names i)).symm)

attribute [local irreducible] ObjectBoundedReflection.bundleAt Formula.satisfies

/-- 所有内部输入实例的证明，组合为任意内部自然数界的全称证明。 -/
theorem bounded_bundle_parameters (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (args : Values 𝒩.Carrier parameters) (body : SetOpenFormula (.set :: free))
    (names : Nat → SetOpenTerm parameters)
    (hv : NumeralValues 𝒩 (fun i => (names i).eval (templateEnv args)))
    (he : ∀ i, (names i).eval (templateEnv args : Env 𝒩 [] parameters) =
      (names i).eval (templateEnv args : Env (canonical h𝒩) [] parameters))
    {limit named : 𝒩.Carrier .set} (hl : mem 𝒩 limit (w 𝒩)) (hn : mem 𝒩 named (w 𝒩))
    (hg : PureSourceNumeralSyntax.Graph 𝒩 limit named)
    (hp : ∀ input, mem 𝒩 input (w 𝒩) → mem 𝒩 input limit →
      ∀ code, mem 𝒩 code (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 input code →
        ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend code (fun i => (names i).eval (templateEnv args))) body)) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named (fun i => (names i).eval (templateEnv args)))
      (ObjectBoundedReflection.allBody body)) := by
  have hNames (value : 𝒩.Carrier .set) :
      (fun i => ((names i).weakenFree SetSort.set).eval (templateEnv (.cons value args) : Env 𝒩 [] _)) =
        (fun i => (names i).eval (templateEnv args : Env 𝒩 [] parameters)) :=
    funext (fun i => weakened_parameter_eval (𝒩 := 𝒩) args value (names i))
  let property : SetOpenFormula (.set :: parameters) :=
    ObjectBoundedReflection.bundleAt ReducedProofPresentation.presentation.graph body
      (fun i => (names i).weakenFree SetSort.set) (.fvar .here)
  have hAll : ∀ input, mem 𝒩 input (w 𝒩) →
      property.satisfies (templateEnv (.cons input args) : Env 𝒩 [] _) := by
    apply PureSourceInduction.induction h𝒩 property args
    · intro input hi
      exact bundleAt_agrees h𝒩 args body names (numeralValues_natural hv) he hi
    · apply (bundleAt_satisfies (templateEnv (.cons (z 𝒩) args) : Env 𝒩 [] _) body
        (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).mpr
      intro _ named hn hg
      rw [hNames]
      exact bounded_zero h𝒩 body _ hv hn hg
    · intro limit hl hProperty
      apply (bundleAt_satisfies (templateEnv (.cons (suc 𝒩 limit) args) : Env 𝒩 [] _) body
        (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).mpr
      intro hInputs named hn hg
      obtain_dep ⟨prior, hp, hPrior, rfl⟩ := (PureSourceNumeralSyntax.successor_iff h𝒩 hl hn).mp hg
      have hPrevious := (bundleAt_satisfies (templateEnv (.cons limit args) : Env 𝒩 [] _) body
        (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).mp hProperty
      rw [hNames] at hInputs hPrevious ⊢
      apply bounded_step h𝒩 body _ hv hl hp hPrior
      · exact hPrevious
          (fun input hi hm code hc hg => hInputs input hi ((successor_spec h𝒩 limit input).mpr (Or.inl hm)) code hc hg)
          prior hp hPrior
      · exact hInputs limit hl ((successor_spec h𝒩 limit limit).mpr (Or.inr rfl)) prior hp hPrior
  have h := (bundleAt_satisfies (templateEnv (.cons limit args) : Env 𝒩 [] _) body
    (fun i => (names i).weakenFree SetSort.set) (.fvar .here)).mp (hAll limit hl)
  rw [hNames] at h
  exact h hp named hn hg

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalBoundedInduction
