import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeParameters
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalBoundedInduction

section _merged_0_InternalCodeParameters
/-! # 数码参数环境的实际公式表示与最终阶段对应 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceNumerals PureSourceInfinity
open ReducedProofCodeSemantics
open _root_.YesMetaZFC.Automation RelationalTranslation
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

noncomputable def codeArgs : (free : SetContext) → (Nat → 𝒩.Carrier .set) → Values 𝒩.Carrier free
  | .nil, _ => .nil
  | .set :: free, values => .cons (values 0) (codeArgs free (fun i => values (i + 1)))

noncomputable def parameterValues (free : SetContext) (values : Nat → 𝒩.Carrier .set) (index : Nat) : 𝒩.Carrier .set :=
  (ObjectCodeParameters.terms free index).eval (templateEnv (codeArgs free values) : Env 𝒩 [] free)

theorem parameterValues_succ (free : SetContext) (values : Nat → 𝒩.Carrier .set) (i : Nat) :
    parameterValues (.set :: free) values (i + 1) = parameterValues free (fun i => values (i + 1)) i :=
  weakened_parameter_eval (𝒩 := 𝒩) (codeArgs free (fun i => values (i + 1))) (values 0) (ObjectCodeParameters.terms free i)

theorem parameterValues_in_range (free : SetContext) (values : Nat → 𝒩.Carrier .set) (index : Nat)
    (hi : index < free.length) : parameterValues free values index = values index := by
  induction free generalizing values index with
  | nil => cases hi
  | cons sort free ih =>
    cases sort
    cases index with
    | zero => rfl
    | succ index =>
      exact (parameterValues_succ free values index).trans
        (ih (fun i => values (i + 1)) index (Nat.lt_of_succ_lt_succ hi))

theorem parameterValues_numerals (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (free : SetContext) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values) :
    NumeralValues 𝒩 (parameterValues free values) := by
  induction free generalizing values with
  | nil =>
    intro i
    simp only [parameterValues, ObjectCodeParameters.terms, numeral_eval]
    exact ⟨numeral_natural h𝒩 _, z 𝒩, (omega_closed h𝒩).1, PureSourceNumeralSyntax.zero h𝒩⟩
  | cons sort free ih =>
    cases sort
    intro i
    cases i with
    | zero => exact hv 0
    | succ i =>
      exact Eq.mpr (congrArg (fun named => mem 𝒩 named (w 𝒩) ∧
        ∃ input, mem 𝒩 input (w 𝒩) ∧ PureSourceNumeralSyntax.Graph 𝒩 input named)
        (parameterValues_succ free values i)) (ih (fun i => values (i + 1)) (fun i => hv (i + 1)) i)

theorem parameterValues_agrees (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (free : SetContext) (values : Nat → 𝒩.Carrier .set) (i : Nat) :
    (ObjectCodeParameters.terms free i).eval (templateEnv (codeArgs free values) : Env 𝒩 [] free) =
    (ObjectCodeParameters.terms free i).eval (templateEnv (codeArgs (𝒩 := 𝒩) free values) : Env (canonical h𝒩) [] free) := by
  induction free generalizing values i with
  | nil =>
    simp only [ObjectCodeParameters.terms, numeral_eval]
    exact numeral_agrees h𝒩 _
  | cons sort free ih =>
    cases sort
    cases i with
    | zero => rfl
    | succ i =>
      exact (weakened_parameter_eval (𝒩 := 𝒩) (codeArgs free (fun i => values (i + 1))) (values 0)
        (ObjectCodeParameters.terms free i)).trans
          ((ih (fun i => values (i + 1)) i).trans
            (weakened_parameter_eval (𝒩 := canonical h𝒩) (codeArgs (𝒩 := 𝒩) free (fun i => values (i + 1)))
              (values 0) (ObjectCodeParameters.terms free i)).symm)

/-- 任意有限数码参数均有实际公式表示，内部归纳所需对应不再留给调用者。 -/
theorem bounded_bundle (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (body : SetOpenFormula (.set :: free))
    (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {limit named : 𝒩.Carrier .set} (hl : mem 𝒩 limit (w 𝒩)) (hn : mem 𝒩 named (w 𝒩))
    (hg : PureSourceNumeralSyntax.Graph 𝒩 limit named)
    (hp : ∀ input, mem 𝒩 input (w 𝒩) → mem 𝒩 input limit →
      ∀ code, mem 𝒩 code (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 input code →
        ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend code values) body)) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.allBody body)) := by
  have hc (code : 𝒩.Carrier .set) (input : SetOpenFormula (.set :: free)) :
      formula 𝒩 (ObjectCodeInstantiation.prepend code (parameterValues free values)) input =
        formula 𝒩 (ObjectCodeInstantiation.prepend code values) input := by
    apply ObjectCodeInstantiation.formula_values_congr
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact parameterValues_in_range free values i (Nat.lt_of_succ_lt_succ hi)
  have h := bounded_bundle_parameters h𝒩 (codeArgs free values) body (ObjectCodeParameters.terms free)
    (parameterValues_numerals h𝒩 free values hv) (parameterValues_agrees h𝒩 free values) hl hn hg (by
      intro input hi hm code hCode hg
      exact (hc code body).symm ▸ hp input hi hm code hCode hg)
  exact hc named (ObjectBoundedReflection.allBody body) ▸ h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_0_InternalCodeParameters

section _merged_1_InternalBoundedReflection
/-! # 自然数有界全称的正负反射

正方向通过实际公式归纳组合整个内部区间的证明，负方向使用内部反例。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceNumerals PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature} {free : SetContext}

theorem boundedCounter_satisfies (env : Env 𝒩 [] free) (body : SetOpenFormula (.set :: free))
    (input limit : 𝒩.Carrier .set) :
    (ObjectBoundedReflection.counterResult body).satisfies ((env.pushFree input).pushFree limit) ↔
      ∀ value, mem 𝒩 value limit → body.satisfies (env.pushFree value) := by
  rw [ObjectBoundedReflection.counterResult, boundedAt_satisfies]
  apply forall_congr'; intro value
  apply imp_congr_right; intro _
  change ((body.abstractFreeTop.weakenFree SetSort.set).weakenFree SetSort.set).satisfies
    (((env.pushBound value).pushFree input).pushFree limit) ↔ _
  rw [Formula.satisfies_weakenFree, Formula.satisfies_weakenFree, Formula.satisfies_abstractFreeTop]

theorem bounded_counter_derives (body : SetOpenFormula (.set :: free)) :
    Derives intrinsic_zfc_theory [] (.imp ObjectBoundedReflection.counterGuard
      (.imp (.neg (body.weakenFree SetSort.set)) (.neg (ObjectBoundedReflection.counterResult body)))) := by
  apply Derives.imp_intro
  apply Derives.imp_intro
  apply Derives.neg_intro
  apply Derives.neg_elim (formula := body.weakenFree SetSort.set)
  · exact Eq.mp
      (congrArg (Derives intrinsic_zfc_theory
        [ObjectBoundedReflection.counterResult body,
          .neg (body.weakenFree SetSort.set), ObjectBoundedReflection.counterGuard])
        (Formula.instantiateTop_two_weakenings_abstractFreeTop SetSort.set body))
      (bounded_forall_elim
        (T := intrinsic_zfc_theory)
        (Γ := [ObjectBoundedReflection.counterResult body,
          .neg (body.weakenFree SetSort.set), ObjectBoundedReflection.counterGuard])
        (.fvar .here)
        ((body.abstractFreeTop.weakenFree SetSort.set).weakenFree SetSort.set)
        (.fvar (.there .here))
        (Derives.assumption List.mem_cons_self)
        (Derives.assumption
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · exact Derives.assumption (List.mem_cons_of_mem _ List.mem_cons_self)

theorem bounded_counterexample (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (body : SetOpenFormula (.set :: free)) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {input limit first second : 𝒩.Carrier .set} (hi : mem 𝒩 input (w 𝒩)) (hl : mem 𝒩 limit (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩))
    (hFirst : PureSourceNumeralSyntax.Graph 𝒩 input first) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 limit second)
    (hm : mem 𝒩 input limit)
    (hp : ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend first values) (.neg body))) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend second values) (.neg (ObjectBoundedReflection.allBody body))) := by
  let extended := ObjectCodeInstantiation.prepend second (ObjectCodeInstantiation.prepend first values)
  have he := numeralValues_prepend (numeralValues_prepend hv hi hf hFirst) hl hs hSecond
  have hGuard : ProvableCode 𝒩 (formula 𝒩 extended (ObjectBoundedReflection.counterGuard (free := free))) :=
    (order h𝒩 hi hl hf hs hFirst hSecond).1 hm
  have hBody : formula 𝒩 extended (.neg (body.weakenFree SetSort.set)) =
      formula 𝒩 (ObjectCodeInstantiation.prepend first values) (.neg body) := by
    change node 𝒩 4 [ObjectCodeInstantiation.formula _ extended (body.weakenFree SetSort.set)] = _
    rw [ObjectCodeInstantiation.formula_weakenFree]
    rfl
  have hResult : formula 𝒩 extended (.neg (ObjectBoundedReflection.counterResult body)) =
      formula 𝒩 (ObjectCodeInstantiation.prepend second values) (.neg (ObjectBoundedReflection.allBody body)) := by
    change node 𝒩 4 [ObjectBoundedReflection.allCode (node 𝒩)
      (ObjectCodeInstantiation.formula _ extended ((body.abstractFreeTop.weakenFree SetSort.set).weakenFree SetSort.set)) second] = _
    simp only [extended, ObjectCodeInstantiation.formula_weakenFree]
    change node 𝒩 4 [_] = node 𝒩 4 [formula 𝒩 _ (ObjectBoundedReflection.allBody body)]
    rw [boundedBody_code]
  have h := values_modus_ponens (values := extended) h𝒩 (.neg (body.weakenFree SetSort.set)) _ he (hBody.symm ▸ hp)
    (reflection_rule h𝒩 extended he (bounded_counter_derives body) hGuard)
  rwa [hResult] at h

/-- 有界全称保持双向反射；仅子公式的递归反射作为输入。 -/
theorem bounded_forall_reflection (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    (body : SetOpenFormula (.set :: free))
    (hBody : ∀ input, mem 𝒩 input (w 𝒩) → ∀ named, mem 𝒩 named (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 input named →
      FormulaReflects (env.pushFree input) (ObjectCodeInstantiation.prepend named values) body)
    {limit named : 𝒩.Carrier .set} (hl : mem 𝒩 limit (w 𝒩)) (hn : mem 𝒩 named (w 𝒩))
    (hg : PureSourceNumeralSyntax.Graph 𝒩 limit named) :
    FormulaReflects (env.pushFree limit) (ObjectCodeInstantiation.prepend named values) (ObjectBoundedReflection.allBody body) := by
  classical
  constructor
  · intro hAll
    have ht := (boundedBody_satisfies env body limit).mp hAll
    exact bounded_bundle h𝒩 body values hv hl hn hg
      (fun input hi hm code hc hg => (hBody input hi code hc hg).1 (ht input hm))
  · intro hNot
    have ht : ¬ ∀ input, mem 𝒩 input limit → body.satisfies (env.pushFree input) :=
      fun h => hNot ((boundedBody_satisfies env body limit).mpr h)
    have hWitness : ∃ input, mem 𝒩 input limit ∧ ¬ body.satisfies (env.pushFree input) := by
      exact Classical.byContradiction (fun hn => ht (fun input hm =>
        Classical.byContradiction (fun hb => hn ⟨input, hm, hb⟩)))
    obtain_dep ⟨input, hm, hb⟩ := hWitness
    have hi := member_natural h𝒩 hl hm
    obtain_dep ⟨code, hc, hCode⟩ := PureSourceNumeralSyntax.total h𝒩 hi
    exact bounded_counterexample h𝒩 body values hv hi hl hc hn hCode hg hm ((hBody input hi code hc hCode).2 hb)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalBoundedReflection
