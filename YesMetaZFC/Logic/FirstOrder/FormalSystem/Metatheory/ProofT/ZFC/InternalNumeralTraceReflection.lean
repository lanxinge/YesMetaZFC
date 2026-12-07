import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralTraceReflection
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalPredicateTransport
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalBoundedInduction

section _merged_0_InternalNumeralTraceRules
/-! # 数码递归图的内部零规则与后继规则

源规则由任意内部轨迹的合并与插入证明，再特化为模型内部数码实例。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation RelationalTranslation
open ObjectNumeralTraceReflection (template nextTerm)
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theorem nextTerm_eval {bound free : SetContext} (env : Env 𝒩 bound free) (output : SetTerm bound free) :
    (nextTerm output).eval env = PureSourceNumeralSyntax.next 𝒩 (output.eval env) := by
  simp only [nextTerm, node_eval, List.map_cons, List.map_nil, numeral_eval]
  rfl

theorem nextTerm_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {output : SetOpenTerm free} (ho : TermEvaluates env values output) : TermEvaluates env values (nextTerm output) := by
  apply node_term_evaluation h𝒩 env values hv 2
  intro field hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact numeral_term_evaluation h𝒩 env values hv _
  · obtain rfl := List.mem_singleton.mp hf
    exact ho

theorem numeral_trace_zero_derives : Derives intrinsic_zfc_theory []
    (template ∅ₘ (numₘ(ObjectNumeralSyntax.zeroCode)) : SetSentence) := by
  apply source_complete
  intro 𝒩 h𝒩 env
  rw [ObjectNumeralTraceReflection.template_apply, PureSourceNumeralSyntax.satisfies, numeral_eval]
  exact PureSourceNumeralSyntax.zero h𝒩

noncomputable def numeralTraceStep : SetOpenFormula [.set,.set] :=
  template (Sₘ(.fvar .here)) (nextTerm (.fvar (.there .here)))

theorem numeral_trace_step_derives : Derives intrinsic_zfc_theory []
    (.imp ((naturalBody : SetOpenFormula [.set]).weakenFree SetSort.set)
      (.imp (firstNaturalBody : SetOpenFormula [.set,.set]) (.imp template.body numeralTraceStep))) := by
  apply source_complete
  intro 𝒩 h𝒩 env
  change mem 𝒩 (env.freeVal (.there .here)) (w 𝒩) → mem 𝒩 (env.freeVal .here) (w 𝒩) → _
  intro ho hi hg
  have hg := (PureSourceNumeralSyntax.satisfies env (.fvar .here) (.fvar (.there .here))).mp hg
  rw [numeralTraceStep, ObjectNumeralTraceReflection.template_apply, PureSourceNumeralSyntax.satisfies, nextTerm_eval]
  exact PureSourceNumeralSyntax.successor h𝒩 hi ho hg

theorem numeral_trace_zero (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {first second : 𝒩.Carrier .set} (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩))
    (hFirst : PureSourceNumeralSyntax.Graph 𝒩 (z 𝒩) first)
    (hSecond : PureSourceNumeralSyntax.Graph 𝒩 (numeral 𝒩 ObjectNumeralSyntax.zeroCode) second) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend first (fun _ => second)) template.body) := by
  let values : Nat → 𝒩.Carrier .set := fun _ => first
  have hv : NumeralValues 𝒩 values := fun _ => ⟨hf, z 𝒩, (omega_closed h𝒩).1, hFirst⟩
  have hSecond' : PureSourceNumeralSyntax.Graph 𝒩
      ((numₘ(ObjectNumeralSyntax.zeroCode) : SetOpenTerm []).eval (Env.empty : Env 𝒩 [] [])) second := by
    rw [numeral_eval]
    exact hSecond
  exact predicate_transport h𝒩 Env.empty values hv true template true ∅ₘ (numₘ(ObjectNumeralSyntax.zeroCode))
    (zero_evaluation h𝒩 Env.empty values hv) (numeral_term_evaluation h𝒩 Env.empty values hv _)
    hf hs hFirst hSecond' (specialize_values h𝒩 _ numeral_trace_zero_derives hv)

theorem numeral_trace_step (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {input output first second result named : 𝒩.Carrier .set}
    (hi : mem 𝒩 input (w 𝒩)) (ho : mem 𝒩 output (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩))
    (hFirst : PureSourceNumeralSyntax.Graph 𝒩 input first) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 output second)
    (hr : mem 𝒩 result (w 𝒩)) (hn : mem 𝒩 named (w 𝒩))
    (hResult : PureSourceNumeralSyntax.Graph 𝒩 (suc 𝒩 input) result)
    (hNamed : PureSourceNumeralSyntax.Graph 𝒩 (PureSourceNumeralSyntax.next 𝒩 output) named)
    (hp : ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend first (fun _ => second)) template.body)) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend result (fun _ => named)) template.body) := by
  let values := ObjectCodeInstantiation.prepend first (fun _ => second)
  let env : Env 𝒩 [] [.set,.set] := templateEnv (.cons input (.cons output .nil))
  have hv : NumeralValues 𝒩 values := numeralValues_prepend
    (fun _ => ⟨hs, output, ho, hSecond⟩) hi hf hFirst
  have hLeft := variable_evaluation h𝒩 env values hv .here hi hFirst
  have hRight := variable_evaluation h𝒩 env values hv (.there .here) ho hSecond
  have hNatural : ProvableCode 𝒩 (formula 𝒩 values ((naturalBody : SetOpenFormula [.set]).weakenFree SetSort.set)) := by
    rw [PureSourceInstantiation.formula, ObjectCodeInstantiation.formula_weakenFree]
    exact natural h𝒩 ho hs hSecond
  have hStep := values_modus_ponens (values := values) h𝒩 template.body numeralTraceStep hv hp
    (values_modus_ponens (values := values) h𝒩 firstNaturalBody _ hv (natural h𝒩 hi hf hFirst)
      (values_modus_ponens (values := values) h𝒩 _ _ hv hNatural
        (specialize_values h𝒩 _ numeral_trace_step_derives hv)))
  apply predicate_transport h𝒩 env values hv true template true _ _
    (successor_term_evaluation h𝒩 env values hv hLeft) (nextTerm_evaluation h𝒩 env values hv hRight)
    hr hn hResult ?_ hStep
  rwa [nextTerm_eval]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_0_InternalNumeralTraceRules

section _merged_1_InternalNumeralTraceReflection
/-! # 任意内部数码递归轨迹的正反射

归纳变量是模型内部输入，归纳性质是实际对象公式，并已证明最终阶段对应。
前驱来自原图的任意内部集合轨迹；不抽取外部有限列表，也不归纳 Lean 自然数。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceNumerals PureSourceInfinity
open ReducedProofCodeSemantics
open _root_.YesMetaZFC.Automation RelationalTranslation
open ObjectNumeralTraceReflection (template)
set_option autoImplicit false
set_option maxHeartbeats 300000
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theorem numeralTraceAt_satisfies {bound free : SetContext} (env : Env 𝒩 bound free) (input : SetTerm bound free) :
    (ObjectNumeralTraceReflection.atInput ReducedProofPresentation.presentation.graph input).satisfies env ↔
      ∀ output, mem 𝒩 output (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (input.eval env) output →
        ∀ first, mem 𝒩 first (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (input.eval env) first →
        ∀ second, mem 𝒩 second (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 output second →
          ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend first (fun _ => second)) template.body) := by
  simp only [ObjectNumeralTraceReflection.atInput, forallNatural_satisfies, forallNumeral_satisfies,
    implication_satisfies, PureSourceNumeralSyntax.satisfies, provableCode_satisfies,
    formula_eval, Term.eval_weakenFree, ObjectNumeralReflection.map_prepend]
  rfl

theorem numeralTraceAt_agrees (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {input : 𝒩.Carrier .set} (hi : mem 𝒩 input (w 𝒩)) :
    (ObjectNumeralTraceReflection.atInput ReducedProofPresentation.presentation.graph (.fvar .here)).satisfies
      (templateEnv (.cons input .nil) : Env 𝒩 [] [.set]) ↔
    (ObjectNumeralTraceReflection.atInput ReducedProofPresentation.presentation.graph (.fvar .here)).satisfies
      (templateEnv (.cons input .nil) : Env (canonical h𝒩) [] [.set]) := by
  rw [numeralTraceAt_satisfies, numeralTraceAt_satisfies]
  apply forall_congr'; intro output
  change (mem 𝒩 output (w 𝒩) → _) ↔ (mem 𝒩 output (w (canonical h𝒩)) → _)
  rw [← omega_agrees h𝒩]
  apply imp_congr_right; intro ho
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hi ho)
  apply forall_congr'; intro first
  apply imp_congr_right; intro hf
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hi hf)
  apply forall_congr'; intro second
  apply imp_congr_right; intro hs
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 ho hs)
  exact instance_provability_agrees h𝒩 (fun i => by cases i <;> assumption) rfl template.body

/-- 原数码图的真值产生原证明谓词接受的数码实例证明，输入允许非标准。 -/
theorem numeral_trace_positive (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {input output first second : 𝒩.Carrier .set}
    (hi : mem 𝒩 input (w 𝒩)) (ho : mem 𝒩 output (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩))
    (hFirst : PureSourceNumeralSyntax.Graph 𝒩 input first) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 output second)
    (hg : PureSourceNumeralSyntax.Graph 𝒩 input output) :
    ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend first (fun _ => second)) template.body) := by
  let property : SetOpenFormula [.set] :=
    ObjectNumeralTraceReflection.atInput ReducedProofPresentation.presentation.graph (.fvar .here)
  have hAll : ∀ input, mem 𝒩 input (w 𝒩) → property.satisfies
      (templateEnv (.cons input .nil) : Env 𝒩 [] [.set]) := by
    apply PureSourceInduction.induction h𝒩 property .nil
    · exact fun _ hi => numeralTraceAt_agrees h𝒩 hi
    · apply (numeralTraceAt_satisfies _ _).mpr
      intro output ho hg first hf hFirst second hs hSecond
      obtain rfl := (PureSourceNumeralSyntax.zero_iff h𝒩 ho).mp hg
      exact numeral_trace_zero h𝒩 hf hs hFirst hSecond
    · intro input hi hProperty
      apply (numeralTraceAt_satisfies _ _).mpr
      intro output ho hg result hr hResult named hn hNamed
      obtain_dep ⟨previous, hp, hPrevious, rfl⟩ := (PureSourceNumeralSyntax.successor_iff h𝒩 hi ho).mp hg
      obtain_dep ⟨first, hf, hFirst⟩ := PureSourceNumeralSyntax.total h𝒩 hi
      obtain_dep ⟨second, hs, hSecond⟩ := PureSourceNumeralSyntax.total h𝒩 hp
      exact numeral_trace_step h𝒩 hi hp hf hs hFirst hSecond hr hn hResult hNamed
        ((numeralTraceAt_satisfies _ _).mp hProperty previous hp hPrevious first hf hFirst second hs hSecond)
  exact (numeralTraceAt_satisfies _ _).mp (hAll input hi) output ho hg first hf hFirst second hs hSecond

theorem numeral_trace_positive_derives : Derives intrinsic_zfc_theory []
    (ObjectNumeralReflection.forallNatural
      (ObjectNumeralTraceReflection.atInput ReducedProofPresentation.presentation.graph (.fvar .here)) : SetSentence) := by
  apply source_complete
  intro 𝒩 h𝒩 env
  apply (forallNatural_satisfies _ _).mpr
  intro input hi
  apply (numeralTraceAt_satisfies _ _).mpr
  intro output ho hg first hf hFirst second hs hSecond
  exact numeral_trace_positive h𝒩 hi ho hf hs hFirst hSecond hg

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalNumeralTraceReflection
