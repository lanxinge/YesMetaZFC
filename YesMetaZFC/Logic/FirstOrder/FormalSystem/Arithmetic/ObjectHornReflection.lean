import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralQuantifiers
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProjection

/-! # Horn 图反射的公共公式骨架 -/
namespace YesMetaZFC.Automation.ObjectHornReflection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 第二槽不参与图，供公共双参数同余接口使用。 -/
noncomputable defₛ template (rules : List ObjectHorn.Rule) : ProofT.FormulaTemplate.Binary :=
  ⟨ObjectHorn.condition rules vₘ[.here]⟩

theoremₛ template_apply (rules) {bound free} (row other : SetTerm bound free) :
    template rules row other = ObjectHorn.condition rules row := by
  unfold template ProofT.FormulaTemplate.apply_two ProofT.FormulaTemplate.instantiate
  dsimp only
  simp only [ObjectHorn.condition, ObjectTrace.condition_substituteMapped, Term.substituteMapped]
  rfl

noncomputable defₛ atRow .. (graph : ProofT.Delta0ProofGraph)
    (rules row) : SetFormula bound free :=
  forallNumeral row ((NaturalProofPresentation.graph graph).provability
    (ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node (fun _ => vₘ[.here]) (template rules).body))

noncomputable defₛ onNaturals (graph rules) : SetSentence :=
  forallNatural (ObjectHorn.condition rules vₘ[.here] ⟶ₘ atRow graph rules vₘ[.here])

noncomputable defₛ naturals {free} {n} (inputs : Fin n → SetOpenTerm free) : SetOpenFormula free :=
  ObjectHorn.allOf (List.ofFn (fun i => inputs i ∈ₘ ωₘ))
noncomputable defₛ bounds {free} (rule : ObjectHorn.Rule) (inputs : Fin rule.arity → SetOpenTerm free) : SetOpenFormula free :=
  ObjectHorn.allOf (List.ofFn (fun i => inputs i ∈ₘ Sₘ(rule.head.term inputs)))

noncomputable defₛ guards {free} (rule inputs) : SetOpenFormula free :=
  ObjectHorn.allOf (rule.guards.map (fun guard => guard.1.term inputs ∈ₘ guard.2.term inputs))
noncomputable defₛ premises {free} (rules rule inputs) : SetOpenFormula free :=
  ObjectHorn.allOf (rule.premises.map (fun premise => ObjectHorn.condition rules (premise.term inputs)))

noncomputable defₛ getAt {bound free} (graph)
    (index : SetTerm bound free) : SetFormula bound free :=
  let row := ProofT.IntrinsicQuotation.node 1 [vₘ[.there .here] ,
    (index.weakenFree SetSort.set).weakenFree SetSort.set, vₘ[.here]]
  forallNatural (forallNatural (ObjectHorn.condition ObjectProjection.rules row ⟶ₘ atRow graph ObjectProjection.rules row))

end YesMetaZFC.Automation.ObjectHornReflection
