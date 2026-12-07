import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Reduct
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.Arithmetic.PA.Induction
import YesMetaZFC.Model.FirstOrder.Morphism

/-! # 内部算术满足 Robinson 公理和带参数归纳 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder
open FirstOrder.FormalSystem.ProofT.ZFC
open PureFinalArithmetic (mem w z suc sum product)
open PureSourceNumerals (empty_spec successor_spec canonical empty_agrees successor_agrees)
open PureSourceInfinity (omega_project omega_agrees)
open PureSourceArithmetic (at_zero at_successor addition_agrees multiplication_agrees successor_value)
open Automation.ModelClosure (forall_close_iff valuesOfAssignment templateEnv_nil)
open Automation.RelationalTranslation (Expansion templateEnv mapValues openFormula openFormula_correct)
open Arithmetic (zero_l succ_l)
set_option autoImplicit false
attribute [local implicit_reducible] Expansion.model PureProjectEmbedding.reduct
universe u
local_alias "σ₀" => Logic.Arithmetic.signature_m
local_alias "τ" => Nonlogical.BasicSetTheory.signature
variable {N : Structure.{0,0,0,u} τ}

theorem q_models_m (h : Theory.Models N intrinsic_zfc_theory) :
    Theory.Models (reduct_m h) Logic.Arithmetic.Q.theory_m := by
  intro φ ax
  cases ax with
  | base k =>
    apply (forall_close_iff (Logic.Arithmetic.Q.template_m k)).mpr
    intro ρ
    let P := PureZFCModels.reduct_models h
    let R := _root_.YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
      (PureProjectEmbedding.reduct N)
    have K : R.Models _root_.YesMetaZFC.SetTheory.KP :=
      _root_.YesMetaZFC.SetTheory.ZF.modelsKP (PureModel.project_modelsZF P)
    have s (a : N.Carrier .set) : R.SuccessorOf (suc N a) a := by
      rw [successor_value h]
      exact PureNaturalInduction.succ_project P a
    cases k <;> simp only [Logic.Arithmetic.Q.template_m, Logic.Arithmetic.Robinson.template_m,
      Formula.satisfies, Logic.Arithmetic.zero_m, Logic.Arithmetic.succ_m, Logic.Arithmetic.add_m,
      Logic.Arithmetic.mul_m, Term.eval, Arguments.eval]
    · intro e
      let a := ρ.freeVal .here
      have t : suc N a.val = z N := congrArg Subtype.val e
      have p : mem N a.val (suc N a.val) := (s a.val).predecessor_mem
      exact empty_spec h a.val (t ▸ p)
    · intro e
      let a := ρ.freeVal .here
      let b := ρ.freeVal (.there .here)
      apply Subtype.ext
      have t : suc N a.val = suc N b.val := congrArg Subtype.val e
      exact _root_.YesMetaZFC.SetTheory.Structure.SuccessorOf.predecessor_eq K.1
        ((omega_project h).members_areOrdinals K a.val a.property) (s a.val) (t ▸ s b.val)
    · let a := ρ.freeVal .here
      rcases _root_.YesMetaZFC.SetTheory.Internal.omega_cases_eq_l K (omega_project h)
        (empty_spec h) a.property with e | ⟨b, hb, hs⟩
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr ⟨⟨b, hb⟩, Subtype.ext
          (_root_.YesMetaZFC.SetTheory.Structure.SuccessorOf.eq K.1 hs (s b))⟩
    · exact Subtype.ext (at_zero h .addition (ρ.freeVal .here).property)
    · exact Subtype.ext (at_successor h .addition (ρ.freeVal .here).property
        (ρ.freeVal (.there .here)).property)
    · exact Subtype.ext (at_zero h .multiplication (ρ.freeVal .here).property)
    · exact Subtype.ext (at_successor h .multiplication (ρ.freeVal .here).property
        (ρ.freeVal (.there .here)).property)

variable {M : Structure.{0,0,0,u} ℒ}

/-- 开放算术公式进入纯隶属语言，供分离模式读取。 -/
noncomputable def pure_form_m {Δ : SortContext σ₀} (φ : Formula σ₀ [] Δ) :=
  openFormula PureCompletedStage.interpretation (form_m φ)

theorem pure_form_sat_m (h : Theory.Models M PureModel.theory) {Δ : SortContext σ₀}
    (φ : Formula σ₀ [] Δ) (ρ : Env (reduct_m (PureZFCModels.models h)) [] Δ) :
    (pure_form_m φ).satisfies (templateEnv (mapValues PureCompletedStage.interpretation
        (vals_m (valuesOfAssignment ρ.freeVal)))) ↔ φ.satisfies ρ := by
  have e : env_m ρ = templateEnv (vals_m (valuesOfAssignment ρ.freeVal)) := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; rfl
  exact (openFormula_correct (PureCompletedStage.expansion h) (PureCompletedStage.realizes h)
    (form_m φ) _).trans (e ▸ form_sat_m ρ φ)

theorem pure_sentence_sat_m (h : Theory.Models M PureModel.theory) (φ : Sentence σ₀) :
    (pure_form_m φ).TrueIn M ↔ φ.TrueIn (reduct_m (PureZFCModels.models h)) := by
  simpa only [Formula.TrueIn, valuesOfAssignment, vals_m, mapValues,
    Automation.RelationalTranslation.mapSortValues, templateEnv_nil] using
    pure_form_sat_m h φ Env.empty

theorem pure_models_pa_m (h : Theory.Models M PureModel.theory) :
    Theory.Models (reduct_m (PureZFCModels.models h)) Logic.Arithmetic.PA.theory_m := by
  let N := (PureFinalTransfer.E h).model
  let hN := PureZFCModels.models h
  intro θ ax
  cases ax with
  | robinson ax => exact q_models_m hN _ ax
  | @induction Δ φ =>
    apply (forall_close_iff (Logic.Arithmetic.PA.induction_m φ)).mpr
    intro ρ
    apply (Arithmetic.induction_sat_m φ ρ).mpr
    rintro ⟨hz, hs⟩ x
    let I := PureCompletedStage.interpretation
    let η := mapValues I (vals_m (valuesOfAssignment ρ.freeVal))
    have sat (a : omega_l N) :
        (pure_form_m φ).satisfies (templateEnv (.cons (Carrier := M.Carrier) a.val η)) ↔
          φ.satisfies (ρ.pushFree a) :=
      pure_form_sat_m h φ (ρ.pushFree a)
    have H (a : N.Carrier .set) :
        mem N a (w N) ↔ PureModel.membership M a (PureNaturalInduction.omega h) :=
      (PureFinalArithmetic.mem_final h a (w N)).trans
        (Iff.of_eq (congrArg (PureModel.membership M a) (PureFinalArithmetic.omega_final h)))
    have ind := PureNaturalInduction.pure_induction h (pure_form_m φ) η (by
        have e := (sat (zero_l (reduct_m hN))).mpr hz
        change (pure_form_m φ).satisfies (templateEnv (.cons (Carrier := M.Carrier) (z N) η)) at e
        rwa [PureFinalArithmetic.zero_final h] at e) (by
        intro a ha haφ
        let b : omega_l N := ⟨a, (H a).mpr ha⟩
        have e := (sat (succ_l (ℳ := reduct_m hN) b)).mpr (hs b ((sat b).mp haφ))
        change (pure_form_m φ).satisfies (templateEnv (.cons (Carrier := M.Carrier) (suc N a) η)) at e
        rwa [PureFinalArithmetic.succ_final h] at e)
    exact (sat x).mp (ind x.val ((H x.val).mp x.property))

/-- 从原模型的算术约化到规范重扩张，底点恒等，只有 ω 的闭性证据改变。 -/
noncomputable def canonical_iso_m (h : Theory.Models N intrinsic_zfc_theory) :
    Str_iso (reduct_m h) (reduct_m (PureZFCModels.models (PureZFCModels.reduct_models h))) where
  map _ a := ⟨a.val, omega_agrees h ▸ a.property⟩
  function_eq f v := by
    cases f with
    | zero => cases v; exact Subtype.ext (empty_agrees h)
    | succ => cases v with | cons a v => cases v; exact Subtype.ext (successor_agrees h a.val)
    | add =>
      cases v with | cons a v => cases v with | cons b v =>
        cases v
        exact Subtype.ext (addition_agrees h a.property b.property)
    | mul =>
      cases v with | cons a v => cases v with | cons b v =>
        cases v
        exact Subtype.ext (multiplication_agrees h a.property b.property)
  map_injective _ _ _ e := Subtype.ext (congrArg (fun a : omega_l (canonical h) => a.val) e)
  relation_iff r := nomatch r
  inverse _ a := ⟨a.val, (omega_agrees h).symm ▸ a.property⟩
  left_inv _ _ := rfl
  right_inv _ _ := rfl

theorem pa_models_m (h : Theory.Models N intrinsic_zfc_theory) :
    Theory.Models (reduct_m h) Logic.Arithmetic.PA.theory_m :=
  ((canonical_iso_m h).toStr_emb.models_iff
    (fun s a => ⟨(canonical_iso_m h).inverse s a, (canonical_iso_m h).right_inv s a⟩) _).mpr
    (pure_models_pa_m (PureZFCModels.reduct_models h))

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
