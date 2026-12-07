import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Order
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.CodedType
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.Numeral
import YesMetaZFC.SetTheory.FunctionConstruction

/-! # 原始递归程序的实际内部集合函数图 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open Logic.Arithmetic.PrimitiveRecursive (code_m graph_m eval_l)
open Arithmetic.PrimitiveRecursive (relation_l graph_sat_m exists_unique_m unique_m numeral_m)
open PureFinalArithmetic (mem w z)
open PureFinalTransfer (E)
open PureSourceCoding (numeral)
open Automation.RelationalTranslation (openFormula openFormula_correct templateEnv)
open _root_.YesMetaZFC.SetTheory (ZF)
open _root_.YesMetaZFC.SetTheory.Definitional (ClosedFormula)
open _root_.YesMetaZFC.SetTheory.Definitional.Project (BinarySchema)
open _root_.YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics (reduct)
open _root_.YesMetaZFC.SetTheory.Definitional.Project.FromFirstOrder (translate correct)
open _root_.YesMetaZFC.SetTheory.Internal
  (Omega_std_d Sc_sat_d num_members_l ct_realize_std_l)
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
  Automation.RelationalTranslation.Expansion.model reduct
universe u
local_alias "σ₀" => Logic.Arithmetic.signature_m
local_alias "τ" => Nonlogical.BasicSetTheory.signature
variable {M : Structure.{0,0,0,u} ℒ}

/-- 在原模型内部取真正的 ω 到 ω 的函数；全部内部输入遵守算术程序图。 -/
theorem program_graph_m (h : Theory.Models M PureModel.theory) (c : code_m) :
    let N := (E h).model
    let R := reduct M
    let I := PureKuratowskiProject.interpretation h
    ∃ G, R.IsSetFunctionFromTo I G (w N) (w N) ∧
      ∀ a b : omega_l N, R.PairMember I a.val b.val G ↔
        relation_l (ℳ := reduct_m (PureZFCModels.models h)) c a b := by
  intro N R I
  let Z := PureModel.project_modelsZF h
  let A := reduct_m (PureZFCModels.models h)
  let PA := pure_models_pa_m h
  let φ : OpenFormula σ₀ [.num, .num] := graph_m c (.fvar (.there .here)) (.fvar .here)
  let ψ : OpenFormula τ [.set, .set] := .conj (omega_guard_m (.fvar .here)) (form_m φ)
  let θ : OpenFormula ℒ [.set, .set] := openFormula PureCompletedStage.interpretation ψ
  let P : BinarySchema 0 := ⟨translate (b := []) (f := [.set, .set]) (d := 2)
    (fun v => nomatch v) (fun v => v.position) θ⟩
  let ρ := PureSeparation.parameterEnv (ℳ := M) .nil (z N)
  have spec (a b : R.Domain) : P.denote ρ a b ↔ mem N b (w N) ∧
      (form_m φ).satisfies (templateEnv (.cons b (.cons a .nil) : Values N.Carrier [.set,.set])) := by
    let v : Values M.Carrier [_root_.YesMetaZFC.SetTheory.SetSort.set,
        _root_.YesMetaZFC.SetTheory.SetSort.set] := .cons b (.cons a .nil)
    change ClosedFormula.denote (M := R) P.code ((ρ.push a).push b).bound ↔ _
    rw [← PureSeparation.parameter_cons, ← PureSeparation.parameter_cons]
    have e := correct Z.1 θ (fun i => nomatch i) (fun i => i.position)
      (templateEnv v) (PureSeparation.parameterEnv v (z N)).bound
      (fun i => nomatch i) (PureSeparation.parameter_lookup v (z N))
    have e' := openFormula_correct (PureCompletedStage.expansion h) (PureCompletedStage.realizes h)
      ψ (.cons b (.cons a .nil))
    exact e.trans e'
  have read (a b : omega_l N) : P.denote ρ a.val b.val ↔ relation_l (ℳ := A) c a b := by
    let η : Env A [] [.num,.num] := (Env.empty.pushFree a).pushFree b
    have e : env_m η = templateEnv (.cons b.val (.cons a.val .nil)) := by
      apply Env.ext
      · intro s i; cases i
      · intro s i
        cases i with
        | here => rfl
        | there i => cases i with | here => rfl | there i => cases i
    have t := form_sat_m η φ
    rw [e] at t
    have e' := t.trans (graph_sat_m c η (.fvar (.there .here)) (.fvar .here))
    exact (spec a.val b.val).trans ⟨fun p => e'.mp p.2, fun p => ⟨b.property, e'.mpr p⟩⟩
  obtain_dep ⟨G, hG, hg⟩ := ZF.exists_setFunctionFromTo_of_denote Z I P ρ
    (source := w N) (target := w N) (by
      intro x hx
      obtain_dep ⟨y, hy, _⟩ := exists_unique_m PA c ⟨x, hx⟩
      exact ⟨y.val, (read ⟨x, hx⟩ y).mpr hy⟩) (by
      intro x hx y q hy hq
      let b : omega_l N := ⟨y, ((spec x y).mp hy).1⟩
      let d : omega_l N := ⟨q, ((spec x q).mp hq).1⟩
      exact congrArg Subtype.val (unique_m PA c ((read ⟨x, hx⟩ b).mp hy) ((read ⟨x, hx⟩ d).mp hq)))
    (fun x y _ p => ((spec x y).mp p).1)
  exact ⟨G, hG, fun a b => (hg a.val b.val).trans
    (⟨fun p => (read a b).mp p.2, fun p => ⟨a.property, (read a b).mpr p⟩⟩)⟩

/-- 由一个实际的原始递归程序产生的数码公式族，其标准有限可满足性给出同一赋值。 -/
theorem program_type_realize_m (h : Theory.Models M PureModel.theory) (p : code_m)
    (c F : PureModel.Carrier M) :
    let N := (E h).model
    let R := reduct M
    let I := PureKuratowskiProject.interpretation h
    ¬ Omega_std_d (M := R) (w N) →
    (∀ n : Nat, ∃ f, R.mem f F ∧
      ∀ k < n, Sc_sat_d I (w N) c (numeral N (eval_l p k)) f) →
    ∃ f, R.mem f F ∧ ∀ k : Nat, Sc_sat_d I (w N) c (numeral N (eval_l p k)) f := by
  intro N R I nonstandard finite
  let Z := PureModel.project_modelsZF h
  let K := ZF.modelsKP Z
  let A := reduct_m (PureZFCModels.models h)
  have ω : R.IsOmega (w N) := (PureFinalArithmetic.omega_final h).symm ▸ PureNaturalInduction.omega_project h
  obtain_dep ⟨G, gf, ge⟩ := program_graph_m h p
  have edge (k : Nat) : R.PairMember I (numeral N k) (numeral N (eval_l p k)) G := by
    have e := (ge (Arithmetic.Numeral.value_l (ℳ := A) k)
      (Arithmetic.Numeral.value_l (ℳ := A) (eval_l p k))).mpr (numeral_m (pure_models_pa_m h) p k)
    simpa only [numeral_val_m] using e
  obtain_dep ⟨f, hf, all⟩ := ct_realize_std_l I K (ZF.separates_l Z) ω nonstandard (by
    rintro d ⟨n, hn⟩
    obtain_dep ⟨f, hf, ht⟩ := finite n
    refine ⟨f, hf, fun i hi a e => ?_⟩
    obtain_dep ⟨k, hk⟩ := (num_members_l K.1 hn).mp hi
    have q := (PureStandardCut.std_num_iff_m h k.val).mp hk
    have v := gf.1.2 i a (numeral N (eval_l p k.val)) e (q.symm ▸ edge k.val)
    exact v.symm ▸ ht k.val k.isLt)
  exact ⟨f, hf, fun k => all (numeral N k)
    ⟨k, (PureStandardCut.std_num_iff_m h k).mpr rfl⟩ _ (edge k)⟩

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
