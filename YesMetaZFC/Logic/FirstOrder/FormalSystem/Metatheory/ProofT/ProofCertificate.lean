import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.AxiomPresentation

/-!
# 使用显式公理证书的有限推导

本层保留既有 Hilbert 核的全部规则，包括 free strengthening 与统一 free 替换。
理论公理行只携带 `AxiomPresentation.Certificate`，其可靠性由重放时的
`sound` 定理提供。双向转换证明说明没有因为更换公理行格式而缩小可证句子集。
这些仍是结构证书；自然数编解码和对象层正负表示不由本模块假定。
-/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT

open Nonlogical.BasicSetTheory QuineEncoding.SyntaxCoding

set_option autoImplicit false

universe u v w x

/-- 与普通推导规则同形、但使用显式公理数据的有限证书。 -/
inductive ProofCertificate {σ : Signature.{u, v, w}} {T : Theory σ} (axioms : AxiomPresentation T) :
    (free : SortContext σ) → OpenFormula σ free → Type (max u v w) where
  | logical_axiom {free : SortContext σ} {formula : OpenFormula σ free}
      (certificate : HilbertBaseAxiom σ formula) :
      ProofCertificate axioms free formula
  | theory_axiom {free : SortContext σ} (certificate : axioms.Certificate) :
      ProofCertificate axioms free (Formula.fromSentence (axioms.sentence certificate))
  | modus_ponens {free : SortContext σ} {antecedent consequent : OpenFormula σ free}
      (premise : ProofCertificate axioms free antecedent)
      (implication : ProofCertificate axioms free (.imp antecedent consequent)) :
      ProofCertificate axioms free consequent
  | forall_generalization {free : SortContext σ} {sort : σ.SortSymbol}
      {formula : OpenFormula σ (sort :: free)}
      (premise : ProofCertificate axioms (sort :: free) formula) :
      ProofCertificate axioms free (formula.forallFreeTop sort)
  | free_strengthening {free : SortContext σ} {sort : σ.SortSymbol}
      {formula : OpenFormula σ free}
      (premise : ProofCertificate axioms (sort :: free) (formula.weakenFree sort)) :
      ProofCertificate axioms free formula
  | free_substitution {sourceFree targetFree : SortContext σ}
      (substitution : VariableSubstitution σ sourceFree [] targetFree)
      {formula : OpenFormula σ sourceFree}
      (premise : ProofCertificate axioms sourceFree formula) :
      ProofCertificate axioms targetFree (formula.substituteFree substitution)

namespace ProofCertificate

/-- 重放证书，只在公理行调用公理表示的可靠性定理。 -/
noncomputable def replay {σ : Signature.{u, v, w}} {T : Theory σ} {axioms : AxiomPresentation T}
    {free : SortContext σ} {formula : OpenFormula σ free} :
    ProofCertificate axioms free formula → HilbertDerivation T free formula
  | .logical_axiom certificate => .logical_axiom certificate
  | .theory_axiom certificate => .theory_axiom (axioms.sound certificate)
  | .modus_ponens premise implication => .modus_ponens premise.replay implication.replay
  | .forall_generalization premise => .forall_generalization premise.replay
  | .free_strengthening premise => .free_strengthening premise.replay
  | .free_substitution substitution premise => .free_substitution substitution premise.replay

/-- 每个普通推导都有同一结论的显式公理证书推导。 -/
theorem complete {σ : Signature.{u, v, w}} {T : Theory σ} (axioms : AxiomPresentation T)
    {free : SortContext σ} {formula : OpenFormula σ free}
    (proof : HilbertDerivation T free formula) :
    Nonempty (ProofCertificate axioms free formula) := by
  induction proof with
  | logical_axiom certificate => exact ⟨.logical_axiom certificate⟩
  | theory_axiom hTheory =>
      obtain_dep ⟨certificate, hCertificate⟩ := axioms.complete hTheory
      cases hCertificate
      exact ⟨.theory_axiom certificate⟩
  | modus_ponens _ _ ihPremise ihImplication =>
      obtain ⟨premise⟩ := ihPremise
      obtain ⟨implication⟩ := ihImplication
      exact ⟨.modus_ponens premise implication⟩
  | forall_generalization _ ih =>
      obtain ⟨premise⟩ := ih
      exact ⟨.forall_generalization premise⟩
  | free_strengthening _ ih =>
      obtain ⟨premise⟩ := ih
      exact ⟨.free_strengthening premise⟩
  | free_substitution substitution _ ih =>
      obtain ⟨premise⟩ := ih
      exact ⟨.free_substitution substitution premise⟩

/-- 证书存在性与原始可证性完全相同，适用于任意 free 上下文。 -/
theorem nonempty_iff_provable {σ : Signature.{u, v, w}} {T : Theory σ} (axioms : AxiomPresentation T)
    {free : SortContext σ} (formula : OpenFormula σ free) :
    Nonempty (ProofCertificate axioms free formula) ↔ Provable T formula := by
  constructor
  · rintro ⟨certificate⟩
    exact ⟨certificate.replay⟩
  · rintro ⟨proof⟩
    exact complete axioms proof

end ProofCertificate

/-- 可独立传递的闭证明证书，同时保存其实际结论。 -/
structure ClosedProofCertificate {σ : Signature.{u, v, w}} {T : Theory σ} (axioms : AxiomPresentation T) where
  conclusion : Sentence σ
  proof : ProofCertificate axioms [] conclusion

namespace ClosedProofCertificate

/-- 用给定的可计算句子编码比较闭证书的结论与目标。 -/
noncomputable def check_with_l {σ : Signature.{u, v, w}} {T : Theory σ} {axioms : AxiomPresentation T}
    {C : Type x} [DecidableEq C] (certificate : ClosedProofCertificate axioms)
    (encode : Sentence σ → C) (s : Sentence σ) : Bool :=
  decide (encode certificate.conclusion = encode s)

theorem check_with_iff_l {σ : Signature.{u, v, w}} {T : Theory σ} {axioms : AxiomPresentation T}
    {C : Type x} [DecidableEq C] {encode : Sentence σ → C} (inj : Function.Injective encode)
    (certificate : ClosedProofCertificate axioms) (s : Sentence σ) :
    certificate.check_with_l encode s = true ↔ certificate.conclusion = s := by
  simp only [check_with_l, decide_eq_true_eq]
  exact ⟨fun h => inj h, congrArg encode⟩

theorem check_with_sound_l {σ : Signature.{u, v, w}} {T : Theory σ} {axioms : AxiomPresentation T}
    {C : Type x} [DecidableEq C] {encode : Sentence σ → C} (inj : Function.Injective encode)
    {certificate : ClosedProofCertificate axioms} {s : Sentence σ}
    (h : certificate.check_with_l encode s = true) : Derives T [] s := by
  have eq := (check_with_iff_l inj certificate s).mp h
  cases eq
  exact ⟨certificate.proof.replay⟩

theorem check_with_complete_l {σ : Signature.{u, v, w}} {T : Theory σ} (axioms : AxiomPresentation T)
    {C : Type x} [DecidableEq C] (encode : Sentence σ → C) {s : Sentence σ}
    (h : Derives T [] s) : ∃ c : ClosedProofCertificate axioms, c.check_with_l encode s = true := by
  obtain ⟨proof⟩ := h
  obtain ⟨c⟩ := ProofCertificate.complete axioms proof
  exact ⟨⟨s, c⟩, by simp [check_with_l]⟩

/-- 以 Quine 语法码检查 FormalSystem 的闭证书结论。 -/
noncomputable def check {T : SetTheory} {axioms : AxiomPresentation T}
    (certificate : ClosedProofCertificate axioms) (formula : SetSentence) : Bool :=
  certificate.check_with_l formula_code formula

@[simp] theorem check_eq_true_iff {T : SetTheory} {axioms : AxiomPresentation T}
    (certificate : ClosedProofCertificate axioms) (formula : SetSentence) :
    certificate.check formula = true ↔ certificate.conclusion = formula :=
  check_with_iff_l (fun _ _ h => formula_code_injective h) certificate formula

theorem check_sound {T : SetTheory} {axioms : AxiomPresentation T}
    {certificate : ClosedProofCertificate axioms} {formula : SetSentence}
    (hChecked : certificate.check formula = true) : Derives T [] formula :=
  check_with_sound_l (fun _ _ h => formula_code_injective h) hChecked

theorem check_complete {T : SetTheory} (axioms : AxiomPresentation T)
    {formula : SetSentence} (hFormula : Derives T [] formula) :
    ∃ certificate : ClosedProofCertificate axioms, certificate.check formula = true :=
  check_with_complete_l axioms formula_code hFormula

end ClosedProofCertificate
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
