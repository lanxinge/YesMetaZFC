import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ProofCertificate
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.SetTheory.Axioms.ZF
import YesMetaZFC.SetTheory.Definitional.Project.Derivation

/-! # 原 Project ZF 的可计算结构化证明证书

公理行指明 ZF 固定公理或给出分离、收集的实际公式。
整棵证明树在原纯隶属签名和原公理像下重放。
-/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZF
open _root_.YesMetaZFC.SetTheory _root_.YesMetaZFC.SetTheory.Definitional
open Project (UnarySchema BinarySchema fo_sentence fo_theory)

/-- 原 ZF 的公理分支及其语法参数。 -/
inductive ZFAxiomCertificate where
  | extensionality
  | emptySet
  | pairing
  | union
  | powerSet
  | infinity
  | foundation
  | separation {n : Nat} (φ : UnarySchema n)
  | collection {n : Nat} (φ : BinarySchema n)

namespace ZFAxiomCertificate

noncomputable def sentence : ZFAxiomCertificate → Project.Sentence
  | .extensionality => Axioms.extensionality
  | .emptySet => Axioms.emptySet
  | .pairing => Axioms.pairing
  | .union => Axioms.union
  | .powerSet => Axioms.powerSet
  | .infinity => Axioms.infinity
  | .foundation => Axioms.foundation
  | .separation φ => Axioms.Schema.separation φ
  | .collection φ => Axioms.Schema.collection φ

theorem sound (c : ZFAxiomCertificate) : SetTheory.ZF c.sentence := by
  cases c with
  | extensionality => exact .extensionality
  | emptySet => exact .emptySet
  | pairing => exact .pairing
  | union => exact .union
  | powerSet => exact .powerSet
  | infinity => exact .infinity
  | foundation => exact .foundation
  | separation φ => exact .separation φ
  | collection φ => exact .collection φ

theorem complete {s : Project.Sentence} (h : SetTheory.ZF s) :
    ∃ c : ZFAxiomCertificate, c.sentence = s := by
  cases h with
  | extensionality => exact ⟨.extensionality, rfl⟩
  | emptySet => exact ⟨.emptySet, rfl⟩
  | pairing => exact ⟨.pairing, rfl⟩
  | union => exact ⟨.union, rfl⟩
  | powerSet => exact ⟨.powerSet, rfl⟩
  | infinity => exact ⟨.infinity, rfl⟩
  | foundation => exact ⟨.foundation, rfl⟩
  | separation φ => exact ⟨.separation φ, rfl⟩
  | collection φ => exact ⟨.collection φ, rfl⟩

end ZFAxiomCertificate

/-- 公理证书恰好覆盖原 Project ZF 的纯语言公理像。 -/
noncomputable def zf_axiom_presentation_l : AxiomPresentation (fo_theory SetTheory.ZF) where
  Certificate := ZFAxiomCertificate
  sentence := fun c => fo_sentence c.sentence
  sound := fun c => ⟨c.sentence, c.sound, rfl⟩
  complete := by
    rintro _ ⟨s, h, rfl⟩
    obtain ⟨c, hc⟩ := ZFAxiomCertificate.complete h
    exact ⟨c, congrArg fo_sentence hc⟩

noncomputable abbrev ZFClosedProofCertificate := ClosedProofCertificate zf_axiom_presentation_l

open Automation.SyntaxNatCoding (formula_encode formula_encode_injective)

/-- 核对结构证书的实际结论与目标 Project 闭句。 -/
noncomputable def zf_certificate_check_l (c : ZFClosedProofCertificate)
    (s : Project.Sentence) : Bool :=
  c.check_with_l (formula_encode pure_symbols_l) (fo_sentence s)

theorem zf_certificate_sound_l {c : ZFClosedProofCertificate}
    {s : Project.Sentence} (h : zf_certificate_check_l c s = true) : Project.Derives SetTheory.ZF s :=
  ClosedProofCertificate.check_with_sound_l (formula_encode_injective pure_symbols_l) h

theorem zf_derives_iff_certificate_l (s : Project.Sentence) :
    Project.Derives SetTheory.ZF s ↔
      ∃ c : ZFClosedProofCertificate, zf_certificate_check_l c s = true :=
  ⟨ClosedProofCertificate.check_with_complete_l zf_axiom_presentation_l (formula_encode pure_symbols_l),
    fun ⟨_, h⟩ => zf_certificate_sound_l h⟩

/-- 原 ZF 的语义蕴涵恰由原公理上的闭证书刻画。 -/
theorem zf_entails_iff_certificate_l (s : Project.Sentence) :
    SetTheory.SemanticallyEntails.{0} SetTheory.ZF s ↔
      ∃ c : ZFClosedProofCertificate, zf_certificate_check_l c s = true :=
  (Project.FirstOrderSemantics.entails_iff_derives_l
    (Derives.theory_axiom ⟨Axioms.extensionality, .extensionality, rfl⟩)).trans
      (zf_derives_iff_certificate_l s)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZF
