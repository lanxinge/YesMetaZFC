import YesMetaZFC.SetTheory.InnerModel.Relative.LarChoice
import YesMetaZFC.SetTheory.InnerModel.Relative.LarAssertion
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
open scoped YesMetaZFC.Tactic.Slim

/-! # 实数集参数相对模型中的完整依赖选择

逐个参数的内部等价只需 ZF。若背景满足实数依赖选择，则每个
L(A, ℝ) 都满足完整 DC。最后给出背景为 ZFC 时的原语言推导。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project Descriptive InnerModel InnerModel.Relative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Lar_real_set_d / lar_real_set_m (A) in M using J :=
  ⟪∃ ω B, Baire_d(ω,B) ∧ A ⊆ B⟫

/-- 这里 A 只需是实数集，实数域由背景模型给出。 -/
noncomputable def Axioms.lar_dc : Sentence :=
  lar_all_s (lar_real_set_m .newest) (lar_real_set_m_freeClosed _ rfl) Axioms.dc_axiom

theoremₛ lar_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.lar_dc ↔
      ∀ A, Lar_real_set_d I A → (lar_model_l Z A).SatisfiesSentence Axioms.dc_axiom :=
  lar_all_sat_l Z (lar_real_set_m_freeClosed .newest rfl) Axioms.dc_axiom
    (fun ρ => lar_real_set_sat_l I Z.1 ρ .newest)

/-- 逐个参数的内部等价。两个选择原则都在同一个 L(A, ℝ) 中解释。 -/
noncomputable def Axioms.lar_dc_internal : Sentence :=
  lar_all_s (lar_real_set_m .newest) (lar_real_set_m_freeClosed _ rfl)
    (Sentence.equiv Axioms.dc_axiom Axioms.dc_real)

theoremₛ lar_dc_internal_sat_l :
    M.SatisfiesSentence Axioms.lar_dc_internal ↔ ∀ A, Lar_real_set_d I A →
      ((lar_model_l Z A).SatisfiesSentence Axioms.dc_axiom ↔
        (lar_model_l Z A).SatisfiesSentence Axioms.dc_real) :=
  (lar_all_sat_l Z (lar_real_set_m_freeClosed .newest rfl)
    (Sentence.equiv Axioms.dc_axiom Axioms.dc_real) (R := Lar_real_set_d I)
    (fun ρ => lar_real_set_sat_l I Z.1 ρ .newest)).trans
      (forall_congr' fun _ => imp_congr_right fun _ => Sentence.equiv_sat_l _ _)

theoremₛ lar_dc_internal_d : Definitional.Project.Derives ZF Axioms.lar_dc_internal := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.extensionality,rfl⟩)
  intro N z
  apply (lar_dc_internal_sat_l z).mpr
  rintro A ⟨ω,B,base,sub⟩
  exact lar_dc_iff_real_l z base sub

include Z in
theoremₛ lar_dc_background_l (dc : M.SatisfiesSentence Axioms.dc_real) :
    M.SatisfiesSentence Axioms.lar_dc := by
  apply (lar_dc_axiom_sat_l Z).mpr
  rintro A ⟨ω,B,base,sub⟩
  exact lar_dc_of_dcr_l Z base sub ((dc_real_at_l Z base).mp dc)

/-- ZFC 证明任意实数集 A 都给出满足完整 DC 的相对模型。 -/
theoremₛ lar_dc_d : Definitional.Project.Derives ZFC Axioms.lar_dc := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.zf .extensionality,rfl⟩)
  intro N z
  have zn := ZFC.models_zf_l z
  apply (lar_dc_axiom_sat_l zn).mpr
  rintro A ⟨ω,B,base,sub⟩
  exact lar_dc_l zn z base sub

end YesMetaZFC.SetTheory
