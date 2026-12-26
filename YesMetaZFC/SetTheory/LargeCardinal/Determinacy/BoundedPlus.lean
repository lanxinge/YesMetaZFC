import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LRealPlus
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseMonotonicity
open scoped YesMetaZFC.Tactic.Slim

/-! # 一个固定 Woodin 坐标的互补树检验已足够

先从给定序列中取得稳定化的下标，再量化所有实数集。
选出的坐标与谓词无关，整列和上方可测基数仍用于证明 AD⁺。
同一坐标即可得到完整 DC，选择坐标时无需访问 A。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

namespace LargeCardinal

private noncomputable def lar_at_m (s : Sentence) {n} (A : Term n) : Formula 1 n :=
  (lar_assert_m s.formula).bind fun _ => A

@[simp] private theoremₛ lar_at_closed_l (s : Sentence) {n} (A : Term n) (ha : A.freeSupport = []) :
    (lar_at_m s A).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => ha) _).mpr
    (lar_assert_closed_l s.freeClosed)

private theoremₛ lar_at_sat_l (s : Sentence) {n} (ρ : Env M n) (A : Term n) :
    Formula.satisfies ρ (lar_at_m s A) ↔ (lar_model_l Z (A.eval ρ)).SatisfiesSentence s := by
  rw [lar_at_m,Formula.satisfies_bind]
  exact lar_assert_sat_l Z s.freeClosed _

set_predicate Bounded_plus_d / bounded_plus_m () bound in M using I, Z.1, Z, Axioms.ad_plus :=
  ⟪∃ ω B δ, Baire_d(ω,B) ∧ woodin_sat_l(δ) ∧
    ∀ A, A ⊆ B → tc_stage_sat_l(ω,δ,A) → lar_at_sat_l(A)⟫

set_predicate Bounded_plus_dc_d / bounded_plus_dc_m () bound in M using I, Z.1, Z, Axioms.ad_plus_dc :=
  ⟪∃ ω B δ, Baire_d(ω,B) ∧ woodin_sat_l(δ) ∧
    ∀ A, A ⊆ B → tc_stage_sat_l(ω,δ,A) → lar_at_sat_l(A)⟫

end LargeCardinal

noncomputable def Axioms.bounded_lar_ad_plus : Sentence :=
  Sentence.ofFormula bounded_plus_m bounded_plus_m_freeClosed

noncomputable def Axioms.bounded_lar_ad_plus_dc : Sentence :=
  Sentence.ofFormula bounded_plus_dc_m bounded_plus_dc_m_freeClosed

theoremₛ bounded_lar_ad_plus_axiom_sat_l : M.SatisfiesSentence Axioms.bounded_lar_ad_plus ↔
    ∃ ω B δ, Baire_d I ω B ∧ Woodin_d I δ ∧ ∀ A, M.MemberSubset A B → Tc_stage_d I ω δ A →
      (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  exact (Sentence.sat_at_l _ ρ).symm.trans (bounded_plus_sat_l Z ρ)

theoremₛ bounded_lar_ad_plus_dc_axiom_sat_l : M.SatisfiesSentence Axioms.bounded_lar_ad_plus_dc ↔
    ∃ ω B δ, Baire_d I ω B ∧ Woodin_d I δ ∧ ∀ A, M.MemberSubset A B → Tc_stage_d I ω δ A →
      (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus_dc := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  exact (Sentence.sat_at_l _ ρ).symm.trans (bounded_plus_dc_sat_l Z ρ)

namespace LargeCardinal
variable (CM : M.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)

theoremₛ wd_bounded_lar_ad_plus_l {ω η κ B} (seq : Wd_sequence_d J ω η)
    (bound : M.IsSetFunctionFromTo J η ω κ) (meas : Measurable_d J κ) (base : Baire_d J ω B) :
    ∃ m δ, M.mem m ω ∧ Rd_entry_d m δ η ∧
      ∀ A, M.MemberSubset A B → Tc_stage_d J ω δ A → (lar_model_l ZM A).SatisfiesSentence Axioms.ad_plus := by
  obtain ⟨m,mw,tail⟩ := wd_tc_eventual_l CM seq base
  obtain ⟨δ,_,row⟩ := bound.2.2 m mw
  exact ⟨m,δ,mw,row,fun A sub h => wd_tc_lar_ad_plus_l CM seq bound meas base
    ((tail m δ row (fun _ h => h) A sub).mp h)⟩

theoremₛ wd_bounded_lar_ad_plus_d :
    Definitional.Project.Derives ZFCWoodinMeasurable Axioms.bounded_lar_ad_plus := by
  apply wd_measured_complete_l
  rintro N z ⟨ω,η,κ,hw,seq,bound,meas⟩
  have zn := ZFC.models_zf_l z
  obtain ⟨B,base⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP zn)) zn hw
  obtain ⟨m,δ,_,row,all⟩ := wd_bounded_lar_ad_plus_l z seq bound meas base
  exact (bounded_lar_ad_plus_axiom_sat_l zn).mpr ⟨ω,B,δ,base,seq.woodin m δ row,all⟩

/-- 完整 DC 对任何实数集参数都成立，原来选出的同一坐标仍适用。 -/
theoremₛ wd_bounded_lar_ad_plus_dc_l {ω η κ B} (seq : Wd_sequence_d J ω η)
    (bound : M.IsSetFunctionFromTo J η ω κ) (meas : Measurable_d J κ) (base : Baire_d J ω B) :
    ∃ m δ, M.mem m ω ∧ Rd_entry_d m δ η ∧ ∀ A, M.MemberSubset A B → Tc_stage_d J ω δ A →
      (lar_model_l ZM A).SatisfiesSentence Axioms.ad_plus_dc := by
  obtain ⟨m,δ,mw,row,all⟩ := wd_bounded_lar_ad_plus_l CM seq bound meas base
  exact ⟨m,δ,mw,row,fun A sub h => (lar_ad_plus_dc_iff_l ZM base sub).mpr (all A sub h)⟩

theoremₛ wd_bounded_lar_ad_plus_dc_d :
    Definitional.Project.Derives ZFCWoodinMeasurable Axioms.bounded_lar_ad_plus_dc := by
  apply wd_measured_complete_l
  rintro N z ⟨ω,η,κ,hw,seq,bound,meas⟩
  have zn := ZFC.models_zf_l z
  obtain ⟨B,base⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP zn)) zn hw
  obtain ⟨m,δ,_,row,all⟩ := wd_bounded_lar_ad_plus_dc_l z seq bound meas base
  exact (bounded_lar_ad_plus_dc_axiom_sat_l zn).mpr ⟨ω,B,δ,base,seq.woodin m δ row,all⟩

end LargeCardinal
end YesMetaZFC.SetTheory
