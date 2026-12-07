import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 规范自然数码上的统一满足关系

自然数码通过唯一解码接入原内部满足关系。原 Project 公式可直接编译到这一
接口，语义对应对全部实际编码结构成立。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sc_sat_d / sc_sat_m (ω c z f) in M using I satisfies sc_sat_formula_l :=
  ⟪∃ a, sc_num_sat_l(ω, a, z) ∧ satisfies_sat_l(ω, c, a, f)⟫


theorem sc_sat_decode_l (hZF : M.Models ZF) {ω c z a f} (hω : M.IsOmega ω) (ha : Sc_num_d I ω a z) :
    Sc_sat_d I ω c z f ↔ Satisfies_d I ω c a f := by
  refine ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨a, ha, h⟩⟩
  exact sc_num_injective_l I hZF hω hb ha ▸ h

/-- 给定原公式和实际模型参数，自动生成自然数码、赋值及精确真值等价。 -/
theorem source_nat_satisfaction_l (hZF : M.Models ZF) {ω c X R} (hω : M.IsOmega ω)
    (hM : Smdl_d I c X R) {d} (φ : Formula 1 d) (hφ : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := R) hM.2.1) d) : ∃ z E f,
      M.mem z ω ∧ M.IsFunctionSpace I E ω X ∧ M.mem f E ∧
        (Sc_sat_d I ω c z f ↔ Formula.satisfies ρ φ) := by
  obtain_dep ⟨a, E, f, ⟨n, F, k, ha⟩, hE, hf, hs⟩ := source_satisfaction_l I hZF hω hM φ hφ ρ
  obtain ⟨z, hz⟩ := sc_num_exists_l I hZF hω ha
  exact_pack ⟨z, E, f, sc_num_natural_l I hZF hω hz, hE, hf, (sc_sat_decode_l I hZF hω hz).trans hs⟩

end YesMetaZFC.SetTheory.Internal
