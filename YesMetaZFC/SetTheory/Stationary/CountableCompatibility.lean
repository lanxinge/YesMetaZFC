import YesMetaZFC.SetTheory.Stationary.CountableMeet
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 可数平稳塔的真实预稠密性与相容条件

相容性由同一秩截断塔中的实际共同加强见证；预稠密性使用原条件和原加强序。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ct_compatible_d / ct_compatible_m (ω V a b) in M using I :=
  ⟪∃ c, Ct_cond_d(ω, V, c) ∧ Ft_le_d(c, a) ∧ Ft_le_d(c, b)⟫

set_predicate Ct_predense_d / ct_predense_m (ω V D) in M using I :=
  ⟪∀ a, Ct_cond_d(ω, V, a) → ∃ b ∈ D, Ct_cond_d(ω, V, b) ∧ Ct_compatible_d(ω, V, a, b)⟫

/-- 已构造的完整条件载体是原预稠密判据的实际实例。 -/
theorem ct_predense_carrier_l {ω V Q : M.Domain} (carrier : Ct_carrier_d I ω V Q) :
    Ct_predense_d I ω V Q := by
  intro a ha
  obtain_dep ⟨_,U,_,union,_⟩ := ha.1
  exact_pack ⟨a,(carrier a).mpr ha,ha,a,ha,ft_le_refl_l union,ft_le_refl_l union⟩

end YesMetaZFC.SetTheory.Stationary
