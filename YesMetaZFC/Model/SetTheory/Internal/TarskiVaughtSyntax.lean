import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 完整内部赋值上的 Tarski–Vaught 条件

量化全部内部公式码及全部 ω→N 赋值，要求大结构中的存在见证可取在 N 中。
这里已经不限制赋值列外为固定基点。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Stv_d (ω c X C N : M.Domain) : Prop := ∀ a i f,
  M.mem a C → M.mem i ω → M.IsSetFunctionFromTo I f ω N →
    (∃ x g, M.mem x X ∧ Senv_update_d I f i x g ∧ Satisfies_d I ω c a g) →
      ∃ x g, M.mem x N ∧ Senv_update_d I f i x g ∧ Satisfies_d I ω c a g

private set_predicate Tv_wit_d / tv_wit_m (ω c A a i f) in M using I :=
  ⟪∃ x g, x ∈ A ∧ senv_update_sat_l(f, i, x, g) ∧ satisfies_sat_l(ω, c, a, g)⟫

set_predicate Stv_check_d / stv_m (ω c X C N) in M using I satisfies stv_read_l :=
  ⟪∀ a ∈ C, ∀ i ∈ ω, ∀ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, N) →
    tv_wit_sat_l(ω, c, X, a, i, f) → tv_wit_sat_l(ω, c, N, a, i, f)⟫

theoremₛ stv_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω c X C N : Term d) :
    Formula.satisfies ρ (stv_m (𝒞 := 𝒞) ω c X C N) ↔
      Stv_d I (ω.eval ρ) (c.eval ρ) (X.eval ρ) (C.eval ρ) (N.eval ρ) := by
  simp only [stv_read_l I hE, Stv_check_d, Stv_d, Tv_wit_d]
  exact ⟨fun h a i f ha hi hf => h a ha i hi f hf, fun h a ha i hi f hf => h a i f ha hi hf⟩

end YesMetaZFC.SetTheory.Internal
