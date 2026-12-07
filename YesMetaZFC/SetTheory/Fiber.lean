import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Tactic.ObtainDep

/-! # 可定义纤维的集合函数

对参数化二元公式逐参数分离，再以替换构造到幂集的内部函数图。
此接口统一服务于小纤维覆盖与泛型二元函数的实数截面。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable {n : Nat} (φ : BinarySchema n) in
set_predicate Fiber_d / fiber_m[φ] (e:env[n] X i D) in M using φ :=
  ⟪∀ x, x ∈ D ↔ x ∈ X ∧ Formula.satisfies_related_iff(e, i, x)⟫

namespace ZF

/-- 每个参数的精确纤维自动组成一个模型内的集合函数。 -/
theorem fiber_function_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n) (A X : M.Domain) :
    ∃ P, M.IsPowerSetOf P X ∧ ∃ f, M.IsSetFunctionFromTo I f A P ∧
      ∀ i D, M.PairMember I i D f ↔ M.mem i A ∧
        ∀ x, M.mem x D ↔ M.mem x X ∧ φ.denote ρ i x := by
  let ψ : BinarySchema (n + 1) := {
    code := closedₛ fiber_m φ (Definitional.TermVector.boundParameters n 3) (.bound 2) (.bound 1) .newest }
  have hψ i D : ψ.denote (ρ.push X) i D ↔
      ∀ x, M.mem x D ↔ M.mem x X ∧ φ.denote ρ i x := by
    simp only [schema_eval, ψ, fiber_sat_l, Fiber_d, Definitional.TermVector.evalEnv_boundParameters_three]
    rfl
  obtain ⟨P, hP⟩ := exists_powerSet hZF X
  obtain_dep ⟨f, hf, he⟩ := exists_setFunctionFromTo_of_denote hZF I ψ (ρ.push X)
    (source := A) (target := P) (by
      intro i _
      obtain ⟨D, hD⟩ := separation_exists_d hZF (⟨φ.code⟩ : UnarySchema (n+1)) (ρ.push i) X
      exact ⟨D, (hψ i D).mpr hD⟩) (by
      intro i _ D E hD hE
      exact hZF.1.eq_of_same_members D E (fun x => ((hψ i D).mp hD x).trans ((hψ i E).mp hE x).symm)) (by
      intro i D _ hD
      exact (hP D).mpr (fun x hx => ((hψ i D).mp hD x).mp hx |>.1))
  exact ⟨P, hP, f, hf, fun i D => (he i D).trans (and_congr_right fun _ => hψ i D)⟩

end ZF
end YesMetaZFC.SetTheory
