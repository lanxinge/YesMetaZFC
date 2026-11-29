import YesMetaZFC.Model.Forcing.TwoStep.Order
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 二步装配证书的原公式呈现

条件集、闭名称库与关系图的每个字段都由原公式表达，供有限参数反射和
嵌套力迫直接使用；语义仍是已构造的 `Two_step_d`。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Step_cond_formula_d / step_cond_m (B R z b W A x) in M satisfies step_cond_formula_l :=
  ⟪∃ y u, kpair_sat_l(x, y, u) ∧ u ∈ W ∧ below_sat_l(B, R, z, y, b) ∧ mem_force_sat_l(B, R, z, y, u, A)⟫

variable {M : SetTheory.Structure.{u}} in
set_predicate Two_step_formula_d / two_step_m (B R z b A T W C S) in M satisfies two_step_formula_l :=
  ⟪(∀ x ∈ S, ∃ y u, kpair_sat_l(x, y, u)) ∧ b ∈ B ∧ A ∈ W ∧ supp_sat_l(B, W) ∧ (∀ x, x ∈ C ↔
    step_cond_formula_l(B, R, z, b, W, A, x)) ∧ (∀ x y, entry_sat_l(x, y, S) ↔ x ∈ C ∧ y ∈ C ∧
    step_le_sat_l(B, R, z, T, x, y))⟫

theorem step_cond_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R z b W A x : Term n) : Formula.satisfies ρ (step_cond_m B R z b W A x) ↔
      Step_cond_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (W.eval ρ) (A.eval ρ) (x.eval ρ) :=
  step_cond_formula_l hE ρ B R z b W A x

theorem two_step_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R z b A T W C S : Term n) : Formula.satisfies ρ (two_step_m B R z b A T W C S) ↔
      Two_step_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (A.eval ρ) (T.eval ρ) (W.eval ρ) (C.eval ρ) (S.eval ρ) := by
  simp only [two_step_m, Formula.satisfies_forallMem_iff,
    Formula.satisfies_exists_iff, kpair_sat_l M hE, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, supp_sat_l M hE, entry_sat_l M hE,
    step_cond_sat_l hE, step_le_sat_l M hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.graph, h.base, h.root, h.closed, h.conditions, h.relation⟩⟩

end YesMetaZFC.Model.Forcing.Internal
