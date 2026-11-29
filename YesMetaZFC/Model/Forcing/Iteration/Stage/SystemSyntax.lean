import YesMetaZFC.Model.Forcing.Iteration.Stage.System
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部迭代不变式的原公式

阶段链接与整个系统都以原有限变量公式表达。后续超限归纳只能使用这些实际
公式，不把外部阶段性质直接代入模型的分离或归纳模式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Row_link_formula_d / row_link_m (α B R D V) in M using I satisfies row_link_formula_l :=
  ⟪(∀ x, x ∈ B → row_sat_l(α, x)) ∧ (∀ x, x ∈ B → x ∈ D) ∧ (∀ x y, x ∈ B → y ∈ B → (entry_sat_l(x, y, V) ↔
    entry_sat_l(x, y, R))) ∧ (∀ x, x ∈ D → (∃ y, y ∈ B ∧ Formula.satisfies_isRestriction_iff(y, x, α))) ∧
    (∀ x y, x ∈ D → Formula.satisfies_isRestriction_iff(y, x, α) → entry_sat_l(x, y, V)) ∧
    (∀ x y z u, x ∈ D → y ∈ D → Formula.satisfies_isRestriction_iff(z, x, α) →
    Formula.satisfies_isRestriction_iff(u, y, α) → entry_sat_l(x, y, V) → entry_sat_l(z, u, R)) ∧
    (∀ x y z u, x ∈ D → Formula.satisfies_isRestriction_iff(y, x, α) → z ∈ B → entry_sat_l(z, y, R) →
    row_splice_sat_l(α, z, x, u) → u ∈ D ∧ entry_sat_l(u, x, V) ∧ entry_sat_l(u, z, V)) ∧
    (∀ x y z u v, x ∈ D → Formula.satisfies_isRestriction_iff(y, x, α) → z ∈ B → entry_sat_l(z, y, R) →
    row_splice_sat_l(α, z, x, u) → v ∈ D → entry_sat_l(v, x, V) → entry_sat_l(v, z, V) →
    entry_sat_l(v, u, V)) ∧ row_tail_reg_sat_l(α, B, R, D, V)⟫

theorem row_link_sat_l (hE : Extensional M) {n} (ρ : Env M n) (α B R D V : Term n) :
    Formula.satisfies ρ (row_link_m α B R D V) ↔
      Row_link_d I (α.eval ρ) (B.eval ρ) (R.eval ρ) (D.eval ρ) (V.eval ρ) := by
  simp only [row_link_m, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_exists_iff, entry_sat_l M hE, Formula.satisfies_isRestriction_iff I,
    row_splice_sat_l M hE, row_sat_l M hE, row_tail_reg_sat_l I hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, j⟩ => ⟨a, b, c, d, e, f, g, h, j⟩,
    fun h => ⟨h.rows, h.mem, h.order, h.restrict, h.below, h.mono, h.splice, h.splice_glb, h.tail⟩⟩

set_predicate Row_system_formula_d / row_system_m (δ F H e) in M using I satisfies row_system_formula_l :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(F, δ) ∧ Formula.satisfies_isSequenceOfLength_iff(H, δ) ∧
    Formula.satisfies_isEmpty_iff(e) ∧ (∀ x y z, entry_sat_l(x, y, F) → entry_sat_l(x, z, H) →
    row_stage_sat_l(x, y, z, e)) ∧ (∀ x y z u v w, entry_sat_l(x, z, F) → entry_sat_l(x, u, H) →
    entry_sat_l(y, v, F) → entry_sat_l(y, w, H) → x ⊆ y → row_link_sat_l(x, z, u, v, w))⟫

theorem row_system_sat_l (hE : Extensional M) {n} (ρ : Env M n) (δ F H e : Term n) :
    Formula.satisfies ρ (row_system_m δ F H e) ↔
      Row_system_d I (δ.eval ρ) (F.eval ρ) (H.eval ρ) (e.eval ρ) := by
  simp only [row_system_m, Formula.satisfies_conj_iff, Formula.satisfies_isSequenceOfLength_iff I hE,
    Formula.satisfies_isEmpty_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    entry_sat_l M hE, row_stage_sat_l hE, row_link_sat_l I hE, Formula.satisfies_subset_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.conditions, h.relations, h.empty, h.stages, h.links⟩⟩

variable (k : Bool) in
set_predicate Row_system_supp_formula_d / row_system_supp_m (ω F) in M
    using I, k satisfies row_system_supp_formula_l :=
  ⟪∀ α B, entry_sat_l(α, B, F) → ∀ p, p ∈ B → row_supp_sat_l(ω, p)⟫

theorem row_system_supp_sat_l (hE : Extensional M) (k : Bool) {n} (ρ : Env M n) (ω F : Term n) :
    Formula.satisfies ρ (row_system_supp_m k ω F) ↔ Row_system_supp_d I k (ω.eval ρ) (F.eval ρ) := by
  simp only [row_system_supp_m, Row_system_supp_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff, entry_sat_l M hE, row_supp_sat_l I hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

end YesMetaZFC.Model.Forcing.Internal
