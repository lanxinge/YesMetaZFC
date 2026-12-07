import YesMetaZFC.Model.Forcing.Iteration.Stage.System
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 支撑极限的原公式

极限条件的每个阶段限制都是真实旧条件。序关系逐阶段比较这些实际限制，
有限或可数性施加于模型内的坐标定义域；量词均由原 Project 公式表达。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation M)

variable (hE : Extensional M) (k : Bool) in
set_predicate Row_lim_d / row_lim_m (ω σ F p) in M using k, I, hE :=
  ⟪row_sat_l(σ, p) ∧ row_supp_sat_l(ω, p) ∧ (∀ α B, entry_sat_l(α, B, F) → (∃ a, a ∈ B ∧
    Formula.satisfies_isRestriction_iff(a, p, α)))⟫

set_predicate Row_lim_le_d / row_lim_le_m (H p q) in M using I :=
  ⟪∀ α R, entry_sat_l(α, R, H) → (∀ a b, Formula.satisfies_isRestriction_iff(a, p, α) →
    Formula.satisfies_isRestriction_iff(b, q, α) → entry_sat_l(a, b, R))⟫

structure Row_limit_d (k : Bool) (ω δ F H σ D V : M.Domain) : Prop where
  sup : M.IsUnionOf σ δ
  conditions : ∀ p, M.mem p D ↔ Row_lim_d I k ω σ F p
  graph : ∀ v, M.mem v V → ∃ p q, KPair_d M v p q
  relation : ∀ p q, Entry_d M p q V ↔ M.mem p D ∧ M.mem q D ∧ Row_lim_le_d I H p q



variable (k : Bool) in
set_predicate Row_limit_formula_d / row_limit_m (ω δ F H σ D V) in M
    using I, k satisfies row_limit_formula_l :=
  ⟪Formula.satisfies_isUnion_iff(σ, δ) ∧ (∀ p, p ∈ D ↔ row_lim_sat_l(ω, σ, F, p)) ∧
    (∀ v ∈ V, ∃ p q, kpair_sat_l(v, p, q)) ∧
    ∀ p q, entry_sat_l(p, q, V) ↔ p ∈ D ∧ q ∈ D ∧ row_lim_le_sat_l(H, p, q)⟫

theorem row_limit_sat_l (hE : Extensional M) (k : Bool) {n} (ρ : Env M n) (ω δ F H σ D V : Term n) :
    Formula.satisfies ρ (row_limit_m k ω δ F H σ D V) ↔
      Row_limit_d I k (ω.eval ρ) (δ.eval ρ) (F.eval ρ) (H.eval ρ) (σ.eval ρ) (D.eval ρ) (V.eval ρ) := by
  simp only [row_limit_m, Formula.satisfies_conj_iff,
    Formula.satisfies_isUnion_iff, Formula.satisfies_forall_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_exists_iff,
    row_lim_sat_l I hE, row_lim_le_sat_l I hE, entry_sat_l M hE, kpair_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.sup, h.conditions, h.graph, h.relation⟩⟩

/-- 极限的坐标域、条件集及完整关系图都由阶段序列唯一确定。 -/
theorem row_limit_unique_l (hE : Extensional M) {k ω δ F H σ D V σ' D' V'}
    (h : Row_limit_d I k ω δ F H σ D V) (h' : Row_limit_d I k ω δ F H σ' D' V') :
    σ = σ' ∧ D = D' ∧ V = V' := by
  have hσ := h.sup.eq hE h'.sup
  subst σ'
  have hD := hE.eq_of_same_members D D' (fun p => (h.conditions p).trans (h'.conditions p).symm)
  subst D'
  exact ⟨rfl, rfl, entry_ext_l M hE h.graph h'.graph (fun p q => (h.relation p q).trans (h'.relation p q).symm)⟩

/-- 极限条件在任一阶段的实际限制属于该阶段；与限制见证的选择无关。 -/
theorem row_lim_prefix_l (hE : Extensional M) {k ω σ F p α B a} (hp : Row_lim_d I k ω σ F p)
    (hB : Entry_d M α B F) (ha : M.IsRestrictionOf I a p α) : M.mem a B := by
  obtain_dep ⟨b, hb, hbp⟩ := hp.2.2 α B hB
  exact (ha.eq hE hbp).symm ▸ hb

end YesMetaZFC.Model.Forcing.Internal
