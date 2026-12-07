import YesMetaZFC.Model.Forcing.Iteration.Stage.Successor
import YesMetaZFC.Model.Forcing.TwoStep.Presentation
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 名称后继的确定构造式

混合闭名称库先唯一确定二步条件集和序关系，再由省略顶坐标的编码唯一确定
部分函数阶段。构造式本身是原公式，后续内部递归可以直接消费。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

structure Row_repr_d (α t C S D V : M.Domain) : Prop where
  conditions : ∀ p, M.mem p D ↔ ∃ c, M.mem c C ∧ Row_code_d M α t c p
  graph : ∀ v, M.mem v V → ∃ p q, KPair_d M v p q
  relation : ∀ p q, Entry_d M p q V ↔ ∃ c d, M.mem c C ∧ M.mem d C ∧
    Row_code_d M α t c p ∧ Row_code_d M α t d q ∧ Entry_d M c d S

set_predicate Row_repr_check_d / row_repr_m (α t C S D V) in M satisfies row_repr_read_l :=
  ⟪(∀ p, p ∈ D ↔ ∃ c, c ∈ C ∧ row_code_sat_l(α, t, c, p)) ∧
    (∀ v ∈ V, ∃ p q, kpair_sat_l(v, p, q)) ∧
    ∀ p q, entry_sat_l(p, q, V) ↔ ∃ c d, c ∈ C ∧ d ∈ C ∧
      row_code_sat_l(α, t, c, p) ∧ row_code_sat_l(α, t, d, q) ∧ entry_sat_l(c, d, S)⟫

theorem row_repr_sat_l (hE : Extensional M) {n} (ρ : Env M n) (α t C S D V : Term n) :
    Formula.satisfies ρ (row_repr_m α t C S D V) ↔
      Row_repr_d M (α.eval ρ) (t.eval ρ) (C.eval ρ) (S.eval ρ) (D.eval ρ) (V.eval ρ) :=
  (row_repr_read_l M hE ρ α t C S D V).trans
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.conditions, h.graph, h.relation⟩⟩

set_predicate Row_next_d / row_next_m (α B R e A T t D V) in M :=
  ⟪∃ W C S, name_pool_sat_l(B, A, t, W) ∧ two_step_sat_l(B, R, B, e, A, T, W, C, S) ∧
    row_repr_sat_l(α, t, C, S, D, V)⟫

theorem row_repr_unique_l (hE : Extensional M) {α t C S D V D' V'}
    (h : Row_repr_d M α t C S D V) (h' : Row_repr_d M α t C S D' V') : D = D' ∧ V = V' :=
  ⟨hE.eq_of_same_members D D' (fun p => (h.conditions p).trans (h'.conditions p).symm),
    entry_ext_l M hE h.graph h'.graph (fun p q => (h.relation p q).trans (h'.relation p q).symm)⟩

/-- 给定具体迭代名称后，整个后继偏序是唯一的模型内对象。 -/
theorem row_next_unique_l (hE : Extensional M) {α B R e A T t D V D' V'}
    (h : Row_next_d M α B R e A T t D V) (h' : Row_next_d M α B R e A T t D' V') : D = D' ∧ V = V' := by
  obtain_dep ⟨W, C, S, hW, hS, h⟩ := h
  obtain_dep ⟨W', C', S', hW', hS', h'⟩ := h'
  obtain_dep ⟨hw, hc, hs⟩ := two_step_pool_unique_l hE hW hW' hS hS'
  subst W'
  subst C'
  subst S'
  exact row_repr_unique_l M hE h h'

end YesMetaZFC.Model.Forcing.Internal
