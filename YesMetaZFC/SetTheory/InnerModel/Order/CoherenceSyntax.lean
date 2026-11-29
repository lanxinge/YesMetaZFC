import YesMetaZFC.SetTheory.InnerModel.Order.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.Order.JoinOrder
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 有序微层级归纳所用的原公式

同时归纳当前层的良序性及所有前层微后继到当前层的端延拓。
这是背景 KPi 的实际公式归纳实例，索引不作外部良基递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate existing Js_value_d / js_value_m (a U R) in M :=
  ⟪∃ p, js_state_sat_l(a, p) ∧ kpair0_sat_l(p, U, R)⟫

set_predicate Rw_successor_syntax_d / rw_successor_m (U R V S) in M satisfies rw_successor_anchor_read_l :=
  ⟪binary_pred_anchor_l[rw_successor_s.schema] (consₛ(R,constₛ(1,S)), U, V, U)⟫
@[simp] theorem rw_successor_closed_l {n} (U R V S : Term n)
    (hU : U.freeSupport = []) (hR : R.freeSupport = []) (hV : V.freeSupport = []) (hS : S.freeSupport = []) :
    (rw_successor_m U R V S).FreeClosed := binary_pred_closed_l _ _ _ _ (Fin.cases hR (fun _ => hS)) hU hV
theorem rw_successor_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (U R V S : Term n) :
    Formula.satisfies ρ (rw_successor_m U R V S) ↔ Rw_successor_d (U.eval ρ) (R.eval ρ) (V.eval ρ) (S.eval ρ) := by
  rw [rw_successor_m, binary_pred_sat_l, rw_successor_sat_l hKP]
  rfl

set_predicate existing Rw_end_d / rw_end_m (U R V S) in M :=
  ⟪U ⊆ V ∧ (∀ a b, b ∈ U → (rd_entry0_sat_l(a, b, S) ↔ a ∈ U ∧ rd_entry0_sat_l(a, b, R)))⟫

def js_coherence_s : UnarySchema 0 where
  body := .imp (KP.ord0_m .newest) (.forallE (.forallE
    (.imp (js_value_m (.bound 2) (.bound 1) .newest)
      (.conj (Formula.isTransitive (.bound 1))
        (.conj (Formula.isSetCodedWellOrder kpair_convention_l .newest (.bound 1))
          (Formula.forallMem (.bound 2) (.forallE (.forallE (.forallE (.forallE
            (.imp (js_value_m (.bound 4) (.bound 3) (.bound 2))
              (.imp (rw_successor_m (.bound 3) (.bound 2) (.bound 1) .newest)
                (rw_end_m (.bound 1) .newest (.bound 6) (.bound 5))))))))))))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]

theorem js_coherence_sat_l (hKP : M.Models KP) (ρ : Env M 0) (a : M.Domain) :
    js_coherence_s.denote ρ a ↔ (M.IsOrdinal a → ∀ U R, Js_value_d a U R → M.TransitiveSet U ∧
      M.IsSetCodedWellOrder (kp_pair_l hKP) R U ∧ ∀ b, M.mem b a → ∀ A S V T,
        Js_value_d b A S → Rw_successor_d A S V T → Rw_end_d V T U R) := by
  simp only [UnarySchema.denote, js_coherence_s, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
    Formula.satisfies_forall_iff, js_value_sat_l hKP.1, Formula.satisfies_conj_iff,
    Formula.satisfies_isTransitive_iff, Formula.satisfies_isSetCodedWellOrder_iff (kp_pair_l hKP),
    Formula.satisfies_forallMem_iff, rw_successor_formula_l hKP, rw_end_sat_l hKP.1]; rfl

end YesMetaZFC.SetTheory.InnerModel
