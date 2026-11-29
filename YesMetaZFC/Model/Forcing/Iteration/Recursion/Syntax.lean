import YesMetaZFC.Model.Forcing.Iteration.Recursion.History
import YesMetaZFC.Model.Forcing.Iteration.Recursion.Rule
import YesMetaZFC.Model.Forcing.Iteration.Limit.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 支撑迭代的内部递归算子

合法历史的后继调用给定原公式规则，零与极限调用统一支撑极限。无效历史只为
满足一般递归定理的全定义要求而返回空集；递归不变式将排除实际轨迹进入该分支。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) (k : Bool) in
set_predicate Row_good_d / row_good_m (ω e S δ F H) in M using k, I, hE :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(S, δ) ∧ row_history_sat_l(S, F, H) ∧ row_system_sat_l(δ, F, H, e) ∧
    row_system_supp_sat_l(ω, F)⟫


variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n : Nat}
    (φ : BinarySchema (n+4)) (k : Bool) in
set_predicate Row_action_d / row_action_m (ρ:assign[n] ω δ F H e D V) in M using I, hE, φ, k :=
  ⟪(∃ α, Formula.satisfies_isSuccessor_iff(δ, α)) ∧
      binary_pred_sat_l(consₛ(e, consₛ(H, consₛ(F, consₛ(δ, ρ)))), D, V) ∨
    row_limit_sat_l(ω, δ, F, H, δ, D, V)⟫

def Row_op_d (I : kpair_convention_l.Interpretation M) (k : Bool) (ω e : M.Domain) {n}
    (φ : BinarySchema (n+4)) (ρ : Env M n) (S c : M.Domain) : Prop :=
  (∃ δ F H D V, Row_good_d I k ω e S δ F H ∧ Row_action_d I φ k ρ ω δ F H e D V ∧ KPair_d M c D V) ∨
  ((¬ ∃ δ F H, Row_good_d I k ω e S δ F H) ∧ ∀ x, ¬ M.mem x c)

section
variable {M : YesMetaZFC.SetTheory.Structure} (k : Bool) (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

set_predicate row_domain_native_d / row_domain_m (ω e S) in M using k, I, hE satisfies row_domain_shape_l :=
  ⟪∃ δ F H, Row_good_d(ω, e, S, δ, F, H)⟫

end

def row_op_s {n} (φ : BinarySchema (n+4)) (k : Bool) : BinarySchema (n+2) := {
  body := .disj
    (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
      (row_good_m k (.bound 8) (.bound 7) (.bound 6) (.bound 4) (.bound 3) (.bound 2))
      (.conj (row_action_m φ k (fun i => .bound ⟨i.val+9, by omega⟩)
        (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 7) (.bound 1) .newest)
        (kpair_m (.bound 5) (.bound 1) .newest))))))))
    (.conj (.neg (row_domain_m k (.bound 3) (.bound 2) (.bound 1))) (Formula.isEmpty .newest))
  freeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨⟨row_good_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
      row_action_m_freeClosed _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl,
      kpair_m_freeClosed _ _ _ rfl rfl rfl⟩,
      row_domain_m_freeClosed _ _ _ _ rfl rfl rfl, Formula.isEmpty_freeClosed _ rfl⟩ }

def row_op_env_l {n} (ρ : Env M n) (ω e : M.Domain) : Env M (n+2) := (ρ.push ω).push e

theorem row_op_denote_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n}
    (φ : BinarySchema (n+4)) (ρ : Env M n) (k : Bool) (ω e S c) :
    (row_op_s φ k).denote (row_op_env_l ρ ω e) S c ↔ Row_op_d I k ω e φ ρ S c := by
  simp only [row_op_s, BinarySchema.denote, Row_op_d, row_domain_m, Formula.satisfies_disj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_isEmpty_iff, row_good_sat_l I hE, row_action_sat_l I hE, Row_action_d, kpair_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

end YesMetaZFC.Model.Forcing.Internal
