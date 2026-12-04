import YesMetaZFC.Model.Arithmetic.PA.OrderedOperations
import YesMetaZFC.Model.Arithmetic.Numeral

/-! # 用算术项装配有限闭包证书的字段 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}

def pair (a b : num_l A) : num_l A := add_l (mul_l (add_l a b) (add_l a b)) a

def pair_m {Δ : SortContext signature_m} (a b : Term signature_m [] Δ .num) :
    Term signature_m [] Δ .num := add_m (mul_m (add_m a b) (add_m a b)) a

theorem pair_eval {Δ : SortContext signature_m} (η : Env A [] Δ) (a b : Term signature_m [] Δ .num) :
    (pair_m a b).eval η = pair (a.eval η) (b.eval η) := rfl

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
include h

theorem pair_right (a b : num_l A) : le_l b (pair a b) := by
  have hb : le_l b (add_l a b) := ⟨a,add_comm_m (PA.qf_models_m h) b a⟩
  exact le_trans_m (PA.qf_models_m h) hb (le_trans_m (PA.qf_models_m h) (self_le_square_m (PA.qf_models_m h) _) ⟨a,rfl⟩)

theorem pair_left (a b : num_l A) : le_l a (pair a b) :=
  le_trans_m (PA.qf_models_m h) ⟨b,rfl⟩ (le_trans_m (PA.qf_models_m h) (self_le_square_m (PA.qf_models_m h) _) ⟨a,rfl⟩)

private theorem interval (a b : num_l A) : lt_l (pair a b) (mul_l (succ_l (add_l a b)) (succ_l (add_l a b))) := by
  rw [square_succ_m (PA.qf_models_m h)]
  apply (lt_succ_m (PA.qf_models_m h)).mpr
  exact le_trans_m (PA.qf_models_m h) (add_le_add_left_m (PA.qf_models_m h) _ (show le_l a (add_l a b) from ⟨b,rfl⟩)) ⟨_,rfl⟩

theorem pair_inj {a b c d : num_l A} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have no (x y u v : num_l A) (eq : pair x y = pair u v) : ¬ lt_l (add_l x y) (add_l u v) := by
    intro t
    have lt := lt_le_trans_m (PA.qf_models_m h) (interval h x y) (le_trans_m (PA.qf_models_m h) (square_le_square_m (PA.qf_models_m h) t)
      (show le_l (mul_l (add_l u v) (add_l u v)) (pair u v) from ⟨u,rfl⟩))
    exact lt_irrefl_m (PA.qf_models_m h) _ (eq ▸ lt)
  have s := le_antisymm_m (PA.qf_models_m h) (le_of_not_lt_m (PA.delta_models_m h) (no c d a b e.symm)) (le_of_not_lt_m (PA.delta_models_m h) (no a b c d e))
  unfold pair at e
  rw [s] at e
  have ea := add_left_cancel_m (PA.qf_models_m h) _ e
  exact ⟨ea, add_left_cancel_m (PA.qf_models_m h) c (ea ▸ s)⟩

end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
