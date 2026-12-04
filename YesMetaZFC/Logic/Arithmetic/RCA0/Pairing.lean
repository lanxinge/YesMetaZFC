import YesMetaZFC.Logic.Arithmetic.RCA0.Positive
import YesMetaZFC.Logic.Arithmetic.Z2.Pairing

/-! # 平方分层配对属于带混合参数的有界片段 -/
namespace YesMetaZFC.Logic.Arithmetic.RCA0
open FirstOrder Z2.Pairing
set_option autoImplicit false
local notation "τ" => Z2.signature_m
local notation "N" => Z2.sort_m.num
variable {Γ Δ : SortContext τ}

theorem pair_bound_m (x y z : Term τ Γ Δ N) : Bounded_m (pair_m x y z) := by
  let a : Term τ [] [N,N,N] N := .fvar .here
  let b : Term τ [] [N,N,N] N := .fvar (.there .here)
  have h : Bounded_m pair_body_m :=
    .disj (.conj (.lt a b) (.eq _ _)) (.conj (.neg (.lt a b)) (.eq _ _))
  exact h.subst_m _ _

end YesMetaZFC.Logic.Arithmetic.RCA0
