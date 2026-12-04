import YesMetaZFC.Logic.Arithmetic.ISigma1.Order
import YesMetaZFC.Logic.Arithmetic.Pairing

/-! # 配对和有界数量词的一阶片段证书 -/
namespace YesMetaZFC.Logic.Arithmetic.ISigma1
open FirstOrder
set_option autoImplicit false
local notation "σ" => Arithmetic.signature_m
local notation "N" => Arithmetic.sort_m.num
variable {Γ Δ : SortContext σ}

theorem pair_bounded_m (a b c : Term σ Γ Δ N) : Bounded_m (Pairing.graph_m a b c) :=
  .disj (.conj (lt_bounded_m a b) (.eq _ _)) (.conj (.neg (lt_bounded_m a b)) (.eq _ _))

end YesMetaZFC.Logic.Arithmetic.ISigma1
