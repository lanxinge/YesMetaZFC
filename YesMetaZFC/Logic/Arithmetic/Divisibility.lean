import YesMetaZFC.Logic.Arithmetic.Order

/-! # 内部整除与截段共同倍数的公式 -/
namespace YesMetaZFC.Logic.Arithmetic.Divisibility
open FirstOrder
set_option autoImplicit false

noncomputable defₛ dvd_m {Γ Δ} (d n : Term signature_m Γ Δ .num) :
    Formula signature_m Γ Δ := .existsE .num
  (.equal (mul_m (d.weakenBound sort_m.num) bₘ[.here]) (n.weakenBound sort_m.num))

/-- c 为正，且被区间 0<d≤n 中的每个内部数整除。 -/
noncomputable defₛ common_m {Γ Δ} (n c : Term signature_m Γ Δ .num) :
    Formula signature_m Γ Δ := .conj (lt_m zero_m c)
  (.forallE .num (.imp (lt_m zero_m bₘ[.here])
    (.imp (le_m bₘ[.here] (n.weakenBound sort_m.num))
      (dvd_m bₘ[.here] (c.weakenBound sort_m.num)))))

/-- 共同倍数还可超过任意给定的内部下界。 -/
noncomputable defₛ bounded_m {Γ Δ} (n b : Term signature_m Γ Δ .num) :
    Formula signature_m Γ Δ := .existsE .num
  (.conj (lt_m (b.weakenBound sort_m.num) bₘ[.here])
    (common_m (n.weakenBound sort_m.num) bₘ[.here]))

end YesMetaZFC.Logic.Arithmetic.Divisibility
