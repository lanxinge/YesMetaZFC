import YesMetaZFC.Logic.Arithmetic.Syntax
import YesMetaZFC.Logic.FirstOrder.Metatheory.Equality.Basic

/-! # 算术项的纯逻辑同余

这里不要求目标理论包含 Q；同余只消费已有的等式推导。
-/
namespace YesMetaZFC.Logic.Arithmetic
open FirstOrder
set_option autoImplicit false

variable {T : Theory signature_m} {Δ : SortContext signature_m}
variable {Γ : Context signature_m Δ}

theoremₛ succ_congr_m {s t}
    (h : Γ ⊢ₘ[T] (.equal s t)) : Γ ⊢ₘ[T] (.equal (succ_m s) (succ_m t)) :=
  Metatheory.Derives.term_context_congr_of_equality (succ_m bₘ[.here]) h

theoremₛ add_left_congr_m ..
    (u : Term signature_m [] Δ .num) (h) :
    Γ ⊢ₘ[T] (.equal (add_m s u) (add_m t u)) := by
  have h₁ := Metatheory.Derives.term_context_congr_of_equality
    (add_m bₘ[.here] (u.weakenBound sort_m.num)) h
  simp only [add_m, Term.instantiateTop_app, Arguments.instantiateTop_cons,
    Arguments.instantiateTop_nil, Term.instantiateTop_weakenBound] at h₁
  exact h₁

theoremₛ add_right_congr_m (u)
    .. (h) :
    Γ ⊢ₘ[T] (.equal (add_m u s) (add_m u t)) := by
  have h₁ := Metatheory.Derives.term_context_congr_of_equality
    (add_m (u.weakenBound sort_m.num) bₘ[.here]) h
  simp only [add_m, Term.instantiateTop_app, Arguments.instantiateTop_cons,
    Arguments.instantiateTop_nil, Term.instantiateTop_weakenBound] at h₁
  exact h₁

theoremₛ mul_left_congr_m ..
    (u h) :
    Γ ⊢ₘ[T] (.equal (mul_m s u) (mul_m t u)) := by
  have h₁ := Metatheory.Derives.term_context_congr_of_equality
    (mul_m bₘ[.here] (u.weakenBound sort_m.num)) h
  simp only [mul_m, Term.instantiateTop_app, Arguments.instantiateTop_cons,
    Arguments.instantiateTop_nil, Term.instantiateTop_weakenBound] at h₁
  exact h₁

theoremₛ mul_right_congr_m (u)
    .. (h) :
    Γ ⊢ₘ[T] (.equal (mul_m u s) (mul_m u t)) := by
  have h₁ := Metatheory.Derives.term_context_congr_of_equality
    (mul_m (u.weakenBound sort_m.num) bₘ[.here]) h
  simp only [mul_m, Term.instantiateTop_app, Arguments.instantiateTop_cons,
    Arguments.instantiateTop_nil, Term.instantiateTop_weakenBound] at h₁
  exact h₁

end YesMetaZFC.Logic.Arithmetic
