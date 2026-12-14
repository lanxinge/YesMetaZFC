import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification
import YesMetaZFC.Model.Arithmetic.PA.Scott

/-! # 非标准 PA 模型的标准系统实现 WKL₀ -/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle PA.Scott
set_option autoImplicit false
universe u

/-- 任意非标准 PA 模型的标准系统给出 WKL₀ 的一个 ω 模型。 -/
theoremₛ standard_system_wkl_m {A : Structure.{0,0,0,u} Logic.Arithmetic.signature_m}
    (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (hn : ∃ a : num_l A, ¬ Numeral.Std_d a) :
    Theory.Models (ideal_l (ssy_scott_m h hn).toIdeal_d) Logic.Arithmetic.WKL0.theory_m :=
  (scott_wkl_iff_m _).mp (ssy_scott_m h hn)

/-- 非空实数族满足 WKL₀ 且可数，当且仅当它由一个可数非标准 PA 模型实现为标准系统。 -/
theoremₛ countable_wkl_iff_m {S : (Nat → Bool) → Prop} (hS : ∃ X, S X) :
    Theory.Models (omega_l hS) Logic.Arithmetic.WKL0.theory_m ∧ countable_d S ↔
    ∃ A : Structure.{0,0,0,0} Logic.Arithmetic.signature_m, Theory.Models A Logic.Arithmetic.PA.theory_m ∧
      (∃ e : Nat → num_l A, Function.Surjective e) ∧ (∃ a : num_l A, ¬ Numeral.Std_d a) ∧
      ∀ X, ssy_d A X ↔ S X :=
  (and_congr (omega_wkl_iff_m hS) Iff.rfl).trans (scott_iff_m S)

end YesMetaZFC.Model.Arithmetic.RCA0
