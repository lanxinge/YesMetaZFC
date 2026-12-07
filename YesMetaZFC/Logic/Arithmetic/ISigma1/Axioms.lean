import YesMetaZFC.Logic.Arithmetic.InductionFragment
import YesMetaZFC.Logic.Arithmetic.RCA0.ParamInduction

/-! # 一阶 IΔ₀、IΣ₁ 与 RCA₀ 的数目翻译

纯数公式用与双排序语言相同的有界矩阵、数存在前缀判据。量词区分作用于实际
公式树，翻译后的归纳实例就是 RCA₀ 一条具体公理。
-/
namespace YesMetaZFC.Logic.Arithmetic.ISigma1
open FirstOrder PA.Translation
set_option autoImplicit false
local_alias "σ" => Arithmetic.signature_m
local_alias "N" => Arithmetic.sort_m.num

noncomputable abbrev Bounded_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) := RCA0.Bounded_m (formula_m φ)
noncomputable abbrev Sigma1_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) := RCA0.Sigma1_m (formula_m φ)

noncomputable abbrev delta_theory_m : Theory σ := Fragment.theory_m (fun φ => Bounded_m φ)
noncomputable abbrev theory_m : Theory σ := Fragment.theory_m (fun φ => Sigma1_m φ)

theorem open_bounded_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) (h : Fragment.Open_m φ) : Bounded_m φ := by
  match φ, h with
  | .falsum, _ => exact .falsum
  | .truth, _ => exact .truth
  | .rel r _, _ => exact nomatch r
  | .equal t u, _ => exact .eq (term_m t) (term_m u)
  | .neg p, e => exact .neg (open_bounded_m p e)
  | .conj p q, e => exact .conj (open_bounded_m p (Bool.and_eq_true_iff.mp e).1) (open_bounded_m q (Bool.and_eq_true_iff.mp e).2)
  | .disj p q, e => exact .disj (open_bounded_m p (Bool.and_eq_true_iff.mp e).1) (open_bounded_m q (Bool.and_eq_true_iff.mp e).2)
  | .imp p q, e => exact .imp (open_bounded_m p (Bool.and_eq_true_iff.mp e).1) (open_bounded_m q (Bool.and_eq_true_iff.mp e).2)
  | .iff p q, e => exact .iff (open_bounded_m p (Bool.and_eq_true_iff.mp e).1) (open_bounded_m q (Bool.and_eq_true_iff.mp e).2)
  | .forallE _ _, h | .existsE _ _, h => exact nomatch h

theorem delta_extends_qf_m : Theory.Extends delta_theory_m Fragment.qf_m := Fragment.extends_m open_bounded_m

theorem extends_delta_m : Theory.Extends theory_m delta_theory_m := Fragment.extends_m (fun _ h => .bounded h)

theorem fragment_image_m {F : RCA0.ParamInd.Class_m} {θ : Sentence σ}
    (h : Fragment.theory_m (fun φ => F (formula_m φ)) θ) : RCA0.ParamInd.fragment_m F (formula_m θ) := by
  cases h with
  | number h =>
    cases h with
    | base k => rw [number_image_m]; exact .number k
  | induction φ h =>
    rw [formula_close_m, PA.Translation.induction_image_m]
    exact .induction _ h

theorem induction_image_m {θ : Sentence σ} (h : theory_m θ) : RCA0.ParamInd.theory_m (formula_m θ) := fragment_image_m h

theorem delta_image_m {θ : Sentence σ} (h : delta_theory_m θ) : RCA0.ParamInd.delta_theory_m (formula_m θ) := fragment_image_m h

theorem rca_image_m {θ : Sentence σ} (h : theory_m θ) : RCA0.theory_m (formula_m θ) :=
  RCA0.ParamInd.rca_extends_m (induction_image_m h)

theorem translates_m {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} (h : Derives theory_m Γ φ) :
    Derives RCA0.theory_m (Γ.map formula_m) (formula_m φ) :=
  derives_of_axioms_m (fun hθ => Provable.theory_axiom (rca_image_m hθ)) h

end YesMetaZFC.Logic.Arithmetic.ISigma1
