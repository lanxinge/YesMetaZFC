import YesMetaZFC.Logic.Arithmetic.ACA0.Induction
import YesMetaZFC.Logic.Arithmetic.ACA0.Tree

/-! # 递归理解子系统 RCA₀ 和 WKL₀

有界量词的界取自引入变量前的上下文。矩阵允许数的比较和带集参数的成员原子；
集合外延性另列为公理。Σ⁰₁、Π⁰₁ 的数前缀可任意长，归纳取 Σ⁰₁ 实例，
理解在一对 Σ⁰₁、Π⁰₁ 定义逐点等价时生效。
-/
namespace YesMetaZFC.Logic.Arithmetic.RCA0
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num

noncomputable def all_lt_m {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) : Formula τ Γ Δ :=
  .forallE N (.imp (Z2.lt_m (.bvar .here) (t.weakenBound N)) φ)

noncomputable def ex_lt_m {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) : Formula τ Γ Δ :=
  .existsE N (.conj (Z2.lt_m (.bvar .here) (t.weakenBound N)) φ)

inductive Bounded_m : {Γ Δ : SortContext τ} → Formula τ Γ Δ → Prop where
  | falsum {Γ Δ : SortContext τ} : Bounded_m (Formula.falsum (bound := Γ) (free := Δ))
  | truth {Γ Δ : SortContext τ} : Bounded_m (Formula.truth (bound := Γ) (free := Δ))
  | eq {Γ Δ : SortContext τ} (s t : Term τ Γ Δ N) : Bounded_m (.equal s t)
  | lt {Γ Δ : SortContext τ} (s t : Term τ Γ Δ N) : Bounded_m (Z2.lt_m s t)
  | le {Γ Δ : SortContext τ} (s t : Term τ Γ Δ N) : Bounded_m (Z2.le_m s t)
  | mem {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) (X : Term τ Γ Δ .set) : Bounded_m (Z2.mem_m t X)
  | neg {Γ Δ : SortContext τ} {φ : Formula τ Γ Δ} : Bounded_m φ → Bounded_m (.neg φ)
  | conj {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Bounded_m φ → Bounded_m ψ → Bounded_m (.conj φ ψ)
  | disj {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Bounded_m φ → Bounded_m ψ → Bounded_m (.disj φ ψ)
  | imp {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Bounded_m φ → Bounded_m ψ → Bounded_m (.imp φ ψ)
  | iff {Γ Δ : SortContext τ} {φ ψ : Formula τ Γ Δ} : Bounded_m φ → Bounded_m ψ → Bounded_m (.iff φ ψ)
  | all {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) {φ} : Bounded_m φ → Bounded_m (all_lt_m t φ)
  | ex {Γ Δ : SortContext τ} (t : Term τ Γ Δ N) {φ} : Bounded_m φ → Bounded_m (ex_lt_m t φ)

inductive Prefix_m : Bool → {Γ Δ : SortContext τ} → Formula τ Γ Δ → Prop where
  | bounded {Γ Δ : SortContext τ} {q : Bool} {φ : Formula τ Γ Δ} : Bounded_m φ → Prefix_m q φ
  | ex {Γ Δ : SortContext τ} {φ : Formula τ (N :: Γ) Δ} : Prefix_m true φ → Prefix_m true (.existsE N φ)
  | all {Γ Δ : SortContext τ} {φ : Formula τ (N :: Γ) Δ} : Prefix_m false φ → Prefix_m false (.forallE N φ)

variable {Γ Δ : SortContext τ}

noncomputable abbrev Sigma1_m (φ : Formula τ Γ Δ) := Prefix_m true φ
noncomputable abbrev Pi1_m (φ : Formula τ Γ Δ) := Prefix_m false φ

theorem Bounded_m.arith {φ : Formula τ Γ Δ} (h : Bounded_m φ) : ACA0.arith_m φ := by
  induction h with
  | falsum | truth | eq | lt | le | mem => rfl
  | neg _ ih => exact ih
  | conj _ _ hp hq | disj _ _ hp hq | imp _ _ hp hq | iff _ _ hp hq =>
    exact Bool.and_eq_true_iff.mpr ⟨hp, hq⟩
  | all _ _ ih | ex _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨rfl, ih⟩

theorem Prefix_m.arith {q : Bool} {φ : Formula τ Γ Δ} (h : Prefix_m q φ) : ACA0.arith_m φ := by
  induction h with
  | bounded h => exact h.arith
  | ex _ ih | all _ ih => exact ih

noncomputable def delta_m (φ ψ : OpenFormula τ (N :: Δ)) : OpenFormula τ Δ :=
  .imp ((Formula.iff φ ψ).forallFreeTop N) (Z2.comprehension_m φ)

inductive axiom_m : Sentence τ → Prop where
  | number (k : Robinson.base_m) : axiom_m (Z2.number_m k)
  | extensionality : axiom_m Z2.extensionality_m
  | induction {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) (h : Sigma1_m φ) :
      axiom_m (Metatheory.Formula.forall_close (Z2.induction_m φ))
  | comprehension {Δ : SortContext τ} (φ ψ : OpenFormula τ (N :: Δ)) (hp : Sigma1_m φ) (hq : Pi1_m ψ) :
      axiom_m (Metatheory.Formula.forall_close (delta_m φ ψ))

noncomputable def theory_m : Theory τ := axiom_m

/-- 对集合成员这个有界原子取归纳，即得到原先的集合归纳闭句。 -/
theorem set_induction_derives_m : Provable theory_m Z2.set_induction_m :=
  Provable.theory_axiom (axiom_m.induction (Δ := [.set]) (Z2.mem_m (.fvar .here) (.fvar (.there .here))) (.bounded (.mem _ _)))

theorem aca_axiom_m {φ : Sentence τ} (h : theory_m φ) : Provable ACA0.theory_m φ := by
  cases h with
  | number k => exact Provable.theory_axiom (.number k)
  | extensionality => exact Provable.theory_axiom .extensionality
  | induction φ h =>
    exact Metatheory.Derives.forall_close_of_derives (ACA0.induction_derives_m (fun h => h) φ h.arith)
  | comprehension φ ψ hp _ =>
    apply Metatheory.Derives.forall_close_of_derives
    apply Derives.imp_intro
    exact Derives.of_provable (Metatheory.Derives.forall_close_open _
      (Derives.theory_axiom (ACA0.axiom_m.comprehension φ hp.arith)))

end YesMetaZFC.Logic.Arithmetic.RCA0

namespace YesMetaZFC.Logic.Arithmetic.WKL0
open FirstOrder

noncomputable def theory_m : Theory Z2.signature_m := Theory.insert ACA0.Tree.wkl_m RCA0.theory_m

end YesMetaZFC.Logic.Arithmetic.WKL0
