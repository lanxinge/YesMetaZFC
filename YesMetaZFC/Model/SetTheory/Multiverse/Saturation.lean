import YesMetaZFC.Model.SetTheory.CountableSyntax
import YesMetaZFC.Model.FirstOrder.SubstitutionSemantics
import YesMetaZFC.Logic.Arithmetic.Recursive.Sets

/-! # 纯隶属语言中的可计算饱和与 CCSM

公式集的 Gödel 码是递归集；有限个参数固定在同一个模型中。
可计算饱和性自身没有基数假设。CCSM(T) 另外要求可数且满足 T。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Logic FirstOrder Automation.SyntaxNatCoding
universe u

/-- 对任意有限参数列，每个有限可实现的可计算一元型在原模型内实现。
    在集合论中，有限个待求对象可编码为同一个有序组。 -/
noncomputable def Mv_saturated_d (M : Logic.FirstOrder.Structure.{0,0,0,u} ℒ) : Prop :=
  ∀ (Δ : SortContext ℒ) (η : Logic.FirstOrder.Env M [] Δ) (p : OpenFormula ℒ (.set :: Δ) → Prop),
    Arithmetic.Recursive.RecSet_d (fun k => ∃ φ, p φ ∧ formula_encode pure_symbols_l φ = k) →
    (∀ l : List (OpenFormula ℒ (.set :: Δ)), (∀ φ ∈ l, p φ) →
      ∃ x, ∀ φ ∈ l, φ.satisfies (η.pushFree x)) →
    ∃ x, ∀ φ, p φ → φ.satisfies (η.pushFree x)

noncomputable def Mv_ccsm_d (T : Logic.FirstOrder.Theory ℒ) (M : Logic.FirstOrder.Structure.{0,0,0,u} ℒ) : Prop :=
  Theory.Models M T ∧ Mv_saturated_d M ∧ ∃ e : Nat → M.Carrier .set, Function.Surjective e

end YesMetaZFC.SetTheory.Multiverse
