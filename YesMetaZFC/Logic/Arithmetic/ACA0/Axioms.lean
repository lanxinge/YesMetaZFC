import YesMetaZFC.Logic.Arithmetic.Z2.Axioms
import YesMetaZFC.Logic.FirstOrder.QuantifierFragment

/-! # 算术理解子系统 ACA₀

算术公式允许任意有限的数与集参数，也允许集相等。只有量化的排序受限制。
数公理、集合外延和集合归纳直接使用双排序算术的原句。
-/
namespace YesMetaZFC.Logic.Arithmetic.ACA0
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m

noncomputable def number_sort_m : Z2.sort_m → Bool
  | .num => true
  | .set => false

noncomputable abbrev arith_m {Γ Δ : SortContext τ} (φ : Formula τ Γ Δ) : Bool := φ.quantifier_sorts_m number_sort_m

inductive axiom_m : Sentence τ → Prop where
  | number (k : Robinson.base_m) : axiom_m (Z2.number_m k)
  | extensionality : axiom_m Z2.extensionality_m
  | set_induction : axiom_m Z2.set_induction_m
  | comprehension {Δ : SortContext τ} (φ : OpenFormula τ (.num :: Δ)) (h : arith_m φ) :
      axiom_m (Metatheory.Formula.forall_close (Z2.comprehension_m φ))

noncomputable def theory_m : Theory τ := axiom_m

theoremₛ z2_extends_m : Theory.Extends Z2.theory_m theory_m := by
  intro φ h
  cases h with
  | number k => exact .number k
  | extensionality => exact .extensionality
  | set_induction => exact .set_induction
  | comprehension φ _ => exact .comprehension φ

end YesMetaZFC.Logic.Arithmetic.ACA0
