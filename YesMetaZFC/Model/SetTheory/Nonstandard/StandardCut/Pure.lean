import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.ZFC.Pure.PureSourceCoding

/-! # 纯 ZFC 模型的标准初段

把原集合模型的关系数码与规范扩张里的闭数码项求值对齐。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStandardCut
open PureModel PureFinalArithmetic PureFinalTransfer PureSourceCoding
open _root_.YesMetaZFC.SetTheory.Definitional
open _root_.YesMetaZFC.SetTheory.Internal (Num_d num_unique_l std_acc_iff_l)
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe u
variable {M : Structure.{0, 0, 0, u} ℒ}

theorem std_num_iff_m (hM : Theory.Models M theory) (k : Nat) {a : Carrier M} :
    Num_d (M := Project.FirstOrderSemantics.reduct M) k a ↔ a = numeral (E hM).model k := by
  let N := (E hM).model
  let R := Project.FirstOrderSemantics.reduct M
  have num (j : Nat) : Num_d (M := R) j (numeral N j) := by
    induction j with
    | zero =>
      change ∀ x, ¬ membership M x (z N)
      rw [zero_final hM]
      exact PureNaturalInduction.zero_spec hM
    | succ j ih =>
      refine ⟨numeral N j, ih, ?_⟩
      change R.SuccessorOf (suc N (numeral N j)) (numeral N j)
      rw [succ_final hM]
      exact PureNaturalInduction.succ_project hM _
  exact ⟨fun h => num_unique_l (project_modelsZF hM).1 h (num k), fun h => h.symm ▸ num k⟩

theorem std_acc_iff_m (hM : Theory.Models M theory) {a : Carrier M}
    (ha : mem (E hM).model a (w (E hM).model)) :
    Acc (membership M) a ↔ ∃ k, a = numeral (E hM).model k := by
  rw [mem_final, omega_final] at ha
  exact (std_acc_iff_l (_root_.YesMetaZFC.SetTheory.ZF.modelsKP (project_modelsZF hM))
    (PureNaturalInduction.omega_project hM) ha).trans (exists_congr fun k => std_num_iff_m hM k)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStandardCut
