import YesMetaZFC.Model.SetTheory.Multiverse.TruthTable
import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.ProgramGraph

/-! # 原始递归图在任意 ZFC 观察者中的标准读法 -/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open Model.SetTheory.OmegaArithmetic
open Model.Arithmetic.Numeral (value_l)
open Arithmetic.PrimitiveRecursive (primitive_l)
universe u

/-- 直接复用原模型的算术图。两个 Kuratowski 解释给出同一对码关系。 -/
theorem primitive_graph_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC)
    {f : Nat → Nat} (pf : primitive_l f) :
    ∃ G, B.model.IsSetFunctionFromTo B.pair_l G B.omega B.omega ∧
      ∀ i x y, Num_d i x → Num_d (f i) y → B.model.PairMember B.pair_l x y G := by
  let h := FirstOrderSemantics.model_models_l Z
  let V := (PureFinalTransfer.E h).model
  let w := PureFinalArithmetic.w V
  have hw : B.model.IsOmega w := by
    change B.model.IsOmega (PureFinalArithmetic.w (PureFinalTransfer.E h).model)
    rw [PureFinalArithmetic.omega_final]
    exact PureNaturalInduction.omega_project h
  have eq : w = B.omega := B.zf.1.eq_of_same_members w B.omega fun x =>
    ⟨hw.2 B.omega B.natural.1 x, B.natural.2 w hw.1 x⟩
  obtain ⟨c, rfl⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m pf
  obtain ⟨G, g, hG⟩ := program_graph_m h c
  have kg : B.model.IsSetFunctionFromTo B.pair_l G w w := g
  refine ⟨G, eq ▸ kg, fun i x y nx ny => ?_⟩
  have ex := (PureStandardCut.std_num_iff_m h i).mp nx
  have ey := (PureStandardCut.std_num_iff_m h (Logic.Arithmetic.PrimitiveRecursive.eval_l c i)).mp ny
  have edge := (hG (value_l (ℳ := reduct_m (PureZFCModels.models h)) i)
    (value_l (ℳ := reduct_m (PureZFCModels.models h))
      (Logic.Arithmetic.PrimitiveRecursive.eval_l c i))).mpr
      (Model.Arithmetic.PrimitiveRecursive.numeral_m (pure_models_pa_m h) c i)
  change B.model.PairMember B.pair_l _ _ G at edge
  rw [numeral_val_m, numeral_val_m] at edge
  rw [ex, ey]
  exact edge

theorem decode_exists_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC) {v : Nat → B.model.Domain}
    (num : ∀ n, Num_d n (v n)) : ∃ g, Decode_d B.pair_l g v := by
  have pr (i : Fin 4) : primitive_l (column_l i) := by
    have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases_i with rfl | rfl | rfl | rfl
    · exact GhSyntax.tag_pr
    · exact GhSyntax.left_pr
    · exact GhSyntax.right_pr
    · exact GhSyntax.rest_pr
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (fun j => primitive_graph_l B Z (pr j))
  exact ⟨g, num, fun j => (hg j).1.1, fun j n => (hg j).2 n _ _ (num n) (num _)⟩

end YesMetaZFC.SetTheory.Multiverse.GhTruth
