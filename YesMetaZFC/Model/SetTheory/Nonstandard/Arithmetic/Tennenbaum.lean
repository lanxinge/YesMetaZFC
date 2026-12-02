import YesMetaZFC.Model.Arithmetic.PA.TennenbaumMul
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Order

/-! # 非标准内部 ω 的加法不可计算 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open Arithmetic (num_l)
open Arithmetic.PA (presentation_m tennenbaum_m tennenbaum_mul_m)
open Logic.Arithmetic.Recursive (Rec_d)
set_option autoImplicit false
universe u
variable {M : Structure.{0,0,0,u} ℒ}

/-- 内部 ω 中有外部不可达的点时，在任何可数呈现中加法都不可计算。 -/
theorem pure_tennenbaum_m (h : Theory.Models M PureModel.theory)
    (non : ∃ a : num_l (reduct_m (PureZFCModels.models h)), ¬ Acc (PureModel.membership M) a.val)
    (e : presentation_m (reduct_m (PureZFCModels.models h))) : ¬ Rec_d e.add_l :=
  tennenbaum_m (pure_models_pa_m h) (non.imp (fun a n s => n ((pure_acc_iff_m h a).mpr s))) e

/-- 同一个非标准内部 ω 的乘法在任何可数呈现中都不可计算。 -/
theorem pure_tennenbaum_mul_m (h : Theory.Models M PureModel.theory)
    (non : ∃ a : num_l (reduct_m (PureZFCModels.models h)), ¬ Acc (PureModel.membership M) a.val)
    (e : presentation_m (reduct_m (PureZFCModels.models h))) : ¬ Rec_d e.mul_l :=
  tennenbaum_mul_m (pure_models_pa_m h) (non.imp (fun a n s => n ((pure_acc_iff_m h a).mpr s))) e

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
