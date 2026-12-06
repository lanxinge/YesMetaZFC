import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredCounterPayoff

/-! # ω 个 Woodin 及其上一个可测基数推出 L(ℝ) 满足 AD

把携带正规测度的返回图与原实数吸收同步，在吸收极限后迭代到测试壳高度之上。
末模型中的决定收益与原反例逐对象相同，规范胜策传回同一实数族。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

theorem wd_lr_ad_l {ω A κ : M.Domain} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω A)
    (bound : M.IsSetFunctionFromTo I A ω κ) (meas : Measurable_d I κ) :
    M.SatisfiesSentence Axioms.lr_ad :=
  Classical.byContradiction (nm_counterexample_close_l hZFC hw seq bound meas)

end YesMetaZFC.SetTheory.LargeCardinal
