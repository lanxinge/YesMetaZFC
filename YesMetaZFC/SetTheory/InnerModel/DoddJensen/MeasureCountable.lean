import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSample
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportWellFounded
open scoped YesMetaZFC.Tactic.Slim

/-! # 任意外部可数交非空蕴含单测度前鼠模型可迭代
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ U X : M.Domain}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_stage_d.countable_iterable_l (hw : M.IsOmega ω)
    (st : Dj_stage_d κ X U) (cc : Dj_cc_d ω κ U) : Dj_iterable_d k κ X U :=
  st.iterable_l C hw (cc.sample_l C hw st.ordinal st.ultra.base st.tails)

/-- 正则终点的闭无界滤子迹有可数交。 -/
theoremₛ dj_club_cc_l (hw) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    {F} (club : Oc_club_filter_d κ F) (cut : Ra_cut_d F X U) : Dj_cc_d ω κ U := by
  intro P fn
  have ff := fn.mono_target_l (fun A au => (cut.1 A au).2)
  haveₛ⟨H, hh, meet⟩ := oc_filter_small_inter_l via []
  haveₛ⟨x, xh, _⟩ := hh.2 ω wκ
  exact ⟨x, hh.1.1 x xh, fun i A ia => meet i A ia x xh⟩

/-- 每个以不可数正则基数上的 club 滤子迹为测度的实际前鼠模型都有任意序数长的规范历史。 -/
theoremₛ dj_club_iterable_l (Z : M.Models ZFC) {ω κ X U F}
    (hw wκ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club cut st) :
    Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) κ X U :=
  st.countable_iterable_l Z hw (dj_club_cc_l Z hw wκ reg club cut)

end YesMetaZFC.SetTheory.InnerModel
