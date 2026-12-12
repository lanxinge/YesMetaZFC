import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreCounting
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.InnerModel.MeasurableClass

/-! # Dodd–Jensen 核心模型的 GCH

在 K 内做凝聚和计数。若某个幂集超界，比较就给出 K 中具有可测基数
的 J[F]；复合两个可定义内类，得到原背景的可测基数内模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {ω : M.Domain} (hw : M.IsOmega ω)
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "I" => kp_pair_l (ZF.modelsKP W)

theorem dj_core_definable_l (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    Im_class_d (N := dj_core_model_l Z ω) Z Subtype.val :=
  ⟨(dj_core_inner_l Z ω).ord, ω, dj_core_class_l Z hw⟩

theorem dj_core_gch_l (no : ¬ Im_measurable_d Z) : GCH_d I := by
  intro w μ P κ wo inf power hk
  apply ZF.hartogs_power_eq_l I W power hk
  have all (x : D.Domain) (xp : D.mem x P) :=
    And.intro ((power x).mp xp) (dj_core_internal_l Z hw wo x)
  rcases dj_power_alternative_l (dj_core_zfc_l C hw) wo inf hk all with size | ⟨F, _, zfc, d, _, meas⟩
  · exact size
  · have bad : Im_measurable_d W := ⟨ja_model_l W F, Subtype.val, zfc, ja_class_l W F, d, meas⟩
    exact (no (bad.up_l (dj_core_definable_l Z hw))).elim

include hw in
theorem dj_core_zfc_gch_l (no : ¬ Im_measurable_d Z) : D.Models (ZFC_GCH kpair_convention_l) := by
  refine ⟨W.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact (dj_core_zfc_l C hw).2 s hs
  · rw [Structure.satisfiesSentence_iff]
    exact fun f => (gch_sat_l I W.1 ⟨Fin.elim0, f⟩).mpr (dj_core_gch_l C hw no)

end YesMetaZFC.SetTheory.InnerModel
