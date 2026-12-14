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

theoremₛ dj_core_definable_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) :
    Im_class_d (N := dj_core_model_l Z ω) Z Subtype.val :=
  ⟨(dj_core_inner_l Z ω).ord, ω, dj_core_class_l Z hw⟩

/-- K 中每个遗传大小不超过 μ 的集合族都可以用 μ⁺ 编号。 -/
theoremₛ dj_core_count_l (no : ¬ Im_measurable_d Z) {w μ κ P : D.Domain}
    (wo : D.IsOmega w) (inf : D.IsInfiniteCardinal I w μ) (hk : D.IsHartogsNumber I κ μ)
    (small : ∀ x, D.mem x P → Hmem_d I κ x) : D.CardinalLessOrEqual I P κ := by
  have all (x : D.Domain) (xp : D.mem x P) := And.intro (small x xp) (dj_core_internal_l Z hw wo x)
  rcases dj_hereditary_alternative_l (dj_core_zfc_l C hw) wo inf hk all with size | ⟨F,_,zfc,d,_,meas⟩
  · exact size
  · have bad : Im_measurable_d W := ⟨ja_model_l W F, Subtype.val, zfc, ja_class_l W F, d, meas⟩
    exact (no (bad.up_l (dj_core_definable_l Z hw))).elim

theoremₛ dj_core_gch_l (no) : GCH_d I := by
  intro w μ P κ wo inf power hk
  apply ZF.hartogs_power_eq_l I W power hk
  have self := ZF.exists_inclusionInjection W I (source := μ) (target := μ) (fun _ h => h)
  have lim := (ZFC.hartogs_regular_l I (dj_core_zfc_l C hw) wo inf hk).isLimitOrdinal
  exact dj_core_count_l C hw no wo inf hk (fun x xp =>
    ZF.hmem_of_subset_l I W lim inf.1.1.transitive ((power x).mp xp) ((hk.2 μ inf.1.1).mpr self) self)

include hw in
theoremₛ dj_core_zfc_gch_l (no) : D.Models (ZFC_GCH kpair_convention_l) := by
  refine ⟨W.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact (dj_core_zfc_l C hw).2 s hs
  · rw [Structure.satisfiesSentence_iff]
    exact fun f => (gch_sat_l I W.1 ⟨Fin.elim0, f⟩).mpr (dj_core_gch_l C hw no)

end YesMetaZFC.SetTheory.InnerModel
