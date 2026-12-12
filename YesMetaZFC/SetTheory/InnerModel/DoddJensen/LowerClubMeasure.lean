import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClass

/-! # 无界 club 层在相对构造内模型中给出可测基数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ F U : M.Domain}

theorem Dj_club_class_d.total_l (Z : M.Models ZF) (h : Dj_club_class_d (ZF.modelsKP Z) κ F U) :
    Dj_total_d κ F U :=
  ⟨h.1, h.2.1, fun a Y oa ly ky uy => ((h.2.2.2 a Y oa).2 ly ky uy).stage_l Z⟩

variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k
local_alias "N" => ja_model_l z F

/-- 固定的 κ 要么有最大 club 层，要么在含全部序数的实际 ZFC 内模型中可测。 -/
theorem dj_club_top_or_measurable_l {D X V : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (it : Dj_iterable_d k D X V) :
    (∃ b B W, Dj_club_top_d k κ F b B W) ∨
    (N.Models ZFC ∧ (∀ a, M.IsOrdinal a → ∃ x : N.Domain, x.val = a) ∧
      ∃ d : N.Domain, d.val = κ ∧ Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l z F))) d) := by
  rcases dj_club_height_l Z hw wk reg club it with top | ⟨W, h⟩
  · exact .inl top
  · exact .inr ⟨ja_model_zfc_l z F, fun a oa => ⟨⟨a, ja_member_ordinal_l z F oa⟩, rfl⟩,
      ⟨κ, h.1⟩, rfl, (h.total_l z).measurable_l z hw wk⟩

end YesMetaZFC.SetTheory.InnerModel
