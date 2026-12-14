import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSegment

/-! # 第一处遗漏关系的生成界

首个缺失后继必已含临界点。在这个后继中取 κ+1 和缺失关系生成的
规范壳，坍塌仍保持该关系。最小性迫使坍塌的层号等于后继本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ B j U Q : M.Domain} {Φ : List Lr_formula}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z
theoremₛ Dj_normal_d.below_l {a X} (h : Dj_normal_d κ B U)
    (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (low : ¬ M.mem κ X) :
    Jh_value_d a X := by
  have ultra := h.ultra
  have none y (yx : M.mem y X) (yu : M.mem y U) : False := by
    apply low
    apply (ja_value_closed_l K oa lx).1 .union y y y yx yx yx κ
    intro i
    constructor
    · intro ik
      obtain_dep ⟨T, tu, gt⟩ := h.tails i ik
      obtain_dep ⟨H, hu, hy, ht⟩ := ultra.base.meet y T yu tu
      obtain_dep ⟨x, xh⟩ := ultra.proper H hu
      exact ⟨x, hy x xh, gt x (ht x xh)⟩
    · rintro ⟨x, xy, ix⟩
      balance [h.ordinal.transitive, ultra.base.bounds]
  obtainₛ z, empty := ⟪∅[M]⟫
  exact ja_empty_l K empty (ja_value_congr_l K oa lx (fun y hy => iff_of_false (none y hy) (empty y)))

theoremₛ Dj_normal_d.small_gap_l {T} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (h : Dj_normal_d κ B U) (sq : M.IsCartesianProduct I Q κ κ) (no : ¬ Im_measurable_d Z)
    (sub : M.MemberSubset T B) (base : ∀ x, L_d x →
      (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x T) :
    ∃ a X Y R s, M.IsOrdinal a ∧ Ja_value_d U a X ∧ Ja_step_d U X Y ∧
      (∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x T) ∧
      M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R T ∧
      (M.mem κ X → Dj_stage_d κ X U) ∧
      M.SuccessorOf s κ ∧ Ra_generated_d k ω U Y s R := by
  obtain_dep ⟨a, X, Y, R, oa, lx, step, low, ry, rel, miss, st⟩ := h.gap_l Z sq hw wk no sub
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨W, lw⟩ := ja_value_exists_l K U b
  have eq := ja_step_unique_l K step (ja_successor_l K oa ab lx lw)
  subst W
  have ky : M.mem κ Y := Classical.byContradiction fun n =>
    miss (base R ⟨b,Y,⟨ob,h.below_l Z ob lw n⟩,ry⟩ rel)
  obtain_dep ⟨s,ks,gen⟩ := ja_new_generated_l Z hw h.ordinal
    (fun x hx => .inl (h.ultra.base.bounds x hx)) oa lx step ky ry
    ((ra_bounded_iff_l sq).mpr rel) (fun rx => miss (low R rx rel))
  exact ⟨a, X, Y, R, s, oa, lx, step, low, ry, rel, miss, st, ks, gen⟩

end YesMetaZFC.SetTheory.InnerModel
