import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageImage
import YesMetaZFC.SetTheory.InnerModel.TransitiveClass

/-! # 相对构造类中的单测度后继

在相对模型内运行原来的后继算子。相对模型的坏商见证也会在外部成立，
因而外部良基时内部必产生同一个良基后继及其常值箭头。
-/

namespace YesMetaZFC.SetTheory.InnerModel
universe u v
theorem Im_d.dj_stage_l {M : Structure.{u}} {N : Structure.{v}} {e : N.Domain → M.Domain}
    (h : Im_d (M := M) (N := N) e) (W : N.Models KPi) (Z : M.Models KPi)
    {d x u : N.Domain} (stage : Dj_stage_d (e d) (e x) (e u)) : Dj_stage_d d x u := by
  let k := (KPi.models_iff_l.mp W).1
  let l := (KPi.models_iff_l.mp Z).1
  obtain_dep ⟨a, oa, lev⟩ := stage.level
  obtain_dep ⟨b, rfl⟩ := h.ord a oa
  have ob := (KP.kp_ord_image_l k l e h.inj h.full).mpr oa
  obtain_dep ⟨C, hC⟩ := ja_value_exists_l W u b
  have eq : C = x := h.inj (ja_value_unique_l Z (hC.image_l e h.inj h.full) lev)
  subst C
  exact (dj_stage_image_iff_l k l e h.inj h.full ob hC).mpr stage

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} {S : M.Domain} (Z : M.Models ZF) (tr : M.TransitiveSet S)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "Nₛ" => la_model_l S K₀
include Z tr

theorem la_measure_successor_l {D X U b Y V j : M.Domain} (hD : La_d S D) (hX : La_d S X) (hU : La_d S U)
    (stage : Dj_stage_d D X U) (next : Dj_succ_d D X U b Y V j) :
    La_d S b ∧ La_d S Y ∧ La_d S V ∧ La_d S j := by
  let W := la_model_zf_l S Z tr
  let k := ZF.modelsKP W
  let l := ZF.modelsKP Z
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K₀ tr
  have inner := (la_inner_l Z tr).dj_stage_l (ZF.models_kpi_l W) K₀
    (d := ⟨D, hD⟩) (x := ⟨X, hX⟩) (u := ⟨U, hU⟩) stage
  obtain_dep ⟨r, result, _⟩ := dj_succ_out_total_l W inner
  rcases result with ⟨b₀, y, v, f, _, _, _, good⟩ | ⟨_, bad⟩
  · have out : Dj_succ_d D X U (e b₀) (e y) (e v) (e f) := good.image_l k l e ei full
    obtain ⟨eb, ey, ev, ef⟩ := out.unique_l Z next
    have hb : La_d S (e b₀) := b₀.property
    have hy : La_d S (e y) := y.property
    have hv : La_d S (e v) := v.property
    have hf : La_d S (e f) := f.property
    rw [eb] at hb
    rw [ey] at hy
    rw [ev] at hv
    rw [ef] at hf
    exact ⟨hb, hy, hv, hf⟩
  · exact (dj_succ_disjoint_l l next (bad.image_l k l e ei full)).elim

end YesMetaZFC.SetTheory.InnerModel.Relative
