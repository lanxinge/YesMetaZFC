import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRelative
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComparison

/-! # 相对构造类中重建整条单测度迭代

外部可迭代性排除内部递归的每一个停点。内部历史向外保持且唯一，
因此在任意序数阶段读出的载体与测度就是同一外部迭代层。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {S : M.Domain} (Z : M.Models ZF) (tr : M.TransitiveSet S)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "Nₛ" => la_model_l S K₀
include Z tr

theorem la_measure_iterate_l {D X U i a Y V : M.Domain} (hD : La_d S D) (hX : La_d S X) (hU : La_d S U)
    (stage : Dj_stage_d D X U) (it : Dj_iterable_d k D X U) (at' : Dj_iterate_d k D X U i a Y V) :
    La_d S a ∧ La_d S Y ∧ La_d S V := by
  let W := la_model_zf_l S Z tr
  let l := ZF.modelsKP W
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K₀ tr
  have inner : Dj_iterable_d l (⟨D, hD⟩ : Nₛ.Domain) ⟨X, hX⟩ ⟨U, hU⟩ :=
    Dj_iterable_d.reflect_l e ei full W Z ((la_inner_l Z tr).dj_stage_l (ZF.models_kpi_l W) K₀
      (d := ⟨D, hD⟩) (x := ⟨X, hX⟩) (u := ⟨U, hU⟩) stage) it
  obtain_dep ⟨β, L, Q, G, K, U', c, R, suc, h, at'⟩ := at'
  have hist := (dj_history0_iff_l k).mp h
  have oi := hist.diagram.order.ordinal.mem suc.predecessor_mem
  let i₀ : Nₛ.Domain := ⟨i, la_ordinal_l S K₀ tr oi⟩
  have oi₀ := (KP.kp_ord_image_l l k e ei full (a := i₀)).mpr oi
  obtain_dep ⟨β₀, ob₀, s₀⟩ := KP.ordinal_successor_l l oi₀
  obtain_dep ⟨L₀, Q₀, G₀, K₁, V₀, h₀⟩ := inner β₀ ob₀
  have eq : e β₀ = β := ((image_successor_iff_l l k.1 e ei full).mp s₀).eq Z.1 suc
  have out := ((dj_history0_iff_l l).mp h₀).image_l l k e ei full
  have out' : Dj_history_d k D X U β (e L₀) (e Q₀) (e G₀) (e K₁) (e V₀) := eq ▸ out
  obtain ⟨_, eqQ, _, eqK, eqV⟩ := out'.unique_l Z hist
  have st : Dj_at_d (e Q₀) (e K₁) (e V₀) i a Y V c R := by simpa only [eqQ, eqK, eqV] using at'
  obtain_dep ⟨_, a₀, Y₀, U₀, _, _, _, _, ea, ey, eu, _, _⟩ := dj_at_pull_l l k e ei full st
  have ha : La_d S (e a₀) := a₀.property
  have hy : La_d S (e Y₀) := Y₀.property
  have hv : La_d S (e U₀) := U₀.property
  exact ⟨ea ▸ ha, ey ▸ hy, eu ▸ hv⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
