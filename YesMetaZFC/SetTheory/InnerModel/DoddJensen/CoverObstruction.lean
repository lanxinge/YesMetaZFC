import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSmall
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular

/-! # 临界点处有完整 K 关系时的第一个反例层

把正规滤子的判定域限制在 K。首次遗漏关系的前驱层包含临界点，
且不能是 K 中的 κ 小集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U X V a : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Dj_break_d (k : M.Models KP) (ω κ Q U a X V : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  level : Ja_value_d U a X
  cut : Ra_cut_d U X V
  stage : Dj_stage_d κ X V
  old : ∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → Dj_core_d k ω x
  large : ¬ Dj_small_d k ω κ X
  fresh : ∃ Y R s, Ja_step_d U X Y ∧ M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧
    ¬ Dj_core_d k ω R ∧ M.SuccessorOf s κ ∧ Ra_generated_d k ω U Y s R

variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_normal_d.break_l (wk : M.mem ω κ) (h : Dj_normal_d κ B U)
    (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q B)
    (amen : Dj_amen_d k ω κ U) (no : ¬ Im_measurable_d Z) :
    ∃ a X V, Dj_break_d k ω κ Q U a X V := by
  obtainₛ T, read := ⟪x ∈ B | Dj_core_d(ω,x)⟫
  obtain_dep ⟨a,X,Y,R,s,oa,lx,step,low,ry,rel,miss,stage,ks,gen⟩ := h.small_gap_l Z hw wk sq no
    (T := T) (fun x hx => ((read x).mp hx).1) (fun x xl kind =>
      let cx := dj_core_of_single_l Z (ω := ω) (.inl xl)
      (read x).mpr ⟨agree x cx kind,cx⟩)
  have fresh : ¬ Dj_core_d k ω R := fun r => miss ((read R).mpr ⟨agree R r rel,r⟩)
  have large : ¬ Dj_small_d k ω κ X := fun size =>
    fresh (amen.step_l C hw h.ordinal wk (ja_value_trans_l (ZF.models_kpi_l Z) lx) size step R ry).1
  have kx : M.mem κ X := by
    apply Classical.byContradiction
    intro nx
    have sub : M.MemberSubset a κ := by
      rcases KP.ordinal_trichotomy_l k oa h.ordinal with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact h.ordinal.transitive a lt
      · exact (nx (ja_value_ordinals_l (ZF.models_kpi_l Z) oa lx κ gt)).elim
    have plain := h.below_l Z oa lx nx
    balance [large, dj_jensen_small_l, h.ordinal]
  obtain_dep ⟨V, cut⟩ := ra_cut_exists_l k U X
  exact ⟨a, X, V, oa, lx, cut, (stage kx).restrict_l Z oa lx (fun _ h => h) kx cut,
    fun x xx kind => ((read x).mp (low x xx kind)).2, large, Y, R, s, step, ry, rel, fresh, ks, gen⟩

end YesMetaZFC.SetTheory.InnerModel
