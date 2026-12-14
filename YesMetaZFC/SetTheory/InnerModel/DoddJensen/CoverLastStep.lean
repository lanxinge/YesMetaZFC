import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverInitialMice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerAlternative

/-! # 可数交失败时的新低子集只能出现在最后一步

若 K 的某个 κ 子集不在低部，低部幂集是 K 小集。真初段的全部
测度决定因而有统一的 K 参数。大层的稳定性将缺口压在一个小层的紧后继上。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U a X V : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (h : Dj_lift_d k ω μ δ κ τ η B j A Φ) (u : Ed_filter_d I j κ κ U)
  (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
  (wide : Lr_wide_d ω κ) (br : Dj_break_d k ω κ Q U a X V)
include hw inf h u sq agree wide br

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "J" => kp_pair_l (ZF.modelsKP W)

omit hw inf h u sq agree wide br in
/-- 前驱层是一个不在 K 小集中的后继，其每个元素却分别是 K 小集。 -/
def Dj_last_d (l : M.Models KP) (ω κ U a X V : M.Domain) : Prop :=
  (∃ b Y, M.SuccessorOf a b ∧ Ja_value_d U b Y ∧ Ja_step_d U Y X ∧ Dj_small_d l ω κ Y) ∧
  (∀ z, M.mem z X → Dj_small_d l ω κ z) ∧
  (∃ x r, M.mem x V ∧ ¬ Dj_lower_d l x ∧ M.SuccessorOf r κ ∧ Ra_generated_d l ω U X r x) ∧
  ¬ Dj_iterable_d l κ X V

namespace Dj_break_d
variable (wk : M.mem ω κ)
include wk

private theoremₛ last_l {P} (pow : Dj_lower_power_d k κ P) (sm : Dj_small_d k ω κ P) :
    Dj_last_d k ω κ U a X V := by
  have amen := h.amen_l Z hw u sq agree
  have pred x (xu : M.mem x U) := ((u x).mp xu).1
  obtain_dep ⟨x, xv, miss⟩ := br.escape_l C hw wk pred amen sm
  have xk := br.stage.ultra.base.bounds x xv
  have xx := (br.cut.1 x xv).1
  have out : ¬ Dj_lower_d k x := fun lx => miss ((pow x).mpr ⟨xk, lx⟩)
  obtain_dep ⟨⟨r, kr, gen⟩, b, Y, step, ly, next, xy⟩ :=
    br.nonlower_l C hw inf h u sq agree wide xx xk out
  have ba := step.predecessor_mem
  have ob := br.ordinal.mem ba
  have sy : Dj_small_d k ω κ Y := by
    by_cases ky : M.mem κ Y
    · obtain_dep ⟨F, cf, cut⟩ := amen P sm
      have fu z (zf : M.mem z F) := (cut.1 z zf).2
      have same z (zy : M.mem z Y) : M.mem z U ↔ M.mem z F := by
        refine ⟨fun zu => cut.2 z ((pow z).mpr ⟨pred z zu, ?_⟩) zu, fu z⟩
        exact br.proper_l C hw inf h u sq agree wide ba ly zy (pred z zu)
      have lf := ja_value_congr_l K ob ly same
      apply Classical.byContradiction
      intro large
      obtain_dep ⟨T, jump, _, tr, stable⟩ := dj_stable_step_l C hw wk cf h.limit.1
        (fun z zf => pred z (fu z zf)) ob lf ky large
      have actual : Ja_step_d U Y T := by
        apply ja_step_congr_l K jump
        intro t tt z zt
        exact ⟨fu z, fun zu => (same z (stable z (tr t tt z zt) (pred z zu))).mp zu⟩
      exact xy (stable x (ja_step_unique_l K next actual ▸ xx) xk)
    · have bk : M.MemberSubset b κ := by
        rcases KP.ordinal_trichotomy_l k ob h.limit.1 with eq | lt | gt
        · exact eq ▸ fun _ h => h
        · exact h.limit.1.transitive b lt
        · exact (ky (ja_value_ordinals_l K ob ly κ gt)).elim
      exact dj_jensen_small_l C hw h.limit.1 wk ob bk ((h.toDj_hull_map_d.normal_l Z hw u).below_l Z ob ly ky)
  exact ⟨⟨b, Y, step, ly, next, sy⟩, amen.step_l C hw h.limit.1 wk (ja_value_trans_l K ly) sy next,
    ⟨x, r, xv, out, kr, gen⟩, fun it => out (it.subset_lower_l Z xx xk)⟩

theoremₛ last_or_lower_l :
    Dj_last_d k ω κ U a X V ∨ (∀ x, M.MemberSubset x κ → Dj_core_d k ω x → Dj_lower_d k x) := by
  let v : D.Domain := ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩
  have cv : D.IsCardinal J v := (h.regular_l Z hw sq agree).isCardinal
  rcases dj_lower_power_alternative_l C hw wk cv with all | ⟨_, pow, sm⟩
  · exact .inr all
  · exact .inl (br.last_l C hw inf h u sq agree wide wk pow sm)

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
