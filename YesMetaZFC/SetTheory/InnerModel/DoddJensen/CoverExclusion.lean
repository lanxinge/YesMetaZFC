import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerSuccessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubTower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffRelations

/-! # 可数交与首次出现 K 外关系不相容
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ Q X U V a B : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (no : ¬ Im_measurable_d Z)
include hw no

/-- 在包含全部 K 低关系的可数完备前鼠模型上，宏后继不再添加低关系。
先在高正则点取最大可迭代层，再逐次扩大代表族，将关系表拉回。 -/
theoremₛ Dj_stage_d.successor_core_l {x} (sq : M.IsCartesianProduct I Q κ κ)
    (agree : Dj_agree_d k ω κ Q X) (st : Dj_stage_d κ X V)
    (cc : Dj_cc_d ω κ V) (bound : ∀ z, M.mem z U → M.MemberSubset z κ)
    (cut : Ra_cut_d U X V) (step : Ja_step_d U X B) (xb : M.mem x B)
    (low : M.MemberSubset x κ ∨ M.MemberSubset x Q) : Dj_core_d k ω x := by
  obtain_dep ⟨_,_,_,_,_,d⟩ := (st.countable_iterable_l C hw cc).ambient_l C hw
    (fun z zv => (cut.1 z zv).1) no
  obtain_dep ⟨H,t⟩ := d.tower_l C hw sq agree cc
  exact d.low_l Z hw sq (t.low_l Z bound cut step sq xb low) low

local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))

/-- 第一处缺失的前驱层若有可数交，其完整迹所在的极限层已经包含
K 的全部 κ 子集和二元关系，故紧邻的后继不可能出现所选反例。 -/
theoremₛ Dj_break_d.no_cc_l {d} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
    (amen : Dj_amen_d k ω d.val U) (br : Dj_break_d k ω d.val Q U a X V) :
    ¬ Dj_cc_d ω d.val V := by
  intro cc
  have it := br.stage.countable_iterable_l C hw cc
  obtain_dep ⟨b,Y,ba,cut,_⟩ := it.cutoff_l C hw wk sq br.ordinal br.level br.cut
    (fun _ => br.escape_l C hw wk bound amen)
  have sub := ja_value_mono_l K ba cut.layer br.level
  have agree : Dj_agree_d k ω d.val Q X := fun R cr kind => sub R (kind.elim
    (fun rk => (cut.power_l C hw wk card rk).mpr cr)
    (fun rq => (cut.relation_l C hw wk card sq rq).mpr cr))
  obtain_dep ⟨T,R,_,step,rt,rel,miss,_⟩ := br.fresh
  exact miss (br.stage.successor_core_l C hw no sq agree cc bound br.cut step rt rel)

omit no in
/-- 正规测度在 K 的小族上有迹，且其全部 K 正集具有外部可数交，则存在可测内模型。
这里不需要逆坍塌，也不要求 U 本身是 K 中的集合。 -/
theoremₛ Dj_normal_d.measurable_l {d} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (m : Dj_normal_d d.val B U) (sq : M.IsCartesianProduct I Q d.val d.val)
    (agree : Dj_agree_d k ω d.val Q B) (amen : Dj_amen_d k ω d.val U)
    (cc : Dj_cc_d ω d.val V) (pos : ∀ x, M.mem x U → Dj_core_d k ω x → M.mem x V) :
    Im_measurable_d Z := by
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨a,H,W,br⟩ := m.break_l C hw wk sq agree amen none
  have sub : M.MemberSubset W V := fun x xw => pos x (br.cut.1 x xw).2
    (br.old x (br.cut.1 x xw).1 (.inl (br.stage.ultra.base.bounds x xw)))
  exact br.no_cc_l C hw none wk card sq m.ultra.base.bounds amen
    (fun _ fn => cc _ (fn.mono_target_l sub))

end YesMetaZFC.SetTheory.InnerModel
