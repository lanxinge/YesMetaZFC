import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverExclusion

/-! # 正则点的最大 club 层必遗漏某个 K 关系

若低关系齐全，后继保真给出的 K 子集仍在原层中。最大层的后继却有新的
平稳且余平稳子集。这里使用背景正则性，不要求后继基数的共尾度下界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ Q U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
open Ideal
include hw

theoremₛ Dj_club_top_d.missing_l {F}
    (no : ¬ Im_measurable_d Z) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (top : Dj_club_top_d k κ F b Y V)
    (sq : M.IsCartesianProduct I Q κ κ) : ¬ Dj_agree_d k ω κ Q Y := by
  intro agree
  obtain_dep ⟨B,A,_,step,ab,miss,_,_,_,stat,_⟩ := top.split_l C hw wk reg club
  obtain_dep ⟨_,_,cut,it,_⟩ := top
  have cc := dj_club_cc_l C hw wk reg club cut
  exact miss (agree A ((it.stage_l Z).successor_core_l C hw no sq agree cc
    (fun x xf => ((club x).mp xf).1) cut step ab (.inl stat.1)) (.inl stat.1))

/-- 在正则点以 club 为测度的完整截断层，已经迫使某个内模型有可测基数。 -/
theoremₛ Dj_cutoff_d.club_measurable_l {F}
    (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (cut : Dj_cutoff_d k ω κ F V b Y) : Im_measurable_d Z := by
  apply Classical.byContradiction
  intro no
  rcases dj_club_top_or_measurable_l C hw wk reg club cut.iterable with
    ⟨a,B,P,top⟩ | ⟨cm,_,d,_,meas⟩
  · let d : D.Domain := ⟨κ,dj_core_ordinal_l Z κ reg.isCardinal.1⟩
    have im := dj_core_inner_l Z ω
    have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) reg.isCardinal
    obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
    apply top.missing_l C hw no wk reg club sq
    have ba := top.2.2.2.2 b ⟨cut.limit.1,Y,V,cut.iterable,cut.trace,cut.layer,(cut.iterable.stage_l Z).index⟩
    intro x cx kind
    exact ja_value_mono_l K ba cut.layer top.2.1 x (kind.elim
      (fun xk => (cut.power_l C hw wk card xk).mpr cx)
      (fun xq => (cut.relation_l C hw wk card sq xq).mpr cx))
  · exact no ⟨ja_model_l Z F,Subtype.val,cm,ja_class_l Z F,d,meas⟩

end YesMetaZFC.SetTheory.InnerModel
