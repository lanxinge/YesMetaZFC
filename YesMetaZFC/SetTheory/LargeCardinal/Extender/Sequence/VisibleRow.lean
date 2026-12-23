import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.AllSupports

/-! # 新记录与唯一的索引行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e d P i A V t F p η χ L W G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 从任意一条首次出现的合法记录读出唯一的整张测度图。 -/
theoremₛ Eg_recorded_d.first_l (hw : M.IsOmega ω) (oe : M.IsOrdinal η)
    (lv : InnerModel.Ja_value_d P η V) (step : Ja_step_d P V W)
    (acc : Ra_acceptable_d k P η) (pw : M.mem p W) (out : ¬ M.mem p V)
    (read : Eg_recorded_d k ω P p) :
    ∃ t d F, KPair_d M p η t ∧ M.mem t V ∧ Eg_record_d k ω P η d F V ∧
      ∀ e G X, Eg_record_d k ω P η e G X → V = X ∧ d = e ∧ F = G := by
  haveₛ⟨L,t,X,d,F,tag,tx,row⟩ := read
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  obtain rfl := eg_appearance_l Z ol lx ht tx tag oe lv step pw out
  obtain rfl := ja_value_unique_l K lv lx
  exact ⟨t,d,F,tag,tx,row,fun _ _ _ other => row.unique_l Z hw acc other⟩

/-- 每一行都有可见的正记录。取临界点以下的一个坐标就够了。 -/
theoremₛ Eg_record_d.visible_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (row : Eg_record_d k ω P L d F X) (step : Ja_step_d P X W) :
    ∃ p t, KPair_d M p L t ∧ M.mem t X ∧ M.mem p P ∧ M.mem p W ∧ ¬ M.mem p X := by
  haveₛ⟨ol,lx,ht,_,A,χ,_,_,_,_,_,idx,_⟩ := row.level_l Z
  haveₛ⟨map,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,_,_,_,crit,_⟩ := idx
  haveₛ⟨i,id'⟩ := (crit.limit_l Z map).2.1
  haveₛ⟨_,_,_,⟨t,tx,⟨p,tag,pp⟩,_⟩,_⟩ := (row.critical_l Z hw acc i).mp id'
  exact ⟨p,t,tag,tx,pp,eg_appears_l Z ol lx ht tx tag step⟩

end YesMetaZFC.SetTheory.LargeCardinal
