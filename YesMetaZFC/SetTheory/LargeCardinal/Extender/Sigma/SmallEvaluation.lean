import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageEarlyWitness
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SmallSets
import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakSubsets

/-! # 低名字的值域给出可编号行族
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P i y a b r V n t h H D F : M.Domain}
variable {B J L Q T U G V' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 零次名字的值属于原函数值域的像。原值域自身可以含任意高的集合，
但有一个来自 H 的编号域，即名字所用的内部有限幂。 -/
theoremₛ Eu_action_d.small_range_l (word : Eg_word_d ω X d L X r)
    (rt : Rd_entry_d r T J) :
    ∃ V V', Ra_numbered_d H X V ∧ Rd_entry_d V V' j ∧ M.mem T V' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lim,lh,ht,dt,_⟩ := uq.source.levels
  haveₛ⟨n,a,f,tag,nw,inj,fx,fn⟩ := word
  haveₛ⟨D,dh,sp⟩ := (ja_generated_source_l Z hw lim.1 lh ((ht _).mp dt).1).space n nw
  haveₛ⟨V,vx,ran⟩ := uq.source.amenable.1.exists_l k .range fx fx fx
  haveₛ⟨V',_,vv⟩ := act.elementary.inject.1.2.2 _ vx
  have sur : Fn0_d D V f := (fn.at_l Z.1 sp).retarget_l fun _ _ t => (ran _).mpr ⟨_,t⟩
  refine ⟨V,V',⟨vx,D,f,dh,fx,sur,fun _ h => (ran _).mp h⟩,vv,(act.member_l Z vv rt).mpr ?_⟩
  refine uq.measures.all_l Z hw fun e _ y ry => ?_
  haveₛ⟨i,_,iy⟩ := (Ew_value_d.read_l tag).mp ry
  exact (ran _).mpr ⟨i,iy⟩

end YesMetaZFC.SetTheory.LargeCardinal
