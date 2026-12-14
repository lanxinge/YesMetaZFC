import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageSuccessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSmall
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff

/-! # 首缺口的临界生成界

同一有界新码的临界壳若坍塌到真初段，该码就已经出现在首缺口以前。
因此不是只在一个可能较小的层，而是在该后继本身得出 δ-生成与 K 内的大小界。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω δ η R E a H X G u x : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wd : M.mem ω δ) (ed : M.mem η δ)
  (gap : Ra_first_gap_d R η E a H X)
  (lh : Ja_value_d G a H) (step : Ja_step_d G H X) (it : Dj_iterable_d k δ X G)
include hw wd ed gap lh step it

theoremₛ Ra_first_gap_d.critical_l
    (ue : M.mem u η) (inX : M.mem x X) (rel : Ra_bounded_d u x) (out : ¬ M.mem x E) :
    Ra_generated_d k ω G X δ x ∧ Dj_small_d k ω δ X ∧ Dj_small_d k ω δ H := by
  have od := (it.stage_l Z).ordinal
  have ud := od.transitive η ed u ue
  obtainₛ Q,sq := ⟪δ ×ₖ δ⟫
  obtain_dep ⟨c,oc,ac⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨X',lx⟩ := ja_value_exists_l K G c
  obtain rfl := ja_step_unique_l K step (ja_successor_l K gap.ordinal ac lh lx)
  obtain_dep ⟨b,Y,V,ob,bc,ly,_,_,inY,_,_,gen⟩ :=
    it.critical_segment_l Z hw oc lx sq inX
      ((ra_bounded_iff_l sq).mp (rel.mono_l (od.transitive u ud)))
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k gap.ordinal ob with eq | lt | gt
    · subst b
      exact (out (gap.old ue (ja_value_unique_l K ly lh ▸ inY) rel)).elim
    · exact lt
    · exact (out (gap.old ue (ja_value_mono_l K (gap.ordinal.transitive b gt) ly lh x inY) rel)).elim
  have eq : b = c := Z.1.eq_of_same_members b c fun z =>
    ⟨bc z,fun zc => ((ac z).mp zc).elim (ob.transitive a ab z)
      (fun ze => (Z.1.eq_of_same_members z a ze).symm ▸ ab)⟩
  subst b
  obtain rfl := ja_value_unique_l K ly lx
  have small := it.critical_small_l C hw wd gen
  have spec := ja_step_spec_l K step
  exact ⟨gen,small,small.sub_l Z hw od (small.1.transitive_l Z spec.2.2) spec.2.1⟩

end YesMetaZFC.SetTheory.InnerModel
