import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedApplication
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CertifiedAppend
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateMovement

/-! # 从有逐行证据的根回收良基共尾枝
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X c R j d P i x a A V z h D F p u α β E B L : M.Domain}
variable {Q T U W G N K O : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 外部反例的两项见证分别与背景基数性及一元投影的可数完备性矛盾。 -/
theoremₛ Eg_certified_d.clear_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (acc : Ra_acceptable_d k A β) (seq : Eg_certified_d k ω A) :
    ¬ Eg_obstruction_d k ω A β := by
  rintro (⟨_,_,_,p,_,_,_,pa,_,_,no⟩ | ⟨i,U,d,F,ib,row,_,⟨u,ud,eq⟩,⟨D,G,read,fg,bad⟩,_⟩)
  · exact no ((seq.sequence_l k) p pa)
  have good : Ra_acceptable_d k A i := fun x h => acc x (ob.transitive _ ib _ h)
  rcases seq.checked_l Z hw good row with card | ⟨E,other,cc⟩
  · exact card.2 u ud eq
  have same := Z.1.eq_of_same_members D E fun a => (read a).trans (other a).symm
  subst E
  exact bad (cc G fg)

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include stage root lim lx acc

/-- 在逐次选取真实行的树上，根只需逐行认证。末端没有预给的扩张子序列、
共同段或谓词参数。给定枝经过一个实际生成的作用段时，从原树数据回收它。 -/
theoremₛ Itq_tree_d.recovery_l (seq : Eg_certified_d k ω A) (none : ¬ Im_woodin_d Z)
    (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N) (keep : Ek_hull_d N)
    (an : M.mem α N) (tn : M.mem T N) (on : M.mem O N) (gn : M.mem G N)
    (rn : M.mem R N) (ain : M.mem A N)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (gen : Ra_generated_d k ω D V d a) (wf : It_wf_branch_d Z ω α T O G B) (jb : M.mem j B) :
    M.mem B N := by
  rcases wf.moved_l CM stage.stage root lim lx acc stage.zero stage.labels tr ne l solve
    an tn on gn keep rn ain step gen jb with bn | fault | wd | ⟨bad,_⟩
  · exact bn
  · exact (stage.history.sound_l Z fault).elim
  · exact (none wd).elim
  exact (seq.clear_l Z stage.stage.tree.omega lim.1 acc bad).elim

end YesMetaZFC.SetTheory.LargeCardinal
