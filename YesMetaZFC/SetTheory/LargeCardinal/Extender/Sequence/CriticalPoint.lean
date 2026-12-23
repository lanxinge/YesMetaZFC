import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Decode
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 从一元主支撑恢复临界点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d d' P i x a b r A n z h D F χ μ E L : M.Domain}
variable {s U G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 临界点正是被接受且包含自身支撑的测试所显示的坐标的并集。
从右向左只读测度定义域，从左向右用一元主支撑和完整的一元幂。 -/
theoremₛ Eg_record_d.critical_l (hw : M.IsOmega ω) (row : Eg_record_d k ω P L d F X)
    (acc : Ra_acceptable_d k P L) (i : M.Domain) :
    M.mem i d ↔ ∃ a x z, Eg_answer_d P L X a x ∧ M.mem a x ∧ Rd_entry_d z i a := by
  haveₛ⟨A,χ,_,_,⟨μ,Y,j,b,S,idx,_,_,seq,fam⟩,_⟩ := id row
  constructor
  · intro id'
    haveₛ⟨map,_,sub,_⟩ := idx.recover_l Z hw
    haveₛ⟨_,lx,_,_,crit,dc,cl,card,_⟩ := idx
    have il := card.2.1.transitive _ cl _ ((card.2.1.mem cl).transitive _ dc _ id')
    haveₛ⟨z,zero,zw⟩ := hw.1.1
    haveₛ⟨n,succ,nw⟩ := hw.1.2 z zw
    haveₛ⟨a,inj,zi⟩ := eg_single_support_l Z (show Num_d 0 z from zero) succ il
    have src := ja_generated_source_l Z hw card.2.1 lx crit.source
    haveₛ⟨D,E,dx,sp,de,sq⟩ := src.spaces_l Z hw map crit.image nw
    have hit : Eg_hit_d F a D := (fam.trace_l Z seq X _ nw _ inj _ dx).mpr
      ⟨fun s => (sp s).mp,E,de,(sq a).mpr (inj.1.mono_target_l sub)⟩
    refine ⟨a,D,z,(row.read_l Z hw acc nw inj).mpr hit,(sp a).mpr ?_,zi⟩
    apply inj.1.retarget_l
    intro r x rx
    have eq : r = z := ((succ r).mp (inj.1.bound_l rx).1).elim
      (fun h => (zero _ h).elim) (Z.1.eq_of_same_members _ _)
    subst r
    exact (fn0_function_l k inj.1).1.2 _ _ _ zi rx ▸ id'
  rintro ⟨a,x,z,yes,ax,zi⟩
  haveₛ⟨U,au,xu⟩ := row.positive_l Z yes
  haveₛ⟨_,_,D,_,sp,measure⟩ := (fam.2.2 _ _).mp au
  have ad := ((measure x).mp xu).1 _ ax
  exact (((sp a).mp ad).bound_l zi).2

theoremₛ Eg_record_d.same_critical_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (left : Eg_record_d k ω P L d F X) (right : Eg_record_d k ω P L d' G Y) : d = d' := by
  obtain rfl := ja_value_unique_l K (left.level_l Z).2.1 (right.level_l Z).2.1
  exact Z.1.eq_of_same_members d d' fun i =>
    (left.critical_l Z hw acc i).trans (right.critical_l Z hw acc i).symm

end YesMetaZFC.SetTheory.LargeCardinal
