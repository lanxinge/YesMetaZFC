import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Owner
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ReflectFiber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateElementaryLevel

/-! # 供体中测试列的共同赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X R S d γ f g P i a A V n h H F L s T N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 合并后的测试集只要落在行号层内，外部的像赋值就能降到这一层。 -/
theoremₛ Eg_record_d.fiber_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (row : Eg_record_d k ω P L d F X)
    (levels : Ef_levels_d ω d H) (join : Ef_join_d H T) (tx : M.mem T X)
    (fiber : Es_fiber_d I ω L F H f) : ∃ g, M.mem g X ∧ Ef_fiber_d ω d H g := by
  haveₛ⟨_,n,model⟩ := row.model_l Z hw acc
  haveₛ⟨ol,lx,_⟩ := row.level_l Z
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,idx,_,_,_,fam⟩,_⟩ := row
  haveₛ⟨map,_,sub,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,_,_,_,crit,_⟩ := idx
  have wx := ja_value_trans_l K lx _ crit.source _ (crit.above_omega_l Z hw map)
  exact fam.fiber_l Z hw wx ol lx n (ZFCMinus.models_kp_l model) (ja_minus_separation_l model)
    map crit.image sub levels join tx fiber

/-- 供体中的测试列可在行号层内求解。像赋值即使在供体之外也可使用。 -/
theoremₛ Eg_record_d.owner_fiber_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L d F X) (og : M.IsOrdinal γ)
    (ln : InnerModel.Ja_value_d P γ N) (acc : Ra_acceptable_d k P γ)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L)
    (hn : M.mem H N) (levels : Ef_levels_d ω d H) (fiber : Es_fiber_d I ω L F H f) :
    ∃ g, M.mem g X ∧ Ef_fiber_d ω d H g := by
  haveₛ⟨lg,_,wd,_,θ,V,lt,_,lv,vx,agree,_⟩ := row.owner_l Z hw og ln acc inside large
  have cn := (ja_value_closed_l K og ln).1
  haveₛ⟨R,rn,ran⟩ := cn.exists_l k .range hn hn hn
  haveₛ⟨T,tn,un⟩ := cn.exists_l k .union rn rn rn
  have join : Ef_join_d H T := fun s => (un s).trans
    ⟨fun ⟨A,ar,sa⟩ => ((ran A).mp ar).elim fun i ia => ⟨i,A,ia,sa⟩,
      fun ⟨i,A,ia,sa⟩ => ⟨A,(ran A).mpr ⟨i,ia⟩,sa⟩⟩
  have wv := ja_value_trans_l K lv _ agree.index _ wd
  haveₛ⟨S,sv,space⟩ := ja_fseq_space_l Z hw lt lv wv agree.index
  refine row.fiber_l Z hw (fun a h => acc a (og.transitive _ lg _ h)) levels join
    (vx _ (agree.subset_l k (ja_value_closed_l K lt.1 lv).1 cn sv tn ?_)) fiber
  intro s st
  haveₛ⟨i,A,ia,sa⟩ := (join s).mp st
  haveₛ⟨_,fn⟩ := levels.1
  exact (space s).mpr ⟨i,(fn.bound_l ia).1,fn0_function_l k (levels.2 _ _ ia _ sa)⟩

end YesMetaZFC.SetTheory.LargeCardinal
