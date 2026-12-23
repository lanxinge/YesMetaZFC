import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Program
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProgram

/-! # 一级商由支撑与常值参数生成
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P i x y a b r V n z t h H : M.Domain}
variable {D F q p u w m B J L Q s U G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act

/-- 将代表函数编成一份带有限赋值的存在程序，默认值取低支撑本身。
程序反向也唯一指定商值，因此没有扩大到所有候选值的额外闭包要求。 -/
theoremₛ Eu_action_d.seed_program_l (lv : M.MemberSubset L V) (yy : M.mem y Y) :
    ∃ t h a i u, Rd_entry_d t h j ∧ Rp_key_d k ω V a i u ∧
      ∀ z, M.mem z Y → (Rs_run_d act.quot.target z u a i h ↔ z = y) := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := u1.order
  have tr := ja_value_trans_l K lx
  haveₛ⟨r,rg,ry⟩ := u1.collapse.onto y yy
  haveₛ⟨n,u,f,tag,nw,inj,fp,_⟩ := (u1.raw.node _).mp rg
  have fun' := ((u1.source.pool _).mp fp).entry_l Z u1.source.model hw oa lx u1.source.amenable
  have entry : Rs_def_d u1.source.model (n := 2) (fun v => Rd_entry_d (v 1) (v 0) f) :=
    fun'.reindex_l (Fin.cases (1 : Fin 2) fun _ => 0)
  haveₛ⟨a,m,D,w,i,t,code,iw,tx,read⟩ := Rs_def_d.binary_program_l Z u1.source.model hw tr
    u1.source.amenable.1 (Φ := fun z s => Rd_entry_d s z f) entry
  haveₛ⟨h,_,th⟩ := act.elementary.inject.1.2.2 _ tx
  haveₛ⟨p,pu,seed⟩ := act.seeds nw inj
  haveₛ⟨q,qh,cq⟩ := act.diagonal th
  have nq := (u1.raw.node _).mp (u1.collapse.function.bound_l qh).1
  refine ⟨t,h,a,i,u,th,⟨m,D,w,n,code,iw,nw,fn0_function_l k (inj.1.mono_target_l lv)⟩,
    act.program_l Z code iw pu qh ry ?_⟩
  intro e fe s v x ps qv xx
  obtain rfl := nq.unique_l k fe qv (cq e fe)
  have ns := (u1.raw.node _).mp (u1.collapse.function.bound_l pu).1
  haveₛ⟨s',sx,_,same⟩ := ns.value_l k fe
  have ct := (seed _ fe s).mp ps
  refine (read _ _ (same _ ps ▸ sx) xx).trans (Iff.trans ?_ (Ew_value_d.read_l tag).symm)
  exact ⟨fun hit => ⟨s,ct,hit⟩,fun ⟨w,cw,hit⟩ => cp0_unique_l Z.1 inj.1 fe cw ct ▸ hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
