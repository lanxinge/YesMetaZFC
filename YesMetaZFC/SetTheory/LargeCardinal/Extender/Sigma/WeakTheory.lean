import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SmallEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingRecovery

/-! # 移动极限理论的零次代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y a b r δ A V n H F β m : M.Domain}
variable {E B J L Q T U G ζ V' ρ τ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 移动的界落在 j(ζ) 以下。把 ζ 放进源投射层的一个更早闭层 V，
则商中整张理论都是 j(V) 的子集。若它属于商，就有零次名字。 -/
theoremₛ Eu_action_d.moving_name_l (dst : Rth_level_d k ω b Y β n E τ)
    (zr : M.mem ζ ρ) (img : Ra_image_union_d j ζ ζ')
    (tab : Rth_positive_d k ω b Y E τ ζ' p' T) (ty : M.mem T Y) :
    ∃ r, Eg_word_d ω X d L X r ∧ Rd_entry_d r T J := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := top.layer.initial
  haveₛ⟨i,ib,V,lv,zv⟩ := (ja_limit_l K lb lu _).mp ((hu _).mp zr).1
  have vu := ja_value_mem_l K ib lv lu
  have tv := ja_value_trans_l K lv
  have cv := (ja_value_closed_l K (lb.1.mem ib) lv).1
  haveₛ⟨V',_,vv⟩ := map.inject.1.2.2 _ (ux _ vu)
  have tr : M.TransitiveSet V' := by
    transferₛ from tv via map.delta using [vv] reading Formula.satisfies_isTransitive_iff
  have cl : Rd_closed_d V' := by
    transferₛ from cv via map.delta using [vv,k,rd_step_delta_l] reading rd_closed_sat_l
  have sub : M.MemberSubset ζ' V' := by
    intro x xz
    haveₛ⟨a,az,y,ay,xy⟩ := (img _).mp xz
    have av := tv _ zv _ az
    have yv : M.mem y V' := by transferₛ from av via map.delta using [ay,vv] reading Formula.satisfies_mem_iff
    exact tr _ yv _ xy
  haveₛ⟨δ,_,zz⟩ := map.inject.1.2.2 _ (ux _ (hu _ |>.mp zr).1)
  have dv : M.mem δ V' := by transferₛ from zv via map.delta using [zz,vv] reading Formula.satisfies_mem_iff
  haveₛ⟨m,succ,_⟩ := hw.1.2 _ dst.unfold_l.1
  have line : Rth_table_d k ω b Y β m ζ' p' T :=
    .inr ⟨n,succ.predecessor_mem,E,τ,succ,dst,tab⟩
  exact act.small_name_l Z top lb lu hu ux vu vv ty
    (line.bounded_l Z hw cl (cl.naturals_l Z hw dv) sub)

end YesMetaZFC.SetTheory.LargeCardinal
