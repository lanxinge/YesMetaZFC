import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterGenerator
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLast

/-! # 定义程序的参数和支撑共用一个极限界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d P i x a b A V n z t h D p w α η : M.Domain}
variable {B U ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在实际投射层中同时容纳两个界和一份有限支持。
取较早 Jensen 层的高度而非支持的后继，保证新界仍为极限。 -/
theoremₛ Rg_level_d.term_bound_l (hw : M.IsOmega ω) (layer : Rg_level_d k ω c X θ n D ρ)
    (hs : Spred_d I c X B R) (dr : M.mem d ρ) (br : M.mem b ρ)
    {g : Ru_kind M} (term : Rp_term_d ω ρ hs g p h) :
    ∃ η, M.mem η ρ ∧ M.IsLimitOrdinal η ∧ M.mem d η ∧ M.mem b η ∧ Rp_term_d ω η hs g p h := by
  haveₛ⟨_,_,U,lb,lu,hu,_⟩ := layer.initial
  haveₛ⟨P,px,fin,sub,form⟩ := term
  have cu := (ja_value_closed_l K lb.1 lu).1
  haveₛ⟨du,od⟩ := (hu _).mp dr
  haveₛ⟨bu,ob⟩ := (hu _).mp br
  have low : M.MemberSubset ρ U := fun _ t => ((hu _).mp t).1
  have pu := rd_finite_mem_l Z hw cu du fin (fun _ x => low _ (sub _ x))
  haveₛ⟨w,wu,db⟩ := cu.pair_l k du bu
  haveₛ⟨z,zu,tag⟩ := cu.pair_l k wu pu
  haveₛ⟨i,ib,V,lv,zv⟩ := (ja_limit_l K lb lu z).mp zu
  have tv := ja_value_trans_l K lv
  haveₛ⟨wv,pv⟩ := tag.mem_l M tv zv
  haveₛ⟨dv,bv⟩ := db.mem_l M tv wv
  haveₛ⟨η,eu,high⟩ := ja_ordinal_part_l Z lb.1 lu (ja_value_mem_l K ib lv lu)
  have height : Ra_height_d η V := high
  have lim := height.nonempty_limit_l Z (lb.1.mem ib) lv dv
  refine ⟨η,(hu η).mpr ⟨eu,lim.1⟩,lim,(height _).mpr ⟨dv,od⟩,(height _).mpr ⟨bv,ob⟩,
    P,px,fin,fun a ap => ?_,form⟩
  exact (height _).mpr ⟨tv _ pv _ ap,((hu _).mp (sub _ ap)).2⟩

/-- 供定义代表的语言在源里能合并两次低级查询。 -/
theoremₛ Ru_ready_d.joint_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M}
    (ready : Ru_ready_d k ω c X d g) :
    g.low X ∧ ∃ j, M.mem j ω ∧ Rp_joint_d X g j := by
  cases g with
  | one => exact ⟨trivial,rp_joint_one_l hw⟩
  | step _ _ _ _ =>
    haveₛ⟨ht,stage⟩ := ready
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    exact ⟨fun _ t => sub _ ((height _).mp t).1,stage.layer.joint_l Z hw oa lx ht hs cl⟩

end YesMetaZFC.SetTheory.InnerModel
