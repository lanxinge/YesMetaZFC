import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.OwnerFiber
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportQuotient

/-! # 外部坏测试列的精确位置
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X S d γ f g P a b A V n H D F B L Q s T U W : M.Domain}
variable {N θ K : M.Domain}

/-- 全部前缀测试都在共同的 d⁺ 层 H 中，但按长度合并后，两边都看不到
这个集合。即便在外部，原字母表上也没有通过全部测试的赋值。 -/
structure Eg_missing_d (l : M.Models KP) (ω d L F H N U A f T : M.Domain) : Prop where
  levels : Ef_levels_d ω d A
  hit : Es_fiber_d (kp_pair_l l) ω L F A f
  distinct : M.IsSetInjectionFromTo (kp_pair_l l) f ω L
  pieces : ∀ n P, Rd_entry_d n P A → M.mem P H
  join : Ef_join_d A T
  owner : ¬ M.mem T N
  source : ¬ M.mem T U
  empty : ¬ ∃ g, Ef_fiber_d ω d A g

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 正测试逐项由低层测度读出。若其并集在任一侧，就能沿低层枚举
拉回到行号层，利用原索引图把像赋值降回去。 -/
theoremₛ Eg_floor_d.missing_l (hw : M.IsOmega ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (acc : Ra_acceptable_d k B L) (row : Eg_record_d k ω B L d F X)
    (wd : M.mem ω d) (hx : M.MemberSubset H X) (base : Ew_source_d k ω d L H F)
    (levels : Ef_levels_d ω d A) (hit : Es_fiber_d I ω L F A f)
    (inj : M.IsSetInjectionFromTo I f ω L) (miss : ¬ ∃ g, Ef_fiber_d ω d A g) :
    ∃ T, Eg_missing_d k ω d L F H N U A f T := by
  haveₛ⟨_,fn⟩ := levels.1
  obtainₛ W,ran := ⟪ranₛ(A)⟫ via (fn0_function_l k fn)
  obtainₛ T,un := ⟪⋃W⟫
  have join : Ef_join_d A T := fun s => (un s).trans
    ⟨fun ⟨P,pw,sp⟩ => ((ran _).mp pw).elim fun n np => ⟨n,P,np,sp⟩,
      fun ⟨n,P,np,sp⟩ => ⟨P,(ran _).mpr ⟨n,np⟩,sp⟩⟩
  have wh := ja_value_trans_l K floor.owner _ floor.low.index _ wd
  haveₛ⟨S,sh,seq⟩ := ja_fseq_space_l Z hw floor.limit floor.owner wh floor.low.index
  have sub : M.MemberSubset T S := by
    intro s st
    haveₛ⟨n,P,np,sp⟩ := (join _).mp st
    exact (seq s).mpr ⟨n,(fn.bound_l np).1,fn0_function_l k (levels.2 _ _ np _ sp)⟩
  have out (th : M.mem T H) : False := by
    haveₛ⟨g,_,sol⟩ := row.fiber_l Z hw acc levels join (hx _ th) hit
    exact miss ⟨g,sol⟩
  have cl := (ja_value_closed_l K floor.limit.1 floor.owner).1
  have cn := (ja_value_closed_l K og ln).1
  have cu := (ja_value_closed_l K floor.cut.ordinal floor.cut.level).1
  refine ⟨T,levels,hit,inj,?_,join,
    fun tn => out (floor.low.subset_l k cl cn sh tn sub),
    fun tu => out (floor.agree.subset_l k cl cu sh tu sub),miss⟩
  intro n P np
  haveₛ⟨Q,b,V,nq,_,_,bv,qv⟩ := hit.2 _ (fn.bound_l np).1
  exact (fn0_function_l k fn).1.2 _ _ _ nq np ▸ base.inside bv qv

end YesMetaZFC.SetTheory.LargeCardinal
