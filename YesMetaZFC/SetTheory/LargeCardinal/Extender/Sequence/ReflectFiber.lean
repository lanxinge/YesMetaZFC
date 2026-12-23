import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ChainUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 外部共同赋值在索引源内的回收
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R S j d f g P x a A V n H F α m B L s : M.Domain}
variable {T U G K : M.Domain}

/-- 把一列测试按长度合在一起。各测试的长度可从函数图的定义域读回。 -/
set_predicate Ef_join_d / ef_join_m (H T) in M :=
  ⟪∀ s, s ∈ T ↔ ∃ n A, rd_entry0_sat_l(n,A,H) ∧ s ∈ A⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一条外部赋值足以在源中得到实际赋值。只把有限测试的延长关系
送到目标，未要求分支本身在目标中或落在图的值域中。 -/
theoremₛ Eb_d.reflect_l (hw : M.IsOmega ω) (wx : M.mem ω X)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP)
    (sep : Sep_schema_d (rt_model_l X ne))
    (map : Ra_delta_map_d k X Y j) (de : Rd_entry_d d e j) (tu : Rd_entry_d T U j)
    (branch : Eb_d ω e U f) : ∃ g, M.mem g X ∧ Eb_d ω d T g := by
  haveₛ⟨R,rx,links⟩ := eb_links_l Z oa lx wx (map.inject.1.input_mem_of_pairMember de)
    (map.inject.1.input_mem_of_pairMember tu)
  haveₛ⟨S,_,rs⟩ := map.inject.1.2.2 R rx
  have ww := map.omega_l k Z hw wx
  have high : Eb_links_d ω e U S := by
    transferₛ from links via map.delta using [ww,de,tu,rs,eb_links_delta_l] reading eb_links_sat_l
  haveₛ⟨G,gx,fn,desc⟩ := map.descent_l Z hw wx oa lx ne l sep tu rs (branch.ill_l Z hw high)
  exact links.union_l Z hw fn desc (ja_value_closed_l K oa lx).1 gx

/-- 只要合并后的测试集属于索引源，命中每个有限前缀的任意赋值
就能换成源中的一条赋值。整个测试列本身不必属于源。 -/
theoremₛ Es_family_d.fiber_l (hw : M.IsOmega ω) (wx : M.mem ω X)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP)
    (sep : Sep_schema_d (rt_model_l X ne))
    (map : Ra_delta_map_d k X Y j) (de : Rd_entry_d d e j)
    (sub : M.MemberSubset L e) (fam : Es_family_d I j d L S F)
    (levels : Ef_levels_d ω d H) (join : Ef_join_d H T) (tx : M.mem T X)
    (fiber : Es_fiber_d I ω L F H f) : ∃ g, M.mem g X ∧ Ef_fiber_d ω d H g := by
  haveₛ⟨U,_,tu⟩ := map.inject.1.2.2 T tx
  have branch : Eb_d ω e U f := by
    refine ⟨fiber.1.mono_target_l sub,fun n nw => ?_⟩
    haveₛ⟨A,a,V,na,fa,af,av,hit⟩ := fiber.2 _ nw
    haveₛ⟨_,_,_,_,_,measure⟩ := (fam.2.2 a V).mp av
    haveₛ⟨_,B,ab,yes⟩ := (measure _).mp hit
    have at' : M.MemberSubset A T := fun s sa => (join _).mpr ⟨n,A,na,sa⟩
    have bu : M.MemberSubset B U := by
      transferₛ from at' via map.delta using [ab,tu] reading Formula.satisfies_subset_iff
    exact ⟨a,bu _ yes,fa.mono_target_l sub,af⟩
  haveₛ⟨g,gx,fg,path⟩ := branch.reflect_l Z hw wx oa lx ne l sep map de tu
  refine ⟨g,gx,fg,fun n nw => ?_⟩
  haveₛ⟨s,st,fs,sg⟩ := path _ nw
  haveₛ⟨m,A,ma,sa⟩ := (join _).mp st
  obtain rfl := fs.domain_eq_l Z.1 (levels.2 _ _ ma _ sa)
  exact ⟨A,s,ma,sa,fs,sg⟩

end YesMetaZFC.SetTheory.LargeCardinal
