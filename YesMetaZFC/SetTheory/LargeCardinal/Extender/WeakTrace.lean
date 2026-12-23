import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 支撑处逐位读取代表的成员纤维
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d f g i x y a A V n z t h D D' F v L : M.Domain}
variable {U V' U' i' K : M.Domain}

variable (e : Extensional M) in
/-- 纤维 A 检验每个实参 i 所给的值是否含 x。 -/
set_predicate Ew_column_d / ew_column_m (D V f x A) in M using e :=
  ⟪∀ i ∈ D, ∀ y ∈ V, rd_entry0_sat_l(i,y,f) → (i ∈ A ↔ x ∈ y)⟫

theoremₛ ew_column_delta_l {n} (D V f x A : Term n) :
    (ew_column_m D V f x A).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.mem ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在支撑 a 处求 j(f) 的值 z。每个旧坐标 i 是否属于 z，
恰由对应的成员纤维是否命中 a 决定。 -/
theoremₛ Eg_edge_d.column_l (edge : Eg_edge_d k ω X Y j d L F)
    (nw : M.mem n ω) (inj : Co_inj0_d n L a) (sp : Ep_space_d d n D)
    (dd : Rd_entry_d D D' j) (ad : M.mem a D')
    (fn : Fn0_d D X f) (fg : Rd_entry_d f g j) (az : Rd_entry_d a z g)
    (ii : Rd_entry_d i i' j) (ux : M.mem U X)
    (test : ∀ t, M.mem t U ↔ M.mem t D ∧ ∃ y, Rd_entry_d t y f ∧ M.mem i y) :
    M.mem i' z ↔ Eg_hit_d F a U := by
  have map := edge.map
  have fx := map.inject.1.input_mem_of_pairMember fg
  haveₛ⟨V,vx,ran⟩ := edge.src.closed.exists_l k .range fx fx fx
  haveₛ⟨V',_,vv⟩ := map.inject.1.2.2 _ vx
  haveₛ⟨U',_,uu⟩ := map.inject.1.2.2 _ ux
  have out : Rd_fun_d .range g g g V' := by
    transferₛ from ran via map.delta using [fg,fg,fg,vv,k,rd_graph_delta_l,rd_graph_closed_l]
      reading rd_graph_sat_l
  have old : Ew_column_d D V f i U := by
    intro t td y _ ty
    refine (test _).trans ⟨?_,fun iy => ⟨td,y,ty,iy⟩⟩
    rintro ⟨_,v,tv,iv⟩
    exact (fn0_function_l k fn).1.2 _ _ _ tv ty ▸ iv
  have new : Ew_column_d D' V' g i' U' := by
    transferₛ from old via map.delta using [dd,vv,fg,ii,uu,ew_column_delta_l] reading ew_column_sat_l
  have ar : Eg_arity_d d n U := fun t tu => (sp t).mp ((test t).mp tu).1
  refine (new a ad z ((out z).mpr ⟨a,az⟩) az).symm.trans (Iff.trans ?_
    (edge.trace _ nw _ inj _ ux).symm)
  refine ⟨fun h => ⟨ar,U',uu,h⟩,?_⟩
  rintro ⟨_,V,uv,av⟩
  exact map.inject.1.1.2 _ _ _ uv uu ▸ av

end YesMetaZFC.SetTheory.LargeCardinal
