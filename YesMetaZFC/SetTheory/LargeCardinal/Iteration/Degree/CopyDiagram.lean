import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FirstFailure
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyRelation

/-! # 从站间图构造极限复制图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f f' g g' P P' i x y a b r A V : M.Domain}
variable {t h H D u v w α β u' E B J L Q s T U W G N T' X' : M.Domain}
variable {H' U' A' x' i' π h' N' G' α' C' K O C J' O' t' l : M.Domain}

/-- 复制表 L 记录两个站号和站间图 j。允许相同源站在不同目标站有代表。 -/
set_predicate Ilc_cell_d / ilc_cell_m (H P H' P' L i X A f t U C g j) in M :=
  ⟪Ild_leg_d(H,P,i,X,A,f) ∧ Ild_leg_d(H',P',t,U,C,g) ∧
    Ilc_link_d(L,i,t,j) ∧ fn0_sat_l(X,U,j)⟫

/-- 沿一个代表先复制、再投影所得的目标值。 -/
set_predicate Ilc_value_d / ilc_value_m (H P H' P' L y w) in M :=
  ⟪∃ i X A f t U C g j x u, Ilc_cell_d(H,P,H',P',L,i,X,A,f,t,U,C,g,j) ∧
    rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,u,j) ∧ rd_entry0_sat_l(u,w,g)⟫

/-- 每张源投影至少有一个带站间图的方块。 -/
set_predicate Ilc_total_d / ilc_total_m (H P H' P' L) in M :=
  ⟪∀ i X A f, Ild_leg_d(H,P,i,X,A,f) →
    ∃ t U C g j, Ilc_cell_d(H,P,H',P',L,i,X,A,f,t,U,C,g,j)⟫

/-- 交换方块对所有投影代表成立。 -/
structure Ilc_map_d (l : M.Models KP) (H P H' P' L Y W π : M.Domain) : Prop where
  total : Ilc_total_d H P H' P' L
  graph : M.IsSetFunctionFromTo (kp_pair_l l) π Y W
  commute : ∀ ⦃i X A f t U C g j⦄, Ilc_cell_d H P H' P' L i X A f t U C g j →
    ∀ ⦃x y u w⦄, Rd_entry_d x y f → Rd_entry_d x u j → Rd_entry_d u w g → Rd_entry_d y w π

theoremₛ Ilc_map_d.read_l {l : M.Models KP} (map : Ilc_map_d l H P H' P' L Y W π)
    (hit : Ilc_value_d H P H' P' L y w) : Rd_entry_d y w π := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,cell,xy,xu,uw⟩ := hit
  exact map.commute cell xy xu uw

/-- 复制同一形状的两条枝。每条站间箭头都有一个与两个复制图交换的目标箭头。
这里允许两边的站号不同。 -/
def Ilc_squares_d (G H P G' H' P' L : M.Domain) : Prop :=
  ∀ ⦃i X A f t U C g j i' X' A' f' t' U' C' g' j' h⦄,
    Ilc_cell_d H P H' P' L i X A f t U C g j →
    Ilc_cell_d H P H' P' L i' X' A' f' t' U' C' g' j' → It_map_d G i i' h →
    ∃ h', It_map_d G' t t' h' ∧ ∀ x x' u u', Rd_entry_d x x' h → Rd_entry_d x u j →
      Rd_entry_d x' u' j' → Rd_entry_d u u' h'

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 投影图的定义域与投影之前的原始模型码有相同的载体。 -/
theoremₛ Ili_tree_d.column_l (tree : Ili_tree_d k ω α T O G P)
    (pre : Ili_prefix_d J G r H) (dest : Ili_view_d k O P r Y B e S β)
    (leg : Ild_leg_d H P i X A f) :
    ∃ c R, Rd_entry_d i c O ∧ Smdl_d I c X R := by
  haveₛ⟨_,_,_,a⟩ := tree.node_l Z pre dest leg
  have edge := ((pre _ _).mp leg.1).2.2
  have ia := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)).1
  haveₛ⟨c,V,R,ic,mv⟩ := tree.graph.model_l Z ia
  haveₛ⟨_,family⟩ := tree.graph.family_l Z
  have eq := Z.1.eq_of_same_members X V fun x =>
    (a.1 x).trans (ep_at_read_l family ic mv.1)
  exact ⟨c,R,ic,eq.symm ▸ mv⟩

/-- 原关系码上的复制表在坍塌后仍适用，不需重新选择站号或站间图。
只要求两边的投影族覆盖此前用于复制的站。 -/
theoremₛ Ilc_raw_d.diagram_l (one : Ili_tree_d k ω α T O G P)
    (two : Ili_tree_d k ω α' T' O' G' P') (pre : Ili_prefix_d J G r H)
    (pre' : Ili_prefix_d J' G' s H') (dest : Ili_view_d k O P r Y B e S β)
    (target : Ili_view_d k O' P' s W E b Q γ)
    (dh : M.IsDomainOf I N H) (dh' : M.IsDomainOf I N' H')
    (raw : Ilc_raw_d k N O G N' O' G' L) :
    Ilc_total_d H P H' P' L ∧ Ilc_squares_d G H P G' H' P' L := by
  constructor
  · intro i X A f leg
    have ib := (dh _).mpr ⟨_,leg.1⟩
    haveₛ⟨t,j,link⟩ := raw.total _ ib
    haveₛ⟨g,tg⟩ := (dh' _).mp (raw.index ib link)
    have ts := ((pre' _ _).mp tg).2.2
    have ta := (two.graph.order.bound _ _ (two.graph.map_bound_l Z ts)).1
    haveₛ⟨U,C,_,_,_,u⟩ := two.view_l Z ta
    have out := two.leg_l Z pre' target u tg
    haveₛ⟨_,_,ic,mx⟩ := one.column_l Z pre dest leg
    haveₛ⟨_,_,td,mu⟩ := two.column_l Z pre' target out
    exact ⟨t,U,C,g,j,leg,out,link,(raw.maps ib link ic mx td mu).1⟩
  intro i X A f t U C g j i' X' A' f' t' U' C' g' j' h a b edge
  exact raw.squares ((dh _).mpr ⟨_,a.1.1⟩) ((dh _).mpr ⟨_,b.1.1⟩) a.2.2.1 b.2.2.1 edge
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (left : Ild_limit_d k G H P Y B) (right : Ild_limit_d k G' H' P' W E)
include Z left right

/-- 完整的站间数据唯一确定复制图，唯一的障碍是同一元素的两个代表
在目标中给出不同值。选择代表只发生在存在证明中。 -/
theoremₛ ilc_map_iff_l (start : Ild_leg_d H P i X A f) (total : Ilc_total_d H P H' P' L) :
    (∃ π, Ilc_map_d k H P H' P' L Y W π) ↔
    (∀ y w v, Ilc_value_d H P H' P' L y w → Ilc_value_d H P H' P' L y v → w = v) := by
  constructor
  · rintro ⟨π,map⟩ y w v yw yv
    exact map.graph.1.2 _ _ _ (map.read_l yw) (map.read_l yv)
  intro same
  obtainₛ (via [same]) π,fn,read := ⟪y ∈ Y ↦ w ∈ W | Ilc_value_d(H,P,H',P',L,y,w)⟫ using I
  case total =>
    intro y yy
    haveₛ⟨r,V,D,h,_,x,leg,_,xy⟩ := left.later start _ yy
    haveₛ⟨t,U,C,g,j,cell⟩ := total _ _ _ _ leg
    haveₛ⟨u,uu,xu⟩ := cell.2.2.2.2.1 x ((leg.2.1 _).mpr ⟨y,xy⟩)
    haveₛ⟨_,_,_,_,_,_,_,out⟩ := right.leg cell.2.1
    chaseₛ [out.inject] at u as ⟨w,ww,uw⟩
    have hit : Ilc_value_d H P H' P' L y w := ⟨r,V,D,h,t,U,C,g,j,x,u,cell,xy,xu,uw⟩
    exact ⟨w,hit⟩
  case bound =>
    rintro y _ w ⟨_,_,_,_,_,_,_,_,_,_,_,cell,_,_,uw⟩
    haveₛ⟨_,_,_,_,_,_,_,out⟩ := right.leg cell.2.1
    chaseₛ [out.inject]
  refine ⟨π,total,fn,?_⟩
  intro r V D h t U C g j cell x y u w xy xu uw
  haveₛ⟨_,_,_,_,_,_,_,proj⟩ := left.leg cell.1
  exact (read y w).mpr ⟨proj.inject.1.output_mem_of_pairMember xy,
    r,V,D,h,t,U,C,g,j,x,u,cell,xy,xu,uw⟩

omit right in
/-- 每个源元素同在一个已覆盖的方块中，交换律因此决定唯一的像。 -/
theoremₛ Ilc_map_d.unique_l (start : Ild_leg_d H P i X A f)
    (a : Ilc_map_d k H P H' P' L Y W π) (b : Ilc_map_d k H P H' P' L Y W h) : π = h := by
  apply (fn0_of_function_l k a.graph).ext_l Z.1 (fn0_of_function_l k b.graph)
  intro y yy
  haveₛ⟨_,_,_,_,_,_,leg,_,xy⟩ := left.later start y yy
  haveₛ⟨_,_,_,_,_,cell⟩ := a.total _ _ _ _ leg
  haveₛ⟨u,uu,xu⟩ := cell.2.2.2.2.1 _ ((leg.2.1 _).mpr ⟨y,xy⟩)
  haveₛ⟨w,uw⟩ := (cell.2.1.2.1 _).mp uu
  exact ⟨w,a.commute cell xy xu uw,b.commute cell xy xu uw⟩

/-- 比较两个由同一极限元素得到的代表。先在源枝的较晚站认回第二个代表，
沿交换方块搬运，再在目标投影中取同一个值。 -/
theoremₛ Ilc_squares_d.same_l (sq : Ilc_squares_d G H P G' H' P' L)
    (a : Ilc_cell_d H P H' P' L i X A f t U C g j)
    (b : Ilc_cell_d H P H' P' L i' X' A' f' t' U' C' g' j') (edge : It_map_d G i i' h)
    (xy : Rd_entry_d x y f) (xu : Rd_entry_d x u j) (uw : Rd_entry_d u w g)
    (xy' : Rd_entry_d x' y f') (xu' : Rd_entry_d x' u' j') (uv : Rd_entry_d u' v g') :
    w = v := by
  haveₛ⟨h',edge',comm⟩ := sq a b edge
  haveₛ⟨⟨_,_,_,_,_,_,step⟩,tri⟩ := left.link a.1 b.1 edge
  haveₛ⟨_,_,_,_,_,_,_,last⟩ := left.leg b.1
  have xx' : Rd_entry_d x x' h := by
    chaseₛ [tri.1,tri.2,step.inject.1,last.inject]
  have uu' := comm _ _ _ _ xx' xu xu'
  haveₛ⟨_,_,_,_,_,_,_,out⟩ := right.leg b.2.1
  exact out.inject.1.1.2 _ _ _ (right.commutes_l Z a.2.1 b.2.1 edge' uu' uw) uv

/-- 严格前驱在树序下可比，因此站间交换方块已经足以确定极限复制图。 -/
theoremₛ Ilc_squares_d.induce_l (tree : It_diagram_d I ω α T O G)
    (pre : Ili_prefix_d J G r H) (start : Ild_leg_d H P i X A f)
    (total : Ilc_total_d H P H' P' L) (sq : Ilc_squares_d G H P G' H' P' L) :
    ∃ π, Ilc_map_d k H P H' P' L Y W π := by
  refine (ilc_map_iff_l Z left right start total).mpr ?_
  rintro y w v ⟨_,_,_,_,_,_,_,_,_,_,_,a,xy,xu,uw⟩ ⟨_,_,_,_,_,_,_,_,_,_,_,b,xy',xu',uv⟩
  have below {l s} (ls : Rd_entry_d l s H) := tree.map_bound_l Z ((pre l s).mp ls).2.2
  rcases tree.order.chain _ _ _ (below a.1.1) (below b.1.1) with ab | ba
  · haveₛ⟨_,edge⟩ := tree.map_l Z ab
    exact sq.same_l Z left right a b edge xy xu uw xy' xu' uv
  haveₛ⟨_,edge⟩ := tree.map_l Z ba
  exact (sq.same_l Z left right b a edge xy' xu' uv xy xu uw).symm

end YesMetaZFC.SetTheory.LargeCardinal
