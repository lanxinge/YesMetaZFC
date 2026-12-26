import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.InternalEdge
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Growth
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeLimit

/-! # 树段上的投影族与首次次数失效
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f g P i x y a b r A V n z : M.Domain}
variable {t h H D F p u v α β m E B J L Q T U W G ρ σ τ : M.Domain}
variable {θ K O C l : M.Domain}

section
/-- J 中严格早于 t 且位于 t 下方的所有投影。 -/
def Ili_prefix_d (J G t H : M.Domain) : Prop :=
  ∀ i f, Rd_entry_d i f H ↔ M.mem i J ∧ M.mem i t ∧ It_map_d G i t f

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

/-- 构造树的内部极限站所用的投影族，不改变任何一条旧箭头。 -/
theoremₛ Ili_tree_d.prefix_l (J t : M.Domain) : ∃ H, Ili_prefix_d J G t H := by
  letₛ W := ⟪i ∈ J | i ∈ t ∧ rd_entry0_sat_l(i,t,T)⟫
  have total i (iw : M.mem i W) := tree.graph.map_l Z ((hW _).mp iw).2.2
  have one i (_ : M.mem i W) f g (if' : It_map_d G i t f) (ig : It_map_d G i t g) :=
    tree.graph.map_unique_l Z if' ig
  letₛ (via [total,one]) V := ⟪i ∈ W ↦ f | It_map_d(G,i,t,f)⟫ using I
  letₛ H := ⟪i ∈ W ↦ f ∈ V | It_map_d(G,i,t,f)⟫ using I with _fn,read
  case bound => balance via []
  refine ⟨H,fun i f => (read i f).trans ?_⟩
  rw [hW]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,tree.graph.map_bound_l Z h.2.2⟩,h.2.2⟩⟩

variable (pre : Ili_prefix_d J G t H) (dest : Ili_view_d k O P t Y B e S β)
include pre dest

theoremₛ Ili_tree_d.leg_l (a : Ili_view_d k O P i X A c R θ) (if' : Rd_entry_d i f H) :
    Ild_leg_d H P i X A f :=
  ⟨if',(tree.map_l Z a dest ((pre _ _).mp if').2.2).inject.1.2.1,a.2.1⟩

/-- 从投影本身重读的站，恰为原节点列的那一站。 -/
theoremₛ Ili_tree_d.node_l (leg : Ild_leg_d H P i X A f) :
    ∃ c R θ, Ili_view_d k O P i X A c R θ := by
  have ia := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z ((pre _ _).mp leg.1).2.2)).1
  haveₛ⟨_,_,c,R,θ,a⟩ := tree.view_l Z ia
  obtain ⟨rfl,rfl⟩ := leg.unique_l Z.1 (tree.leg_l Z pre dest a leg.1)
  exact ⟨c,R,θ,a⟩

/-- 旧站的代表覆盖 t 时，严格前驱在 t 上已形成带谓词直极限。
这个论证同时适用于极限站和恒等填充。 -/
theoremₛ Ili_tree_d.limit_l (ta : M.mem t α) (cover : Itp_covered_d T J O G t) :
    Ild_limit_d k G H P Y B := by
  have graph := tree.graph
  have level := (tree.data_l Z ta dest).2.1
  refine ⟨level,?_,?_,?_⟩
  · intro i X A f leg
    haveₛ⟨_,_,_,a⟩ := tree.node_l Z pre dest leg
    have edge := ((pre _ _).mp leg.1).2.2
    have ia := (graph.order.bound _ _ (graph.map_bound_l Z edge)).1
    exact ⟨(tree.data_l Z ia a).2.1,tree.emb_l Z a dest edge⟩
  · intro i X A f r U C g j left right ij
    haveₛ⟨_,_,_,a⟩ := tree.node_l Z pre dest left
    haveₛ⟨_,_,_,b⟩ := tree.node_l Z pre dest right
    exact ⟨tree.emb_l Z a b ij,tree.triangle_l Z a b dest ij
      ((pre _ _).mp right.1).2.2 ((pre _ _).mp left.1).2.2⟩
  intro i X A f leg y yy
  haveₛ⟨_,_,_,a⟩ := tree.node_l Z pre dest leg
  have first := ((pre _ _).mp leg.1).2.2
  have it := graph.map_bound_l Z first
  have ia := (graph.order.bound _ _ it).1
  haveₛ⟨r,u,rj,rt,below,_,g,second,uy⟩ := cover y ((dest.1 _).mp yy)
  haveₛ⟨U,C,_,_,_,b⟩ := tree.view_l Z (graph.order.bound _ _ below).1
  rcases graph.order.chain _ _ _ it below with ir | ri
  · haveₛ⟨j,ij⟩ := graph.map_l Z ir
    exact ⟨r,U,C,g,j,u,tree.leg_l Z pre dest b ((pre _ _).mpr ⟨rj,rt,second⟩),ij,uy⟩
  haveₛ⟨j,ji⟩ := graph.map_l Z ri
  haveₛ⟨h,ii⟩ := graph.map_l Z (graph.order.refl _ ia)
  have step := (tree.map_l Z b a ji).inject.1
  have back := (tree.map_l Z b dest second).inject.1
  chaseₛ [step] at u as ⟨x,_,ux⟩
  refine ⟨i,X,A,f,h,x,leg,ii,?_⟩
  have tri := tree.triangle_l Z b a dest ji first second
  chaseₛ [tri.1,tri.2,step]

/-- 站间箭头沿用原来的图和谓词。
只有目标站号严格小于 t，故这里可以直接使用最小反例的归纳假设。 -/
theoremₛ Ili_tree_d.previous_l (hw : M.IsOmega ω)
    (prev : ∀ r, M.mem r J → M.mem r t → Ili_station_d k ω J O G P m r) :
    Ild_path_d k ω G H P m := by
  intro n nm i X A f c R θ D ρ r U C g u Q γ V σ j src row ij
  haveₛ⟨ii,_,_⟩ := (pre _ _).mp src.1.1
  haveₛ⟨rj,rt,_⟩ := (pre _ _).mp row.1.1
  haveₛ⟨_,_,_,a⟩ := tree.node_l Z pre dest src.1
  haveₛ⟨_,_,_,b⟩ := tree.node_l Z pre dest row.1
  have left : Ili_view_d k O P i X A c R θ := ⟨a.1,a.2.1,src.2.1,src.2.2.1⟩
  have right : Ili_view_d k O P r U C u Q γ := ⟨b.1,b.2.1,row.2.1,row.2.2.1⟩
  exact (tree.arrow_l Z hw left right ij).mp (prev r rj rt _ ii _ ij) nm src.2.2.2 row.2.2.2
end

section
/-- 在 t 上读到的极限数据。所有投影仍用原树的图。
严格低级的投射、末级的生成参数和再次取极限的次数均由这些数据确定。 -/
def Ili_result_d (l : M.Models KP) (ω J O G P i t m p Y B e S β : M.Domain)
    (dest : Ili_view_d l O P t Y B e S β) : Prop :=
  ∃ H, Ili_prefix_d J G t H ∧ Ild_limit_d l G H P Y B ∧
    Ild_tower_d l ω H P m e Y β ∧
    (∀ r U C g u Q γ, Ild_leg_d H P r U C g → ∀ su : Spred_d (kp_pair_l l) u U C Q,
      Ra_height_d γ U → Ild_degree_d l ω m γ β g su dest.2.2.1) ∧
    ∃ f E τ y, It_map_d G i t f ∧ Rth_level_d l ω e Y β m E τ ∧ Rd_entry_d p y f ∧
      Rp_row_gen_d l ω β m τ dest.2.2.1 y ∧
      (∀ r, M.mem r J → M.mem r t → Ili_station_d l ω J O G P m r) ∧
      ∃ X A c R θ D ρ, ∃ start : Ili_view_d l O P i X A c R θ,
        Rth_level_d l ω c X θ m D ρ ∧ M.mem p X ∧ Rp_row_gen_d l ω θ m ρ start.2.2.1 p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

/-- 旧代表覆盖的站，来自任何严格前驱的箭头都由直极限论证得到。
起点的一份生成参数用于所有更早的投影。 -/
theoremₛ Ili_tree_d.project_l (hw : M.IsOmega ω)
    (start : Ili_view_d k O P i X A c R θ) (lev : Rth_level_d k ω c X θ m D ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ start.2.2.1 p)
    (ij : M.mem i J) (all : ∀ r, M.mem r J → Rd_entry_d i r T)
    (tj : M.mem t J) (lt : M.mem i t) (cover : Itp_covered_d T J O G t)
    (prev : ∀ r, M.mem r J → M.mem r t → Ili_station_d k ω J O G P m r)
    (dest : Ili_view_d k O P t Y B e S β) : Ili_result_d k ω J O G P i t m p Y B e S β dest := by
  have graph := tree.graph
  have it := all t tj
  have ta := (graph.order.bound _ _ it).2
  haveₛ⟨H,pre⟩ := tree.prefix_l Z J t
  haveₛ⟨j,first⟩ := graph.map_l Z it
  have sys := tree.limit_l Z pre dest ta cover
  have path := tree.previous_l Z pre dest hw prev
  have leg := tree.leg_l Z pre dest start ((pre _ _).mpr ⟨ij,lt,first⟩)
  have src : Ild_row_d k ω H P m i X A j c R θ D ρ := ⟨leg,start.2.2.1,start.2.2.2,lev⟩
  have root r g (rg : Rd_entry_d r g H) := graph.map_l Z (all r ((pre _ _).mp rg).1)
  have wy := (tree.data_l Z ta dest).2.2.1
  haveₛ⟨tower,project,E,τ,y,dst,py,names⟩ := path.iterate_l Z sys hw dest.2.2.1 dest.2.2.2 wy src root px gen
  exact ⟨H,pre,sys,tower,project,j,E,τ,y,first,dst,py,names,prev,
    X,A,c,R,θ,D,ρ,start,lev,px,gen⟩

/-- 用直极限的投影同时认回所有严格前驱的箭头。 -/
theoremₛ Ili_tree_d.covered_l (hw : M.IsOmega ω)
    (start : Ili_view_d k O P i X A c R θ) (lev : Rth_level_d k ω c X θ m D ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ start.2.2.1 p)
    (ij : M.mem i J) (all : ∀ r, M.mem r J → Rd_entry_d i r T)
    (tj : M.mem t J) (lt : M.mem i t) (cover : Itp_covered_d T J O G t)
    (prev : ∀ r, M.mem r J → M.mem r t → Ili_station_d k ω J O G P m r) :
    ∀ r, M.mem r J → M.mem r t → ∀ f, It_map_d G r t f → Ili_arrow_d k ω O P m r t f := by
  have graph := tree.graph
  have it := all t tj
  have ta := (graph.order.bound _ _ it).2
  haveₛ⟨Y,B,e,S,β,dest⟩ := tree.view_l Z ta
  haveₛ⟨H,pre,_,_,project,_⟩ := tree.project_l Z hw start lev px gen ij all tj lt cover prev dest
  intro r rj rt f edge
  haveₛ⟨_,_,_,_,_,a⟩ := tree.view_l Z (graph.order.bound _ _ (all r rj)).2
  have base := tree.leg_l Z pre dest a ((pre _ _).mpr ⟨rj,rt,edge⟩)
  exact (tree.arrow_l Z hw a dest edge).mpr (project _ _ _ _ _ _ _ base a.2.2.1 a.2.2.2)

/-- 真后继的其余入射箭头只需复合一次，不重复传递代表。 -/
theoremₛ Ili_tree_d.successor_l (hw : M.IsOmega ω)
    (pred : It_pred_d T u t) (edge : It_map_d G u t j)
    (good : Ili_arrow_d k ω O P m u t j) (prev : Ili_station_d k ω J O G P m u) :
    ∀ r, M.mem r J → M.mem r t → ∀ f, It_map_d G r t f → Ili_arrow_d k ω O P m r t f := by
  intro r rj rt f last
  have ru := ((pred.2 r).mp (tree.graph.map_bound_l Z last)).resolve_left
    (fun eq => KP.mem_irrefl_d k t (eq ▸ rt))
  haveₛ⟨g,first⟩ := tree.graph.map_l Z ru
  exact tree.comp_l Z hw first edge last (prev _ rj _ first) good

variable (hw : M.IsOmega ω) (start : Ili_view_d k O P i X A c R θ)
    (lev : Rth_level_d k ω c X θ m D ρ) (lim : M.IsLimitOrdinal ρ)
include hw start lev lim

/-- 对于一站，严格前驱的判据已足够。起点直接计算恒等图，
其他站先用来自起点的图确定末级投射的极限性。 -/
theoremₛ Ili_tree_d.station_l (ij : M.mem i J) (it : Rd_entry_d i t T)
    (strict : ∀ r, M.mem r J → M.mem r t → ∀ f, It_map_d G r t f → Ili_arrow_d k ω O P m r t f) :
    Ili_station_d k ω J O G P m t := by
  intro r rj f edge
  have graph := tree.graph
  rcases graph.order.forward _ _ (graph.map_bound_l Z edge) with rfl | rt
  · rcases graph.order.forward _ _ it with rfl | ir
    · exact tree.identity_l Z hw start edge lev lim
    haveₛ⟨ia,ra⟩ := graph.order.bound _ _ it
    haveₛ⟨Y,B,e,S,β,dest⟩ := tree.view_l Z ra
    haveₛ⟨j,arrow⟩ := graph.map_l Z it
    haveₛ⟨_,⟨_,_,lx⟩,_,ot⟩ := tree.data_l Z ia start
    haveₛ⟨_,⟨_,_,ly⟩,_,ob⟩ := tree.data_l Z ra dest
    haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y m lev.unfold_l.1
    have good := (tree.arrow_l Z hw start dest arrow).mp (strict _ ij ir _ arrow)
    have img := ((good (.inr rfl) lev dst).upper rfl).2.1
    have bound := ili_image_limit_l Z (ja_value_trans_l K lx) (ja_value_trans_l K ly)
      (tree.emb_l Z start dest arrow) (lev.bound_subset_l start.2.2.2 ot) lim img
    exact tree.identity_l Z hw dest edge dst bound
  exact strict _ rj rt _ edge
end

/-- 第一个失败站给出真正的操作行、前驱、支撑和扩张子，
并且失败已经出现在该操作的直接箭头上。 -/
def Ili_failure_d (l : M.Models KP) (ω T J O G R P m : M.Domain) : Prop :=
  ∃ t u V D W E j d L F, M.mem t J ∧ M.mem u J ∧ Itp_edge_d l ω T O G R P u t V D W E j d L F ∧
    ¬ Ili_arrow_d l ω O P m u t j ∧
    ∀ r, M.mem r J → M.mem r t → Ili_station_d l ω J O G P m r

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (base : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include CM tree models root base empty pred

/-- 沿起点以上的任意树段作模型内部的归纳。若次数条件失败，
则第一处失败必由实际扩张子造成，不可能来自极限、填充或复合。 -/
theoremₛ Itp_predicate_d.first_failure_l (ij : M.mem i J)
    (all : ∀ r, M.mem r J → Rd_entry_d i r T) (between : Itp_between_d T J i)
    (start : Ili_view_d k O P i U C u S θ) (lev : Rth_level_d k ω u U θ m D ρ)
    (lim : M.IsLimitOrdinal ρ) (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ start.2.2.1 p) :
    (∀ t, M.mem t J → Ili_station_d k ω J O G P m t) ∨ Ili_failure_d k ω T J O G R P m := by
  have hw := tree.omega
  have ord := tree.diagram.order
  have data := pred.indexed_l CM tree models root base empty
  letₛ W := ⟪t ∈ J | ¬ Ili_station_d(ω,J,O,G,P,m,t)⟫
  by_cases bad : ∃ t, M.mem t W
  case neg =>
    exact .inl fun t tj => Classical.byContradiction fun fail => bad ⟨t,(hW _).mpr ⟨tj,fail⟩⟩
  haveₛ⟨t,tw,least⟩ := KP.mem_minimal_exists_d k bad
  haveₛ⟨tj,fail⟩ := (hW t).mp tw
  have prev r (rj : M.mem r J) (rt : M.mem r t) : Ili_station_d k ω J O G P m r :=
    Classical.byContradiction fun no => least r ((hW _).mpr ⟨rj,no⟩) rt
  have it := all _ tj
  have no := mt (data.station_l Z hw start lev lim ij it) fail
  right
  rcases ord.forward _ _ it with rfl | lt
  · have oi := ord.ordinal.mem (ord.bound _ _ it).1
    apply False.elim
    apply no
    intro r rj ri
    have ir := ord.forward _ _ (all r rj)
    exact (KP.mem_irrefl_d k i (ir.elim (fun eq => eq.symm ▸ ri)
      (fun h => oi.transitive _ ri _ h))).elim
  rcases tree.growth_l CM models P ij between tj it lt with cover | ⟨v,V,B,Y,E,j,d,L,F,vj,_,step⟩
  · exact (no (data.covered_l Z hw start lev px gen ij all tj lt cover prev)).elim
  exact ⟨t,v,V,B,Y,E,j,d,L,F,tj,vj,step,fun good =>
    no (data.successor_l Z hw step.pred step.map good (prev v vj step.pred.1)),prev⟩

end YesMetaZFC.SetTheory.LargeCardinal
