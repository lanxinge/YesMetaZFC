import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeAction
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FirstFailure

/-! # 沿树段追溯前级生成性缺口
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f f' g P i x y a b r δ A V : M.Domain}
variable {n z t h H D D' F q p u v w α β m E E' B B' J L Q : M.Domain}
variable {T U W G N V' W' A' ρ σ τ A₀ S' ν θ τ' K O C ν' l : M.Domain}

section
variable (l : M.Models KP) in
/-- 固定起点 i 的一个参数 p。它在 t 的像能生成该站第 n 行。
用内部程序记录生成性，以便在真实站号集合上取首个反例。 -/
set_predicate Ili_owner_d / ili_owner_m (ω O G P i p n t) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ Y B e S β E τ f q, Ili_view_d(O,P,t,Y,B,e,S,β) ∧ Rth_level_d(ω,e,Y,β,n,E,τ) ∧
    Formula.satisfies_isLimitOrdinal_iff(τ) ∧ It_map_d(G,i,t,f) ∧ rd_entry0_sat_l(p,q,f) ∧
    Rpi_gen_d(ω,e,Y,β,n,τ,q)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree
variable (hw : M.IsOmega ω) (dest : Ili_view_d k O P t Y B e S β)
include hw dest

/-- 读回固定目标站上的实际参数，投射由那一站的理论行唯一确定。 -/
theoremₛ Ili_tree_d.owner_l :
    Ili_owner_d k ω O G P i p n t ↔
      ∃ E τ f q, Rth_level_d k ω e Y β n E τ ∧ M.IsLimitOrdinal τ ∧
        It_map_d G i t f ∧ Rd_entry_d p q f ∧ Rp_row_gen_d k ω β n τ dest.2.2.1 q := by
  have same {E τ f q} (lev : Rth_level_d k ω e Y β n E τ) (lim : M.IsLimitOrdinal τ)
      (edge : It_map_d G i t f) :
      Rpi_gen_d k ω e Y β n τ q ↔ Rp_row_gen_d k ω β n τ dest.2.2.1 q := by
    have ta := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)).2
    haveₛ⟨_,⟨_,ob,ly⟩,_,ot⟩ := tree.data_l Z ta dest
    exact rpi_gen_l Z hw ot ob ly dest.2.2.1 (ja_value_closed_l K ob ly)
      lim (lev.bound_subset_l dest.2.2.2 ot) lev
  constructor
  · rintro ⟨_,_,_,_,_,E,τ,f,q,other,lev,lim,edge,pq,gen⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := dest.unique_l k other
    exact ⟨E,τ,f,q,lev,lim,edge,pq,(same lev lim edge).mp gen⟩
  rintro ⟨E,τ,f,q,lev,lim,edge,pq,gen⟩
  exact ⟨Y,B,e,S,β,E,τ,f,q,dest,lev,lim,edge,pq,(same lev lim edge).mpr gen⟩

/-- 取起点的恒等图，不为第 n 行另选参数。 -/
theoremₛ Ili_tree_d.initial_owner_l (ta : M.mem t α) (lev : Rth_level_d k ω e Y β n E τ)
    (lim : M.IsLimitOrdinal τ) (py : M.mem p Y) (gen : Rp_row_gen_d k ω β n τ dest.2.2.1 p) :
    Ili_owner_d k ω O G P t p n t := by
  haveₛ⟨f,edge⟩ := tree.graph.map_l Z (tree.graph.order.refl t ta)
  chaseₛ [(tree.map_l Z dest dest edge).inject] at p as ⟨q,_,pq⟩
  obtain rfl := tree.graph.identity _ _ edge _ _ pq
  exact (tree.owner_l Z hw dest).mpr ⟨E,τ,f,_,lev,lim,edge,pq,gen⟩
end

section
/-- 一条实际操作没有在原来的两端、临界点、长度和扩张子上给出指定次数的商。 -/
def Ili_mismatch_d (l : M.Models KP) (ω T J O G R P m : M.Domain) : Prop :=
  ∃ r t X A Y B j d L F c Q θ e S β, M.mem r J ∧ M.mem t J ∧
    Itp_edge_d l ω T O G R P r t X A Y B j d L F ∧
    Ili_view_d l O P r X A c Q θ ∧ Ili_view_d l O P t Y B e S β ∧
    ¬ Ili_action_d l ω θ m c X A Q d L F Y e B S j

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

/-- 在实际的正次数后继上把同一个低级参数送到下一站。
若这一步做不到，记录的操作本身就与指定次数的商不相符。 -/
theoremₛ Ili_tree_d.next_owner_l (hw : M.IsOmega ω) (su : M.SuccessorOf m n)
    (rj : M.mem r J) (tj : M.mem t J) (step : Itp_edge_d k ω T O G R P r t X A Y B j d L F)
    (earlier : Ili_owner_d k ω O G P i p n r) :
    Ili_owner_d k ω O G P i p n t ∨ Ili_mismatch_d k ω T J O G R P m := by
  have graph := tree.graph
  have link := graph.map_bound_l Z step.map
  haveₛ⟨ra,ta⟩ := graph.order.bound _ _ link
  haveₛ⟨V,D,c,Q,θ,src⟩ := tree.view_l Z ra
  haveₛ⟨W,E,e,S,β,dst⟩ := tree.view_l Z ta
  obtain ⟨rfl,rfl⟩ := step.source.unique_l k (tree.data_l Z ra src).1
  obtain ⟨rfl,rfl⟩ := step.target.unique_l k (tree.data_l Z ta dst).1
  by_cases active : Ili_action_d k ω θ m c X A Q d L F Y e B S j
  case neg => exact .inr ⟨r,t,X,A,Y,B,j,d,L,F,c,Q,θ,e,S,β,rj,tj,step,src,dst,active⟩
  obtain ⟨_,_,_,_,_,_,tag,act⟩ := active
  haveₛ⟨_,_,f,q,lev,_,first,pq,gen⟩ := (tree.owner_l Z hw src).mp earlier
  haveₛ⟨g,edge⟩ := graph.map_l Z (graph.order.trans _ _ _ (graph.map_bound_l Z first) link)
  haveₛ⟨_,_,_,_,_,a⟩ := tree.view_l Z (graph.order.bound _ _ (graph.map_bound_l Z first)).1
  have fn := (tree.map_l Z a src first).inject.1
  chaseₛ [act.elementary.inject] at q as ⟨y,_,qy⟩
  haveₛ⟨E,τ,row,lim,names⟩ := act.previous_generator_l Z dst.2.2.2 su tag lev qy gen
  exact .inl ((tree.owner_l Z hw dst).mpr
    ⟨E,τ,g,y,row,lim,edge,graph.comp _ _ _ _ _ _ first step.map edge _ _ _ pq qy,names⟩)

/-- 原起点之后的每站都由指定低级参数的像生成，则旧代表覆盖的目标也由它生成。
此处无需先证明所有低级生成参数同时取像。 -/
theoremₛ Ili_tree_d.limit_owner_l (hw : M.IsOmega ω) (lt : M.mem n m)
    (a : Ili_view_d k O P i X A c R θ) (lev : Rth_level_d k ω c X θ m D ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p)
    (low : Rth_level_d k ω c X θ n V σ) (lim : M.IsLimitOrdinal σ) (hx : M.mem h X)
    (ij : M.mem i J) (all : ∀ r, M.mem r J → Rd_entry_d i r T)
    (tj : M.mem t J) (it : M.mem i t) (cover : Itp_covered_d T J O G t)
    (prev : ∀ r, M.mem r J → M.mem r t → Ili_station_d k ω J O G P m r)
    (early : ∀ r, M.mem r J → M.mem r t → Ili_owner_d k ω O G P i h n r) :
    Ili_owner_d k ω O G P i h n t := by
  have ta := (tree.graph.order.bound _ _ (all _ tj)).2
  haveₛ⟨Y,B,e,S,β,b⟩ := tree.view_l Z ta
  haveₛ⟨H,pre,sys,tower,proj,f,_,_,_,first,_⟩ :=
    tree.project_l Z hw a lev px gen ij all tj it cover prev b
  have path := tree.previous_l Z pre b hw prev
  have leg := tree.leg_l Z pre b a ((pre _ _).mpr ⟨ij,it,first⟩)
  have ob := (tree.data_l Z ta b).2.2.2
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y n low.unfold_l.1
  have arrow := proj _ _ _ _ _ _ _ leg a.2.2.1 a.2.2.2
  have obj := (arrow (.inl lt) low dst).lower lt
  have final := (tree.object_limit_l Z a b first obj).mp lim
  haveₛ⟨y,hy⟩ := (leg.2.1 h).mp hx
  refine (tree.owner_l Z hw b).mpr ⟨E,τ,f,y,dst,final,first,hy,?_⟩
  refine path.named_limit_l Z sys hw b.2.2.1 b.2.2.2 tower lev.unfold_l.1 (.inl lt) leg dst ?_
  intro r U C g u Q γ W ν j row edge
  haveₛ⟨rj,rt,_⟩ := (pre _ _).mp row.1.1
  haveₛ⟨_,_,_,v⟩ := tree.node_l Z pre b row.1
  have mid : Ili_view_d k O P r U C u Q γ := ⟨v.1,v.2.1,row.2.1,row.2.2.1⟩
  haveₛ⟨W',ν',j',q,other,_,edge',hq,names⟩ := (tree.owner_l Z hw mid).mp (early _ rj rt)
  obtain rfl := tree.graph.map_unique_l Z edge edge'
  have og := (tree.data_l Z (tree.graph.order.bound _ _ (all _ rj)).2 mid).2.2.2
  obtain ⟨rfl,rfl⟩ := row.2.2.2.unique_l Z hw og other
  exact ⟨q,sys.commutes_l Z leg row.1 edge hq hy,names⟩
end

section
/-- 定位在具体操作上的次数失败。进入该操作的站仍由起点参数的像生成。
在此之前所有站的所有来箭头均通过内部检验。 -/
def Ili_break_d (l : M.Models KP) (ω T J O G R P i m p : M.Domain) : Prop :=
  ∃ t u V D W E j d L F f c Q θ A ρ q e S β,
    ∃ src : Ili_view_d l O P u V D c Q θ, ∃ dst : Ili_view_d l O P t W E e S β,
    M.mem t J ∧ M.mem u J ∧ Itp_edge_d l ω T O G R P u t V D W E j d L F ∧
    It_map_d G i u f ∧ Rd_entry_d p q f ∧ M.mem q V ∧
    Rth_level_d l ω c V θ m A ρ ∧ M.IsLimitOrdinal ρ ∧ Rp_row_gen_d l ω θ m ρ src.2.2.1 q ∧
    ¬ Ild_degree_d l ω m θ β j src.2.2.1 dst.2.2.1 ∧
    (¬ Ili_action_d l ω θ m c V D Q d L F W e E S j ∨ Ili_missing_d l ω θ m src.2.2.1) ∧
    ∀ r, M.mem r J → M.mem r t → Ili_station_d l ω J O G P m r

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

theoremₛ Ili_failure_d.expose_l (hw : M.IsOmega ω)
    (ij : M.mem i J) (all : ∀ r, M.mem r J → Rd_entry_d i r T)
    (start : Ili_view_d k O P i X A c Q θ) (lev : Rth_level_d k ω c X θ m D ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ start.2.2.1 p)
    (bad : Ili_failure_d k ω T J O G R P m) :
    Ili_break_d k ω T J O G R P i m p := by
  haveₛ⟨t,u,V,B,W,E,j,d,L,F,tj,uj,step,fail,prev⟩ := bad
  have iu := all _ uj
  have ua := (tree.graph.order.bound _ _ iu).2
  have ta := (tree.graph.order.bound _ _ (all _ tj)).2
  haveₛ⟨V',B',b,U,γ,src⟩ := tree.view_l Z ua
  haveₛ⟨W',E',e,S,β,dst⟩ := tree.view_l Z ta
  obtain ⟨rfl,rfl⟩ := step.source.unique_l k (tree.data_l Z ua src).1
  obtain ⟨rfl,rfl⟩ := step.target.unique_l k (tree.data_l Z ta dst).1
  haveₛ⟨f,first⟩ := tree.graph.map_l Z iu
  have ok := prev _ uj step.pred.1 _ ij _ first
  haveₛ⟨D',σ,q,lo,lim,pq,qv,names⟩ := tree.image_l Z hw start src first ok lev px gen
  have no := mt (tree.arrow_l Z hw src dst step.map (m := m)).mpr fail
  refine ⟨t,u,_,_,_,_,j,d,L,F,f,b,U,γ,D',σ,q,e,S,β,src,dst,tj,uj,step,first,pq,qv,lo,lim,names,
    no,?_,prev⟩
  apply Classical.or_iff_not_imp_right.mpr
  rintro absent ⟨_,_,_,_,_,_,tag,act⟩
  exact absent ((act.iteration_l Z src.2.2.2 dst.2.2.2 tag lo qv names).resolve_left no)
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (base : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include CM tree models root base empty pred

/-- 在第一处次数失效之前，另对前一行的一个指定参数作归纳。
若这个参数先失去生成性，就能找到更早一条与指定次数不符的实际操作。 -/
theoremₛ Itp_predicate_d.track_l (ij : M.mem i J)
    (all : ∀ r, M.mem r J → Rd_entry_d i r T) (between : Itp_between_d T J i)
    (a : Ili_view_d k O P i U C u S θ) (lev : Rth_level_d k ω u U θ m D ρ)
    (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p)
    (su : M.SuccessorOf m n) (low : Rth_level_d k ω u U θ n V σ)
    (lim : M.IsLimitOrdinal σ) (hx : M.mem h U) (names : Rp_row_gen_d k ω θ n σ a.2.2.1 h)
    (od : M.IsOrdinal δ) (earlier : ∀ r, M.mem r J → M.mem r δ → Ili_station_d k ω J O G P m r) :
    (∀ r, M.mem r J → M.mem r δ → Ili_owner_d k ω O G P i h n r) ∨
      Ili_mismatch_d k ω T J O G R P m := by
  have hw := tree.omega
  have data := pred.indexed_l CM tree models root base empty
  have ord := tree.diagram.order
  letₛ W := ⟪r ∈ J | r ∈ δ ∧ ¬ Ili_owner_d(ω,O,G,P,i,h,n,r)⟫
  by_cases bad : ∃ r, M.mem r W
  case neg =>
    exact .inl fun r rj rd => Classical.byContradiction fun fail => bad ⟨r,(hW _).mpr ⟨rj,rd,fail⟩⟩
  haveₛ⟨t,tw,least⟩ := KP.mem_minimal_exists_d k bad
  haveₛ⟨tj,td,fail⟩ := (hW _).mp tw
  have keep r (rj : M.mem r J) (rt : M.mem r t) : Ili_owner_d k ω O G P i h n r :=
    Classical.byContradiction fun no =>
      least r ((hW _).mpr ⟨rj,od.transitive _ td _ rt,no⟩) rt
  have it := all _ tj
  rcases ord.forward _ _ it with rfl | lt
  · exact (fail (data.initial_owner_l Z hw a (ord.bound _ _ it).1 low lim hx names)).elim
  right
  rcases tree.growth_l CM models P ij between tj it lt with cover | ⟨r,_,_,_,_,_,_,_,_,rj,_,step⟩
  · have prev r rj rt := earlier r rj (od.transitive _ td _ rt)
    exact (fail (data.limit_owner_l Z hw su.predecessor_mem a lev px gen low lim hx
      ij all tj lt cover prev keep)).elim
  exact (data.next_owner_l Z hw su rj tj step (keep _ rj step.pred.1)).resolve_left fail

/-- 起点的前一行是严格低于高度的极限投射，并且每个候选参数
都遗漏一个不能单值定义的对象。若这一行已经达到全高度，则不可能发生。 -/
def Ili_lacks_d (l : M.Models KP) (ω θ m : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) : Prop :=
  ∃ n D σ, M.SuccessorOf m n ∧ Rth_level_d l ω c X θ n D σ ∧ M.mem σ θ ∧
    M.IsLimitOrdinal σ ∧ ∃ g, Ru_at_d l ω c X θ n g ∧
      ∀ h, M.mem h X → ∃ w, M.mem w X ∧ ¬ Rp_term_d ω σ sx g h w

/-- 将失败站前驱处的无名输入追溯到所选起点。
如起点有一个前级生成参数，则在此前一定已有一条操作不符合所选次数。 -/
theoremₛ Ili_break_d.origin_l (ij : M.mem i J)
    (all : ∀ r, M.mem r J → Rd_entry_d i r T) (between : Itp_between_d T J i)
    (a : Ili_view_d k O P i U C u S θ) (lev : Rth_level_d k ω u U θ m D ρ)
    (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p)
    (bad : Ili_break_d k ω T J O G R P i m p) :
    Ili_mismatch_d k ω T J O G R P m ∨ Ili_lacks_d k ω θ m a.2.2.1 := by
  have hw := tree.omega
  have data := pred.indexed_l CM tree models root base empty
  haveₛ⟨t,r,V,B,W,E,j,d,L,F,f,b,N,γ,A',ν,q,e,S',β,src,dst,tj,rj,step,first,
    _,_,_,_,_,_,cause,prev⟩ := bad
  rcases cause with different | ⟨n,H,τ,su,row,tg,lim,g,tag,_,miss⟩
  · exact .inl ⟨r,t,V,B,W,E,j,d,L,F,b,N,γ,e,S',β,rj,tj,step,src,dst,different⟩
  have strict := prev _ rj step.pred.1 _ ij _ first
  have good := (data.arrow_l Z hw a src first).mp strict
  haveₛ⟨A₀,σ,low,_⟩ := lev.prev_l hw su
  have obj := (good (.inl su.predecessor_mem) low row).lower su.predecessor_mem
  have inside := data.object_inside_l Z a src first low obj tg
  have ls := (data.object_limit_l Z a src first obj).mpr lim
  haveₛ⟨kind,at'⟩ := low.kind_l
  have ta := (tree.diagram.order.bound _ _ (all _ tj)).2
  have ra := (tree.diagram.order.bound _ _ (all _ rj)).2
  have ot := tree.diagram.order.ordinal.mem ta
  have og := (data.data_l Z ra src).2.2.2
  apply Classical.or_iff_not_imp_left.mpr
  intro same
  refine ⟨n,A₀,σ,su,low,inside,ls,kind,at',fun h hx => ?_⟩
  apply Classical.byContradiction
  intro no
  have names : Rp_row_gen_d k ω θ n σ a.2.2.1 h :=
    ⟨kind,at',fun w wx => Classical.byContradiction fun fail => no ⟨w,wx,fail⟩⟩
  have all' := (pred.track_l CM tree models root base empty ij all between a lev px gen
    su low ls hx names ot prev).resolve_right same
  haveₛ⟨D',τ',f',x,other,_,edge,hx',carried⟩ :=
    (data.owner_l Z hw src).mp (all' _ rj step.pred.1)
  obtain ⟨rfl,rfl⟩ := row.unique_l Z hw og other
  have xv := (data.map_l Z a src edge).inject.1.output_mem_of_pairMember hx'
  haveₛ⟨w,wv,_,fail⟩ := miss x xv
  exact fail (carried.read_l Z hw og src.2.2.1 tag w wv)

end YesMetaZFC.SetTheory.LargeCardinal
