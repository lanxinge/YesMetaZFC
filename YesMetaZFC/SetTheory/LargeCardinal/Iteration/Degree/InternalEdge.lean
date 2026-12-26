import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeData
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockElementarity
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecurringPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateMaps

/-! # 树上各站的实际结构与内部次数判据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ f g P i x y a b r δ A V : M.Domain}
variable {n z t h D q p u v w α β m E B B' J Q s T c' U W : M.Domain}
variable {G Y' X' A' a' b' ρ σ τ S' ν θ R' K O C l : M.Domain}

section
variable (l : M.Models KP) in
/-- 模型内部的单行检验。程序号、初等图、整表和生成参数均在同一个模型内取值。 -/
set_predicate Ili_grade_d / ili_grade_m (ω m n θ β j c X e Y D ρ E τ) in M using l,l.1,(kp_pair_l l) :=
  ⟪Ild_move_d(j,D,ρ,E,τ) ∧ Rgi_map_d(ω,c,X,D,ρ,e,Y,E,τ,j) ∧
    (n ∈ m → Ild_object_d(j,X,D,ρ,Y,E,τ)) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n,m) →
      Formula.satisfies_isLimitOrdinal_iff(ρ) ∧ Ra_image_union_d(j,ρ,τ) ∧
      ∀ p q, rd_entry0_sat_l(p,q,j) → Rpi_gen_d(ω,c,X,θ,n,ρ,p) → Rpi_gen_d(ω,e,Y,β,n,τ,q))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一个极限序数在带谓词初等图下的逐点像的并仍为极限。 -/
theoremₛ ili_image_limit_l (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (emb : Spred_s1_emb_d I X A Y B j) (low : M.MemberSubset ρ X)
    (lim : M.IsLimitOrdinal ρ) (img : Ra_image_union_d j ρ τ) : M.IsLimitOrdinal τ := by
  have map := emb.bounded_l k tx ty
  haveₛ⟨_,_,_,_,s,t,h⟩ := emb
  have fin := (h.s0_l I).fin_map_l k s t tx ty
  haveₛ⟨ν,ln,other,_⟩ := map.limit_image_l Z fin lim low
  exact (Z.1.eq_of_same_members _ _ fun i => (other i).trans (img i).symm) ▸ ln

/-- 反向使用内部名字前，先从源投射和逐点像验证目标投射仍是极限。
两个判据由此在实际的带谓词箭头上等价。 -/
theoremₛ ili_grade_iff_l (hw : M.IsOmega ω) (lx : Ra_level_d A X) (ly : Ra_level_d B Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (emb : Spred_s1_emb_d I X A Y B j) :
    Ild_grade_d k ω m n θ β j sx sy D ρ E τ ↔ Ili_grade_d k ω m n θ β j c X e Y D ρ E τ := by
  haveₛ⟨_,oa,left⟩ := id lx
  haveₛ⟨_,ob,right⟩ := id ly
  haveₛ⟨_,xx⟩ := sx.1.2.1
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ot := (hx.nonempty_limit_l Z oa left xx).1
  have og := (hy.nonempty_limit_l Z ob right yy).1
  have low := lev.bound_subset_l hx ot
  have sub := dst.bound_subset_l hy og
  have tx := ja_value_trans_l K left
  have ty := ja_value_trans_l K right
  have map := emb.bounded_l k tx ty
  have blocks := rgi_map_iff_l Z hw lx ly sx sy low sub map (D := D) (E := E)
  have src {p} (lim : M.IsLimitOrdinal ρ) :=
    rpi_gen_l Z hw ot oa left sx (lx.closed_l K) lim low lev (p := p)
  have out {q} lim img :=
    rpi_gen_l Z hw og ob right sy (ly.closed_l K) (ili_image_limit_l Z tx ty emb low lim img) sub dst (p := q)
  constructor
  · intro good
    refine ⟨good.move,blocks.mp good.blocks,good.lower,fun eq => ?_⟩
    haveₛ⟨lim,img,send⟩ := good.upper eq
    exact ⟨lim,img,fun _ _ pq gen => (out lim img).mpr (send _ _ pq ((src lim).mp gen))⟩
  rintro ⟨move,check,lower,upper⟩
  refine ⟨move,blocks.mpr check,lower,fun eq => ?_⟩
  haveₛ⟨lim,img,send⟩ := upper eq
  exact ⟨lim,img,fun _ _ pq gen => (out lim img).mp (send _ _ pq ((src lim).mpr gen))⟩
end

section
variable (l : M.Models KP) in
/-- 在实际模型列 O 和标签列 P 中读取某站的带谓词结构码及其高度。 -/
set_predicate Ili_view_d / ili_view_m (O P i X A c R θ) in M using l,l.1,(kp_pair_l l) :=
  ⟪(∀ x, x ∈ X ↔ Ep_at_d(O,i,x)) ∧
    (∀ x, x ∈ A ↔ x ∈ X ∧ rd_entry0_sat_l(i,x,P)) ∧ Spred_d(c,X,A,R) ∧ Ra_height_d(θ,X)⟫

variable (l : M.Models KP) in
/-- 所有次数不超过 m 的行都由相同的一条实际箭头 j 搬运。 -/
set_predicate Ili_arrow_d / ili_arrow_m (ω O P m i t j) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ X A c R θ, Ili_view_d(O,P,i,X,A,c,R,θ) →
    ∀ Y B e S β, Ili_view_d(O,P,t,Y,B,e,S,β) →
    ∀ n D ρ E τ, (n ∈ m ∨ Formula.satisfies_extensionalEq_iff_eq(n,m)) →
      Rth_level_d(ω,c,X,θ,n,D,ρ) → Rth_level_d(ω,e,Y,β,n,E,τ) →
      Ili_grade_d(ω,m,n,θ,β,j,c,X,e,Y,D,ρ,E,τ)⟫

variable (l : M.Models KP) in
/-- 在指定分支段 J 上，所有指向 t 的箭头均满足次数判据。 -/
set_predicate Ili_station_d / ili_station_m (ω J O G P m t) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i ∈ J, ∀ j, It_map_d(G,i,t,j) → Ili_arrow_d(ω,O,P,m,i,t,j)⟫

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
include k

theoremₛ Itp_node_d.view_l (node : Itp_node_d O P i X A)
    (sx : Spred_d I c X A R) (ht : Ra_height_d θ X) : Ili_view_d k O P i X A c R θ :=
  ⟨node.domain,fun _ => ⟨fun h => ⟨node.sub _ h,(node.label_l k (node.sub _ h)).mpr h⟩,
    fun h => (node.label_l k h.1).mp h.2⟩,sx,ht⟩

theoremₛ Ili_view_d.unique_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P i Y B e S β) : X = Y ∧ A = B ∧ c = e ∧ R = S ∧ θ = β := by
  obtain rfl := k.1.eq_of_same_members X Y fun x => (a.1 x).trans (b.1 x).symm
  obtain rfl := k.1.eq_of_same_members A B fun x => (a.2.1 x).trans (b.2.1 x).symm
  haveₛ⟨rfl,rfl⟩ := spred_unique_l I k.1 a.2.2.1 b.2.2.1
  exact ⟨rfl,rfl,rfl,rfl,k.1.eq_of_same_members _ _ fun x => (a.2.2.2 x).trans (b.2.2.2 x).symm⟩
end

/-- 带谓词的实际节点列。只保留节点为含 ω 的 Jensen 层和一级初等性，
不在树中加入次数条件。 -/
structure Ili_tree_d (l : M.Models KP) (ω α T O G P : M.Domain) : Prop where
  graph : It_diagram_d (kp_pair_l l) ω α T O G
  levels : ∀ i, M.mem i α → ∃ X A, Itp_node_d O P i X A ∧ Ra_level_d A X ∧ M.mem ω X
  maps : Itp_maps_d l α O G P

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 从同一个根谓词恢复节点列，ω 由树上各站的实际源模型给出。 -/
theoremₛ Itp_predicate_d.indexed_l (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (lev : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P) :
    Ili_tree_d k ω α T O G P := by
  refine ⟨tree.diagram,?_,pred.maps_l CM tree models root lev empty (fun _ h => h)⟩
  intro i ia
  haveₛ⟨V,D,_,node,level,_⟩ := pred.node_l CM tree models root lev empty ia
  haveₛ⟨d,S,id',mv,tv⟩ := node.model_l Z tree.diagram models ia
  haveₛ⟨_,_,_,md,ready⟩ := (tree.sources _ _ id').mem_l Z ⟨V,S,mv,tv⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mv.1 md.1
  exact ⟨V,D,node,level,ready.omega_mem⟩
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

theoremₛ Ili_tree_d.view_l (ia : M.mem i α) :
    ∃ X A c R θ, Ili_view_d k O P i X A c R θ := by
  haveₛ⟨X,A,node,⟨_,_,lx⟩,wx⟩ := tree.levels _ ia
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨ω,wx⟩ node.sub
  haveₛ⟨θ,_,ht⟩ := KP.ordinal_part_l k (ja_value_trans_l K lx)
  exact ⟨X,A,c,R,θ,node.view_l k sx ht⟩

theoremₛ Ili_tree_d.data_l (ia : M.mem i α) (a : Ili_view_d k O P i X A c R θ) :
    Itp_node_d O P i X A ∧ Ra_level_d A X ∧ M.mem ω X ∧ M.IsOrdinal θ := by
  haveₛ⟨V,D,node,level,wv⟩ := tree.levels _ ia
  obtain rfl := Z.1.eq_of_same_members X V fun x => (a.1 x).trans (node.domain x).symm
  have eq : A = D := Z.1.eq_of_same_members _ _ fun x =>
    (a.2.1 x).trans ⟨fun h => (node.label_l k h.1).mp h.2,
      fun h => ⟨node.sub _ h,(node.label_l k (node.sub _ h)).mpr h⟩⟩
  subst D
  haveₛ⟨_,oa,lx⟩ := id level
  exact ⟨node,level,wv,(a.2.2.2.nonempty_limit_l Z oa lx wv).1⟩

theoremₛ Ili_tree_d.emb_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P t Y B e S β) (edge : It_map_d G i t j) :
    Spred_s1_emb_d I X A Y B j := by
  haveₛ⟨ia,ta⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)
  exact tree.maps.step_l k ia ta edge (tree.data_l Z ia a).1 (tree.data_l Z ta b).1

theoremₛ Ili_tree_d.map_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P t Y B e S β) (edge : It_map_d G i t j) :
    Spred_s1map_d I c R e S j a.2.2.1.1 b.2.2.1.1 := by
  haveₛ⟨_,_,_,_,sx,sy,map⟩ := tree.emb_l Z a b edge
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 a.2.2.1 sx
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 b.2.2.1 sy
  exact map

/-- 模型内部的逐行检验等价于该箭头对实际带谓词结构的次数作用。 -/
theoremₛ Ili_tree_d.arrow_l (hw : M.IsOmega ω)
    (a : Ili_view_d k O P i X A c R θ) (b : Ili_view_d k O P t Y B e S β)
    (edge : It_map_d G i t j) :
    Ili_arrow_d k ω O P m i t j ↔ Ild_degree_d k ω m θ β j a.2.2.1 b.2.2.1 := by
  haveₛ⟨ia,ta⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)
  have left := (tree.data_l Z ia a).2.1
  have right := (tree.data_l Z ta b).2.1
  have emb := tree.emb_l Z a b edge
  constructor
  · intro test n D ρ E τ nm lev dst
    exact (ili_grade_iff_l Z hw left right a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2 lev dst emb).mpr
      (test _ _ _ _ _ a _ _ _ _ _ b _ _ _ _ _ nm lev dst)
  intro good X' A' c' R' γ a' Y' B' e' S' δ b' n D ρ E τ nm lev dst
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a.unique_l k a'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := b.unique_l k b'
  exact (ili_grade_iff_l Z hw left right a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2 lev dst emb).mp
    (good nm lev dst)

/-- 在原树中直接读取复合证书。三个节点允许重合。 -/
theoremₛ Ili_tree_d.triangle_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P r U C u Q γ) (d' : Ili_view_d k O P t Y B e S β)
    (left : It_map_d G i r j) (right : It_map_d G r t g) (edge : It_map_d G i t f) :
    Cp0_d X U Y j g f := by
  have fj := (tree.map_l Z a b left).inject.1
  have fg := (tree.map_l Z b d' right).inject.1
  refine ⟨fn0_of_function_l k (tree.map_l Z a d' edge).inject.1,fun x xx => ?_⟩
  balance [fj.2.2,fg.2.2,tree.graph.comp _ _ _ _ _ _ left right edge]

theoremₛ Ili_tree_d.comp_l (hw : M.IsOmega ω)
    (left : It_map_d G i r j) (right : It_map_d G r t g) (edge : It_map_d G i t f)
    (first : Ili_arrow_d k ω O P m i r j) (last : Ili_arrow_d k ω O P m r t g) :
    Ili_arrow_d k ω O P m i t f := by
  haveₛ⟨ia,ra⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z left)
  have ta := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z right)).2
  haveₛ⟨_,_,_,_,_,a⟩ := tree.view_l Z ia
  haveₛ⟨_,_,_,_,_,b⟩ := tree.view_l Z ra
  haveₛ⟨_,_,_,_,_,c⟩ := tree.view_l Z ta
  have og := (tree.data_l Z ra b).2.2.2
  have ob := (tree.data_l Z ta c).2.2.2
  exact (tree.arrow_l Z hw a c edge).mpr (Ild_degree_d.comp_l Z hw og ob a.2.2.1 b.2.2.1 c.2.2.1
    (tree.map_l Z a b left).inject.1 ((tree.map_l Z b c right).s0_l I)
    (tree.triangle_l Z a b c left right edge) ((tree.arrow_l Z hw a b left).mp first)
    ((tree.arrow_l Z hw b c right).mp last))

/-- 原树的自箭头是恒等映射。严格低级投射允许等于全高度；
只有最后一行在取逐点像的并时使用极限性。 -/
theoremₛ Ili_tree_d.identity_l (hw : M.IsOmega ω)
    (view : Ili_view_d k O P t Y B e S β) (edge : It_map_d G t t j)
    (lev : Rth_level_d k ω e Y β m E τ) (lim : M.IsLimitOrdinal τ) :
    Ili_arrow_d k ω O P m t t j := by
  have ta := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)).1
  have ob := (tree.data_l Z ta view).2.2.2
  have fn := (tree.map_l Z view view edge).inject.1
  have same := tree.graph.identity _ _ edge
  have diag x (xy : M.mem x Y) : Rd_entry_d x x j := by
    chaseₛ [fn] at x as ⟨y,_,h⟩
    exact (same _ _ h).symm ▸ h
  apply (tree.arrow_l Z hw view view edge).mpr
  intro n D ρ V σ nm src dst
  obtain ⟨rfl,rfl⟩ := src.unique_l Z hw ob dst
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ab
    obtain rfl := same _ _ ab
    refine ⟨Iff.rfl,fun p q T W pq tw hit => ?_⟩
    obtain rfl := same _ _ pq
    exact same _ _ tw ▸ hit
  · intro l φ _ _ v w vw
    obtain rfl := funext fun i => same _ _ (vw i)
    exact Iff.rfl
  · intro _
    refine ⟨?_,fun p q V pq hit => ⟨V,(same _ _ pq).symm ▸ hit⟩⟩
    rcases src.unfold_l.2.1.1 with eq | ⟨rt,_⟩
    · exact .inr ⟨eq.symm ▸ view.2.2.2,eq.symm ▸ view.2.2.2⟩
    · exact .inl (diag _ ((view.2.2.2 _).mp rt).1)
  rintro rfl
  obtain ⟨rfl,rfl⟩ := src.unique_l Z hw ob lev
  refine ⟨lim,fun x => ?_,fun _ _ pq gen => same _ _ pq ▸ gen⟩
  constructor
  · intro xr
    haveₛ⟨a,ar,xa⟩ := lim.2.2 x xr
    exact ⟨a,ar,a,diag _ (src.bound_subset_l view.2.2.2 ob _ ar),xa⟩
  rintro ⟨a,ar,b,ab,xb⟩
  exact lim.1.transitive _ ar _ ((same _ _ ab).symm ▸ xb)

/-- 已检查过的箭头，除给出行号作用外，还将起点参数变成后继站的生成参数，
并保证该站投射仍是极限。 -/
theoremₛ Ili_tree_d.image_l (hw : M.IsOmega ω)
    (a : Ili_view_d k O P i X A c R θ) (b : Ili_view_d k O P t Y B e S β)
    (edge : It_map_d G i t j) (good : Ili_arrow_d k ω O P m i t j)
    (lev : Rth_level_d k ω c X θ m D ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p) :
    ∃ E τ q, Rth_level_d k ω e Y β m E τ ∧ M.IsLimitOrdinal τ ∧
      Rd_entry_d p q j ∧ M.mem q Y ∧ Rp_row_gen_d k ω β m τ b.2.2.1 q := by
  haveₛ⟨ia,ta⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)
  haveₛ⟨_,⟨_,_,lx⟩,_,ot⟩ := tree.data_l Z ia a
  haveₛ⟨_,⟨_,_,ly⟩,_,ob⟩ := tree.data_l Z ta b
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y m lev.unfold_l.1
  haveₛ⟨lim,img,names⟩ := (((tree.arrow_l Z hw a b edge).mp good) (.inr rfl) lev dst).upper rfl
  have bound := ili_image_limit_l Z (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    (tree.emb_l Z a b edge) (lev.bound_subset_l a.2.2.2 ot) lim img
  chaseₛ [(tree.map_l Z a b edge).inject] at p as ⟨q,qy,pq⟩
  exact ⟨E,τ,q,dst,bound,pq,qy,names _ _ pq gen⟩

/-- 严格低级在两端同时为极限投射。全高度时各自使用非空 Jensen 层的高度，
对象情形则沿有界初等映射双向传递。 -/
theoremₛ Ili_tree_d.object_limit_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P t Y B e S β) (edge : It_map_d G i t j)
    (obj : Ild_object_d j X D ρ Y E τ) :
    M.IsLimitOrdinal ρ ↔ M.IsLimitOrdinal τ := by
  haveₛ⟨ia,ta⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)
  haveₛ⟨_,⟨_,oa,lx⟩,wx,_⟩ := tree.data_l Z ia a
  haveₛ⟨_,⟨_,ob,ly⟩,wy,_⟩ := tree.data_l Z ta b
  rcases obj.1 with pair | ⟨full,full'⟩
  · have map := (tree.emb_l Z a b edge).bounded_l k (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    constructor <;> intro lim <;>
      transferₛ from lim via map.delta using [pair,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  exact iff_of_true (full.nonempty_limit_l Z oa lx wx) (full'.nonempty_limit_l Z ob ly wy)

/-- 若目标的低级投射确实是对象，原投射也严格低于原高度。 -/
theoremₛ Ili_tree_d.object_inside_l (a : Ili_view_d k O P i X A c R θ)
    (b : Ili_view_d k O P t Y B e S β) (edge : It_map_d G i t j)
    (lev : Rth_level_d k ω c X θ n D ρ) (obj : Ild_object_d j X D ρ Y E τ)
    (tb : M.mem τ β) : M.mem ρ θ := by
  rcases obj.1 with pair | ⟨_,height⟩
  · have ia := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)).1
    have ord := lev.unfold_l.2.1.ordinal_l (tree.data_l Z ia a).2.2.2
    exact (a.2.2.2 _).mpr ⟨(tree.map_l Z a b edge).inject.1.input_mem_of_pairMember pair,ord⟩
  exact (KP.mem_irrefl_d k τ ((height _).mpr ((b.2.2.2 _).mp tb))).elim

end YesMetaZFC.SetTheory.LargeCardinal
