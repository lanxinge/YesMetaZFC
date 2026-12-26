import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftDiagram

/-! # 复制表在两个极限站上给出下一步的条件 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i r A V t h : M.Domain}
variable {H D F p u α β m E B J L Q s T U W G N ρ : M.Domain}
variable {σ π ν θ O C z v y w l Z₀ : M.Domain}
variable {G' H' J' N' O' P' T' b' i' p' t' v' α' : M.Domain}

variable (l : M.Models KP) in
/-- 在模型内部检查从 r 出发的每条复制记录是否携带末行真表。 -/
set_predicate Ilc_good_d / ilc_good_m (ω O P O' P' L m r) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ s j, Ilc_link_d(L,r,s,j) →
    ∀ X A c R θ, Ili_view_d(O,P,r,X,A,c,R,θ) →
    ∀ Y B e S β, Ili_view_d(O',P',s,Y,B,e,S,β) →
    ∀ D ρ E σ, Rth_level_d(ω,c,X,θ,m,D,ρ) → Rth_level_d(ω,e,Y,β,m,E,σ) →
      Rth_lift_d(j,D,ρ,E,σ)⟫

/-- 在模型的实际载体上，站间只要求纯集合语言的有界初等性。 -/
def Ilc_small_d (l : M.Models KP) (O P O' P' N L : M.Domain) : Prop :=
  ∀ ⦃r s j X A c R θ Y B e S β⦄, M.mem r N → Ilc_link_d L r s j →
    Ili_view_d l O P r X A c R θ → Ili_view_d l O' P' s Y B e S β → Ra_delta_map_d l X Y j

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    {a : Ili_view_d k O P t Y B e S β} {b : Ili_view_d k O' P' t' W E b' Q γ}
    (left : Ilc_tail_d k ω T J O G P i t m p Y B e S β a)
    (right : Ilc_tail_d k ω T' J' O' G' P' i' t' m p' W E b' Q γ b)
include Z hw one two left right

omit hw two right in
/-- 旧站恰由严格前驱上的投影图枚举。 -/
theoremₛ Ilc_tail_d.domain_l (pre : Ili_prefix_d J G t H)
    (bound : ∀ r, M.mem r Z₀ ↔ M.mem r J ∧ M.mem r t) : M.IsDomainOf I Z₀ H := by
  intro r
  rw [bound]
  constructor
  · rintro ⟨rj,rt⟩
    haveₛ⟨f,edge⟩ := one.graph.map_l Z ((left.interval _).mp rj).2
    exact ⟨f,(pre _ _).mpr ⟨rj,rt,edge⟩⟩
  rintro ⟨f,rf⟩
  haveₛ⟨rj,rt,_⟩ := (pre _ _).mp rf
  exact ⟨rj,rt⟩

omit hw left right in
/-- 复制表只列站号和映射。将其内部真表检验与两族实际投影上的检验相互还原。 -/
theoremₛ Ilc_raw_d.check_l (a : Ili_view_d k O P t Y B e S β) (b : Ili_view_d k O' P' t' W E b' Q γ)
    (pre : Ili_prefix_d J G t H) (post : Ili_prefix_d J' G' t' H')
    (dh : M.IsDomainOf I N H) (dh' : M.IsDomainOf I N' H')
    (raw : Ilc_raw_d k N O G N' O' G' L) :
    Ilc_lifts_d k ω H P H' P' L m ↔ (∀ r, M.mem r N → Ilc_good_d k ω O P O' P' L m r) := by
  constructor
  · intro tests r rn s j link X A c R θ x U C u F ν y D ρ V σ lev row
    haveₛ⟨f,rf⟩ := (dh _).mp rn
    haveₛ⟨g,sg⟩ := (dh' _).mp (raw.index rn link)
    have first := one.leg_l Z pre a x rf
    have last := two.leg_l Z post b y sg
    haveₛ⟨_,_,ic,mx⟩ := one.column_l Z pre a first
    haveₛ⟨_,_,su,mu⟩ := two.column_l Z post b last
    have cell : Ilc_cell_d H P H' P' L r X A f s U C g j :=
      ⟨first,last,link,(raw.maps rn link ic mx su mu).1⟩
    exact tests _ _ _ _ _ _ _ _ _ cell _ _ _ _ _ _ _ _ _ _ ⟨first,x.2.2.1,x.2.2.2,lev⟩
      ⟨last,y.2.2.1,y.2.2.2,row⟩
  intro all r X A f s U C g j cell c R θ D ρ u F ν V σ lev row
  haveₛ⟨_,_,_,x⟩ := one.node_l Z pre a cell.1
  haveₛ⟨_,_,_,y⟩ := two.node_l Z post b cell.2.1
  have v : Ili_view_d k O P r X A c R θ := ⟨x.1,x.2.1,lev.2.1,lev.2.2.1⟩
  have w : Ili_view_d k O' P' s U C u F ν := ⟨y.1,y.2.1,row.2.1,row.2.2.1⟩
  exact all _ ((dh _).mpr ⟨_,cell.1.1⟩) _ _ cell.2.2.1 _ _ _ _ _ v _ _ _ _ _ w
    _ _ _ _ lev.2.2.2 row.2.2.2

/-- 用坍塌前的记录构造唯一的极限图，并精确判定它是否为正次数复制。
此时尚未假设各站成功。 -/
theoremₛ Ilc_tail_d.limit_l (old : ∀ r, M.mem r N ↔ M.mem r J ∧ M.mem r t)
    (old' : ∀ s, M.mem s N' ↔ M.mem s J' ∧ M.mem s t')
    (raw : Ilc_raw_d k N O G N' O' G' L) (small : Ilc_small_d k O P O' P' N L) :
    ∃ H H' f y π D ρ V σ, Ili_prefix_d J G t H ∧ Ili_prefix_d J' G' t' H' ∧
      It_map_d G i t f ∧ Rd_entry_d p y f ∧ Ilc_map_d k H P H' P' L Y W π ∧
      (∀ j, Ilc_map_d k H P H' P' L Y W j → π = j) ∧ Ra_delta_map_d k Y W π ∧
      Rth_level_d k ω e Y β m D ρ ∧ Rth_level_d k ω b' W γ m V σ ∧
      (Rth_lift_d π D ρ V σ ↔ ∀ r, M.mem r N → Ilc_good_d k ω O P O' P' L m r) ∧
      (Rth_lift_d π D ρ V σ → Spred_s1map_d I e S b' Q π a.2.2.1.1 b.2.2.1.1 ∧ Ra_cards_d Y W π ∧
        Ilc_stage_d k ω m β γ y π a.2.2.1 b.2.2.1) := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,edge,_⟩ := left.result
  have it := one.graph.map_bound_l Z edge
  have ij := (left.interval _).mpr ⟨one.graph.order.refl _ (one.graph.order.bound _ _ it).1,it⟩
  haveₛ⟨H,H',D,ρ,V,σ,pre,post,lev,row,make⟩ := left.result.copy_l Z hw one ij left.earlier right.result
  have dh := left.domain_l Z one pre old
  have dh' := right.domain_l Z two post old'
  haveₛ⟨total,sq⟩ := raw.diagram_l Z one two pre post a b dh dh'
  have local' {r X A h s U C g j} (cell : Ilc_cell_d H P H' P' L r X A h s U C g j) : Ra_delta_map_d k X U j := by
    haveₛ⟨_,_,_,x⟩ := one.node_l Z pre a cell.1
    haveₛ⟨_,_,_,y⟩ := two.node_l Z post b cell.2.1
    exact small ((dh _).mpr ⟨_,cell.1.1⟩) cell.2.2.1 x y
  haveₛ⟨π,map,unique,delta,iff,activate⟩ := make L total sq (fun {_ _ _ _ _ _ _ _ _} => local')
  haveₛ⟨f,y,first,py,yy,gen⟩ := left.parameter_l Z one hw lev
  refine ⟨H,H',f,y,π,D,ρ,V,σ,pre,post,first,py,map,unique,delta,lev,row,
    iff.trans (raw.check_l Z one two a b pre post dh dh'),fun lift => ?_⟩
  haveₛ⟨full,cards⟩ := activate lift
  exact ⟨full,cards,a.2.2.2,b.2.2.2,delta,left.basis,right.basis,yy,D,ρ,V,σ,lev,row,lift,gen⟩

end YesMetaZFC.SetTheory.LargeCardinal
