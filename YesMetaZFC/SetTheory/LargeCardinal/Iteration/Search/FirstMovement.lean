import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Growth

/-! # 沿过渡图找到第一次移动旧序数的实际边

在所有元素都来自旧像的节点，用最小被移动元素和外延性处理新增成员。
将此结论用于第一个移动给定序数段的节点，即找到低临界点。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f g P i x y a b r V z t h D F : M.Domain}
variable {p u v α E J L Q T U W G a' O : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (graph : It_diagram_d I ω α T O G)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include graph

theoremₛ It_diagram_d.identity_at_l (edge : It_map_d G i i h) (at' : Ep_at_d O i x) :
    Rd_entry_d x x h := by
  haveₛ⟨b,X,S,ib,key,xx⟩ := at'
  haveₛ⟨_,_,mx⟩ := graph.models _ _ ib
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mx.1
  have m := graph.elementary _ _ _ _ _ _ _ _ _ edge ib ib mx mx
  haveₛ⟨y,_,xy⟩ := m.1.1.2.2 x xx
  exact (graph.identity _ _ edge _ _ xy).symm ▸ xy

include models

/-- 若到达该节点之前的箭头固定传递集，则全由旧名字覆盖的节点也固定它。 -/
theoremₛ Itp_covered_d.fixed_l (hw : M.IsOmega ω) (cover : Itp_covered_d T J O G j)
    (above : ∀ u, M.mem u J → Rd_entry_d i u T)
    (tr : M.TransitiveSet E) (src : ∀ x, M.mem x E → Ep_at_d O i x)
    (edge : It_map_d G i j h)
    (old : ∀ ⦃u g⦄, M.mem u j → Rd_entry_d u j T → It_map_d G i u g →
      ∀ x, M.mem x E → Rd_entry_d x x g) :
    ∀ x, M.mem x E → Rd_entry_d x x h := by
  obtainₛ D,bad := ⟪x ∈ E | ¬ rd_entry0_sat_l(x,x,h)⟫ via₀ k
  intro t te
  apply Classical.byContradiction
  intro no
  haveₛ⟨x,xd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨t,(bad _).mpr ⟨te,no⟩⟩
  obtain ⟨xe,moved⟩ := (bad x).mp xd
  have low y (yx : M.mem y x) : Rd_entry_d y y h :=
    Classical.byContradiction fun miss => min y ((bad _).mpr ⟨tr _ xe _ yx,miss⟩) yx
  haveₛ⟨c,V,R,ic,key,xv⟩ := src x xe
  haveₛ⟨_,_,mv,_⟩ := models i c ic
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mv.1.1
  haveₛ⟨b,jb⟩ := (graph.model_domain j).mp (graph.order.bound _ _ (graph.map_bound_l Z edge)).2
  haveₛ⟨W,S,mw,tw⟩ := models j b jb
  have f := graph.elementary _ _ _ _ _ _ _ _ _ edge ic jb mv.1 mw.1
  haveₛ⟨a,aw,xa⟩ := f.1.1.2.2 x xv
  apply moved
  suffices eq : a = x from eq ▸ xa
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro za
    haveₛ⟨u,y,uj,lt,prev,_,e,step,yz⟩ := cover z ⟨b,W,S,jb,mw.1.1,tw a aw z za⟩
    haveₛ⟨g,ig⟩ := graph.map_l Z (above _ uj)
    haveₛ⟨d,ud⟩ := (graph.model_domain u).mp (graph.order.bound _ _ prev).1
    haveₛ⟨U,Q,mu,_⟩ := models u d ud
    have p := graph.elementary _ _ _ _ _ _ _ _ _ step ud jb mu.1 mw.1
    have through {r v} (re : M.mem r E) (rv : Rd_entry_d r v e) : Rd_entry_d r v h :=
      graph.comp _ _ _ _ _ _ ig step edge _ _ _ (old lt prev ig r re) rv
    have xu := (graph.elementary _ _ _ _ _ _ _ _ _ ig ic ud mv.1 mu.1).1.1.output_mem_of_pairMember
      (old lt prev ig x xe)
    haveₛ⟨a',_,xa'⟩ := p.1.1.2.2 _ xu
    obtain rfl := f.1.1.1.2 _ _ _ xa (through xe xa')
    have yx := ((mu.2 _ _).mp ((p.relation_l I Z hw mu.1 mw.1 yz xa').mpr
      ((mw.2 _ _).mpr ⟨tw _ aw _ za,aw,za⟩))).2.2
    exact f.1.1.1.2 _ _ _ (low y yx) (through (tr _ xe _ yx) yz) ▸ yx
  · intro zx
    have zz := low _ zx
    exact ((mw.2 _ _).mp ((f.relation_l I Z hw mv.1 mw.1 zz xa).mp
      ((mv.2 _ _).mpr ⟨f.1.1.input_mem_of_pairMember zz,xv,zx⟩))).2.2

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 一张过渡图移动了 E 中的点。找到最早发生移动的节点，
给出实际施加的扩张子和临界点，并保留此前逐点固定的结论。 -/
theoremₛ It_tree_d.first_movement_l (P : M.Domain) (ord : M.IsOrdinal E)
    (src : ∀ x, M.mem x E → Ep_at_d O i x) (edge : It_map_d G i j h)
    (xe : M.mem x E) (moved : ¬ Rd_entry_d x x h) :
    ∃ u v V D W Q g d L F, Rd_entry_d i u T ∧ Rd_entry_d v j T ∧
      Itp_edge_d k ω T O G R P u v V D W Q g d L F ∧ M.mem d E ∧
      ∀ ⦃t f⦄, M.mem t v → Rd_entry_d t v T → It_map_d G i t f →
        ∀ y, M.mem y E → Rd_entry_d y y f := by
  have graph := tree.diagram
  have order := graph.order
  obtain ⟨ia,ja⟩ := order.bound _ _ (graph.map_bound_l Z edge)
  letₛ D := ⟪t ∈ α | rd_entry0_sat_l(t,j,T) ∧ ∃ f, it_map_sat_l(G,i,t,f) ∧
    ∃ y ∈ E, ¬ rd_entry0_sat_l(y,y,f)⟫ with bad
  haveₛ⟨v,vd,min⟩ := KP.mem_minimal_exists_d k (set := D)
    ⟨j,(bad j).mpr ⟨ja,order.refl j ja,h,edge,x,xe,moved⟩⟩
  haveₛ⟨va,vj,f,iv,y,ye,no⟩ := (bad v).mp vd
  have prev ⦃t r⦄ (lt : M.mem t v) (tv : Rd_entry_d t v T) (it : It_map_d G i t r)
      z (ze : M.mem z E) : Rd_entry_d z z r :=
    Classical.byContradiction fun miss => min t ((bad t).mpr
      ⟨order.ordinal.transitive _ va _ lt,order.trans _ _ _ tv vj,r,it,z,ze,miss⟩) lt
  have iv' := graph.map_bound_l Z iv
  have lt : M.mem i v := by
    rcases order.forward i v iv' with rfl | h
    · exact (no (graph.identity_at_l Z iv (src _ ye))).elim
    · exact h
  haveₛ⟨J,start,_,between,above⟩ := order.above_l k ia
  rcases tree.growth_l CM models P start between ((above _).mpr iv') iv' lt with
    cover | ⟨u,V,Q,W,S,g,d,L,F,_,iu,step⟩
  · exact (no (cover.fixed_l Z graph models tree.omega (fun t => (above t).mp)
      ord.transitive src iv prev y ye)).elim
  haveₛ⟨r,ir⟩ := graph.map_l Z iu
  have yy := prev step.pred.1 (graph.map_bound_l Z step.map) ir y ye
  haveₛ⟨_,crit,_⟩ := step.action.critical
  refine ⟨u,v,V,Q,W,S,g,d,L,F,iu,vj,step,?_,prev⟩
  rcases KP.ordinal_trichotomy_l k crit.ordinal (ord.mem ye) with rfl | dy | yd
  · exact ye
  · exact ord.transitive _ ye _ dy
  · exact (no (graph.comp _ _ _ _ _ _ ir step.map iv _ _ _ yy (crit.fixed y yd))).elim

end

end YesMetaZFC.SetTheory.LargeCardinal
