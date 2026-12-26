import YesMetaZFC.SetTheory.Descriptive.Borel.Compression
import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Suslin
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
open scoped YesMetaZFC.Tactic.Slim

/-! # 截面非良基性的布尔运算图

Y 是辅助串空间。E(y,s) 表示柱 s 启用节点 y。标签依次表示
0 柱、1 节点未启用、2 高度至少为 i、3 没有高度至少为 i 的前驱、
4 在第 χ 轮仍有节点。这五个固定数码只用于区分运算。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (n : Nat) in
set_predicate In_at_d / in_at_m (p i y) in M :=
  ⟪∃ a, num_sat_l[n] (a) ∧ Rd_triple_d(p,a,i,y)⟫

variable (n : Nat) in
set_predicate In_bit_d / in_bit_m (V i y) in M :=
  ⟪∃ p ∈ V, In_at_d[n] (p,i,y)⟫

set_predicate In_edge_d / in_edge_m (S Y R E ρ χ p q) in M :=
  ⟪(∃ y ∈ Y, In_at_d[1] (q,χ,y) ∧ ∃ s ∈ S, Rd_entry_d(y,s,E) ∧ In_at_d[0] (p,χ,s)) ∨
    (∃ i ∈ ρ, ∃ y ∈ Y, In_at_d[2] (q,i,y) ∧ (In_at_d[1] (p,χ,y) ∨ ∃ j ∈ i, In_at_d[3] (p,j,y))) ∨
    (∃ i ∈ ρ, ∃ y ∈ Y, In_at_d[3] (q,i,y) ∧ ∃ t ∈ Y, Rd_entry_d(t,y,R) ∧ In_at_d[2] (p,i,t)) ∨
    (In_at_d[4] (q,χ,χ) ∧ ∃ y ∈ Y, In_at_d[2] (p,χ,y))⟫

set_predicate In_low_d / in_low_m (P Y i) in M :=
  ⟪∃ q ∈ P, ∃ y ∈ Y, In_at_d[2] (q,i,y) ∨ In_at_d[3] (q,i,y)⟫

structure In_net_d (Z : M.Models ZF) (S Y R E ρ χ T L N F : M.Domain) : Prop where
  ordinal : M.IsOrdinal ρ
  limit : M.mem χ ρ
  nodes : ∀ {n p i y}, In_at_d n p i y → M.mem i ρ → M.mem y S ∨ M.mem y Y ∨ y = χ → M.mem p T
  edge : ∀ p q, Rd_entry_d p q L ↔ M.mem p T ∧ M.mem q T ∧ In_edge_d S Y R E ρ χ p q
  neg : ∀ p, M.mem p N ↔ M.mem p T ∧ (¬ ∃ s, M.mem s S ∧ In_at_d 0 p χ s) ∧ ¬ In_at_d 4 p χ χ
  leaf : ∀ p s, Rd_entry_d p s F ↔ M.mem s S ∧ In_at_d 0 p χ s
  func : M.IsSetFunction I F

include Z in
theoremₛ in_at_l (n : Nat) (i y : M.Domain) : ∃ p, In_at_d n p i y := by
  obtain ⟨a,ha⟩ := num_exists_l k n
  obtain ⟨u,iy⟩ := I.total i y
  obtain ⟨p,au⟩ := I.total a u
  exact ⟨p,a,ha,u,iy,au⟩

theoremₛ In_at_d.injective_l (kp : M.Models KP) {n m p i y j t}
    (a : In_at_d (M := M) n p i y) (b : In_at_d m p j t) : n = m ∧ i = j ∧ y = t := by
  obtain ⟨x,hx,v,iy,xv⟩ := a
  obtain ⟨w,hw,u,jt,wu⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xv wu
  exact ⟨num_injective_l kp hx hw,kpair_injective_l M iy jt⟩

theoremₛ In_at_d.unique_l (ext : Extensional M) {n p q i y}
    (a : In_at_d (M := M) n p i y) (b : In_at_d n q i y) : p = q := by
  obtain ⟨x,hx,v,iy,xv⟩ := a
  obtain ⟨w,hw,u,iy',wu⟩ := b
  obtain rfl := num_unique_l ext hx hw
  obtain rfl := kpair_unique_l M ext iy iy'
  exact kpair_unique_l M ext xv wu

theoremₛ In_at_d.bit_l (ext : Extensional M) {n p i y} (a : In_at_d (M := M) n p i y) (V : M.Domain) :
    In_bit_d n V i y ↔ M.mem p V :=
  ⟨fun ⟨_,h,t⟩ => t.unique_l ext a ▸ h,fun h => ⟨p,h,a⟩⟩

variable {S Y R E ρ χ T L N F : M.Domain}
    (net : In_net_d Z S Y R E ρ χ T L N F)
include net

theoremₛ In_net_d.wf_l : Wf_rel_d T L := by
  rintro P sub ⟨p,hp⟩
  apply Classical.byContradiction
  intro no
  have down q (hq : M.mem q P) : ∃ u, M.mem u P ∧ In_edge_d S Y R E ρ χ u q := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨q,hq,fun u hu e => bad ⟨u,hu,((net.edge u q).mp e).2.2⟩⟩
  have forbid {q i y} (hq : M.mem q P) (leaf : In_at_d 0 q i y) : False := by
    obtain ⟨u,_,e⟩ := down q hq
    rcases e with ⟨_,_,a,_⟩ | ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,_,a,_⟩ | ⟨a,_⟩ <;>
      cases (leaf.injective_l k a).1
  have active {q i y} (hq : M.mem q P) (lack : In_at_d 1 q i y) : False := by
    obtain ⟨u,hu,e⟩ := down q hq
    rcases e with ⟨_,_,_,_,_,_,a⟩ | ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,_,a,_⟩ | ⟨a,_⟩
    · exact forbid hu a
    all_goals cases (lack.injective_l k a).1
  letₛ D := ⟪i ∈ ρ | In_low_d(P,Y,i)⟫
  have ne : ∃ i, M.mem i D := by
    obtain ⟨q,hq,e⟩ := down p hp
    rcases e with ⟨_,_,a,_⟩ | ⟨i,hi,y,hy,a,_⟩ | ⟨i,hi,y,hy,a,_⟩ | ⟨_,y,hy,c⟩
    · exact (active hp a).elim
    · exact ⟨i,(hD i).mpr ⟨hi,p,hp,y,hy,Or.inl a⟩⟩
    · exact ⟨i,(hD i).mpr ⟨hi,p,hp,y,hy,Or.inr a⟩⟩
    · exact ⟨χ,(hD χ).mpr ⟨net.limit,q,hq,y,hy,Or.inl c⟩⟩
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨ir,q,hq,y,_,kind⟩ := (hD i).mp hi
  have large {v t} (hv : M.mem v P) (a : In_at_d 2 v i t) : False := by
    obtain ⟨u,hu,e⟩ := down v hv
    rcases e with ⟨_,_,c,_⟩ | ⟨j,_,w,hw,c,h⟩ | ⟨_,_,_,_,c,_⟩ | ⟨c,_⟩
    · cases (a.injective_l k c).1
    · obtain ⟨_,rfl,rfl⟩ := a.injective_l k c
      rcases h with l | ⟨b,bi,d⟩
      · exact active hu l
      exact min b ((hD b).mpr ⟨net.ordinal.transitive _ ir _ bi,u,hu,t,hw,Or.inr d⟩) bi
    all_goals cases (a.injective_l k c).1
  rcases kind with a | a
  · exact large hq a
  obtain ⟨u,hu,e⟩ := down q hq
  rcases e with ⟨_,_,c,_⟩ | ⟨_,_,_,_,c,_⟩ | ⟨_,_,_,_,c,_,_,_,d⟩ | ⟨c,_⟩
  · cases (a.injective_l k c).1
  · cases (a.injective_l k c).1
  · obtain ⟨_,rfl,_⟩ := a.injective_l k c
    exact large hu d
  · cases (a.injective_l k c).1

theoremₛ In_net_d.data_l : Ib_data_d I S T L N F := by
  refine ⟨net.wf_l Z,net.func,?_⟩
  intro p s ps
  obtain ⟨hs,a⟩ := (net.leaf p s).mp ps
  exact ⟨hs,fun h => ((net.neg p).mp h).2.1 ⟨s,hs,a⟩⟩

omit net in
theoremₛ in_net_l {ω} (hw : M.IsOmega ω) (card : M.IsInfiniteCardinal I ω ρ)
    (ss : M.CardinalLessOrEqual I S ρ) (sy : M.CardinalLessOrEqual I Y ρ)
    (limit : M.mem χ ρ) (R E : M.Domain) :
    ∃ T L N F, M.CardinalLessOrEqual I T ρ ∧ In_net_d Z S Y R E ρ χ T L N F := by
  letₛ A := ⟪(S ∪ Y as B) ∪ ρ⟫
  letₛ T := ⟪ω × (ρ × A as P)⟫ using I
  have self : M.CardinalLessOrEqual I ρ ρ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have small := ZF.infinite_union_two_l I Z hw card (ZF.infinite_union_two_l I Z hw card ss sy hB) self hA
  have size := ZF.infinite_product_l I Z hw card card.2 (ZF.infinite_product_l I Z hw card self small hP) hT
  have nodes {n p i y} (at' : In_at_d n p i y) (hi : M.mem i ρ)
      (hy : M.mem y S ∨ M.mem y Y ∨ y = χ) : M.mem p T := by
    obtain ⟨a,ha,q,iy,aq⟩ := at'
    have ya : M.mem y A := by
      apply (hA y).mpr
      rcases hy with h | h | rfl
      · exact Or.inl ((hB y).mpr (Or.inl h))
      · exact Or.inl ((hB y).mpr (Or.inr h))
      · exact Or.inr limit
    exact (hT p).mpr ⟨a,num_mem_l Z.1 hw ha,q,(hP q).mpr ⟨i,hi,y,ya,iy⟩,aq⟩
  obtainₛ L,rel,edge := ⟪p, q ∈ T | In_edge_d(S,Y,R,E,ρ,χ,p,q)⟫ using I
  letₛ N := ⟪p ∈ T | (¬ ∃ s ∈ S, In_at_d[0] (p,χ,s)) ∧ ¬ In_at_d[4] (p,χ,χ)⟫
  letₛ U := ⟪T ∪ S⟫
  obtainₛ F,rf,raw := ⟪p, s ∈ U | s ∈ S ∧ In_at_d[0] (p,χ,s)⟫ using I
  have leaf p s : Rd_entry_d p s F ↔ M.mem s S ∧ In_at_d 0 p χ s :=
    (raw p s).trans ⟨fun h => h.2.2,fun h => ⟨(hU p).mpr (Or.inl (nodes h.2 limit (Or.inl h.1))),
      (hU s).mpr (Or.inr h.1),h⟩⟩
  exact ⟨T,L,N,F,size,card.1.1,limit,nodes,edge,hN,leaf,rf.1,fun p s t ps pt =>
    (((leaf p s).mp ps).2.injective_l k ((leaf p t).mp pt).2).2.2⟩

end YesMetaZFC.SetTheory.Descriptive
