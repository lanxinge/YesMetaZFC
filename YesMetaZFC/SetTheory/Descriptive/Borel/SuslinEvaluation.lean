import YesMetaZFC.SetTheory.Descriptive.Borel.SuslinNetwork
open scoped YesMetaZFC.Tactic.Slim

/-! # 截面运算图的逐点语义 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate In_live_d / in_live_m (S E x y) in M :=
  ⟪∃ s ∈ S, Rd_entry_d(y,s,E) ∧ s ⊆ x⟫

variable {S Y R E ρ χ T L N F x V : M.Domain}
    (net : In_net_d Z S Y R E ρ χ T L N F) (val : Bsem_d I T L N F x V)
include net val

theoremₛ In_net_d.neg_l {p n i y} (a : In_at_d n p i y) (lo : n ≠ 0) (hi : n ≠ 4)
    (ir : M.mem i ρ) (hy : M.mem y Y) :
    In_bit_d n V i y ↔ ¬ ∃ q, M.mem q T ∧ Rd_entry_d q p L ∧ M.mem q V := by
  have pt := net.nodes a ir (Or.inr (Or.inl hy))
  have leaf : ¬ ∃ s, M.mem s S ∧ In_at_d 0 p χ s :=
    fun ⟨_,_,h⟩ => lo (a.injective_l k h).1
  have pn := (net.neg p).mpr ⟨pt,leaf,fun top => hi (a.injective_l k top).1⟩
  have lit : ¬ Blit_d I F x p := fun ⟨s,ps,_⟩ => leaf ⟨s,(net.leaf p s).mp ps⟩
  have uni : ¬ Buni_d I N F p := fun h => h.1 pn
  rw [a.bit_l Z.1,bsem_node_l I val pt]
  simp only [lit,uni,pn,false_or,true_and,false_and,or_false]

theoremₛ In_net_d.lack_l {y} (hy : M.mem y Y) : In_bit_d 1 V χ y ↔ ¬ In_live_d S E x y := by
  obtain ⟨p,a⟩ := in_at_l Z 1 χ y
  rw [net.neg_l Z val a (by decide) (by decide) net.limit hy]
  apply not_congr
  constructor
  · rintro ⟨q,qt,qp,hq⟩
    rcases ((net.edge q p).mp qp).2.2 with ⟨u,_,b,s,hs,us,leaf⟩ | ⟨_,_,_,_,b,_⟩ |
        ⟨_,_,_,_,b,_⟩ | ⟨b,_⟩
    · obtain rfl := (a.injective_l k b).2.2
      have qs := (net.leaf q s).mpr ⟨hs,leaf⟩
      exact ⟨s,hs,us,(bsem_leaf_l I val net.func qt (net.data_l Z |>.literal _ _ qs).2 qs).mp hq⟩
    all_goals cases (a.injective_l k b).1
  · rintro ⟨s,hs,ys,sx⟩
    obtain ⟨q,leaf⟩ := in_at_l Z 0 χ s
    have qt := net.nodes leaf net.limit (Or.inl hs)
    have qs := (net.leaf q s).mpr ⟨hs,leaf⟩
    exact ⟨q,qt,(net.edge q p).mpr ⟨qt,net.nodes a net.limit (Or.inr (Or.inl hy)),Or.inl ⟨y,hy,a,s,hs,ys,leaf⟩⟩,
      (bsem_leaf_l I val net.func qt (net.data_l Z |>.literal _ _ qs).2 qs).mpr sx⟩

theoremₛ In_net_d.stop_l {i y} (hi : M.mem i ρ) (hy : M.mem y Y) :
    In_bit_d 3 V i y ↔ ¬ ∃ t, M.mem t Y ∧ Rd_entry_d t y R ∧ In_bit_d 2 V i t := by
  obtain ⟨p,a⟩ := in_at_l Z 3 i y
  rw [net.neg_l Z val a (by decide) (by decide) hi hy]
  apply not_congr
  constructor
  · rintro ⟨q,_,qp,hq⟩
    rcases ((net.edge q p).mp qp).2.2 with ⟨_,_,b,_⟩ | ⟨_,_,_,_,b,_⟩ |
        ⟨_,_,_,_,b,t,ht,ty,c⟩ | ⟨b,_⟩
    · cases (a.injective_l k b).1
    · cases (a.injective_l k b).1
    · obtain ⟨_,rfl,rfl⟩ := a.injective_l k b
      exact ⟨t,ht,ty,q,hq,c⟩
    · cases (a.injective_l k b).1
  · rintro ⟨t,ht,ty,q,hq,c⟩
    have qt := net.nodes c hi (Or.inr (Or.inl ht))
    exact ⟨q,qt,(net.edge q p).mpr ⟨qt,net.nodes a hi (Or.inr (Or.inl hy)),
      Or.inr (Or.inr (Or.inl ⟨i,hi,y,hy,a,t,ht,ty,c⟩))⟩,hq⟩

theoremₛ In_net_d.height_l {i y} (hi : M.mem i ρ) (hy : M.mem y Y) :
    In_bit_d 2 V i y ↔ In_live_d S E x y ∧
      ∀ j, M.mem j i → ∃ t, M.mem t Y ∧ Rd_entry_d t y R ∧ In_bit_d 2 V j t := by
  obtain ⟨p,a⟩ := in_at_l Z 2 i y
  have pt := net.nodes a hi (Or.inr (Or.inl hy))
  rw [net.neg_l Z val a (by decide) (by decide) hi hy]
  constructor
  · intro no
    constructor
    · apply Classical.byContradiction
      intro lack
      obtain ⟨q,hq,c⟩ := (net.lack_l Z val hy).mpr lack
      have qt := net.nodes c net.limit (Or.inr (Or.inl hy))
      exact no ⟨q,qt,(net.edge q p).mpr ⟨qt,pt,Or.inr (Or.inl ⟨i,hi,y,hy,a,Or.inl c⟩)⟩,hq⟩
    · intro j ji
      apply Classical.byContradiction
      intro none
      have jr := net.ordinal.transitive _ hi _ ji
      obtain ⟨q,hq,c⟩ := (net.stop_l Z val jr hy).mpr none
      have qt := net.nodes c jr (Or.inr (Or.inl hy))
      exact no ⟨q,qt,(net.edge q p).mpr ⟨qt,pt,Or.inr (Or.inl ⟨i,hi,y,hy,a,Or.inr ⟨j,ji,c⟩⟩)⟩,hq⟩
  · rintro ⟨live,all⟩ ⟨q,_,qp,hq⟩
    rcases ((net.edge q p).mp qp).2.2 with ⟨_,_,b,_⟩ | ⟨_,_,_,_,b,h⟩ | ⟨_,_,_,_,b,_⟩ | ⟨b,_⟩
    · cases (a.injective_l k b).1
    · obtain ⟨_,rfl,rfl⟩ := a.injective_l k b
      rcases h with c | ⟨j,ji,c⟩
      · exact (net.lack_l Z val hy).mp ⟨q,hq,c⟩ live
      · exact (net.stop_l Z val (net.ordinal.transitive _ hi _ ji) hy).mp ⟨q,hq,c⟩ (all j ji)
    all_goals cases (a.injective_l k b).1

theoremₛ In_net_d.output_l {p} (a : In_at_d 4 p χ χ) :
    M.mem p V ↔ ∃ y, M.mem y Y ∧ In_bit_d 2 V χ y := by
  have pt := net.nodes a net.limit (Or.inr (Or.inr rfl))
  have nn : ¬ M.mem p N := fun h => ((net.neg p).mp h).2.2 a
  have nl : ¬ ∃ s, M.PairMember I p s F := fun ⟨s,ps⟩ => by
    cases (a.injective_l k ((net.leaf p s).mp ps).2).1
  rw [bsem_union_l I val pt nn nl]
  constructor
  · rintro ⟨q,_,qp,hq⟩
    rcases ((net.edge q p).mp qp).2.2 with ⟨_,_,b,_⟩ | ⟨_,_,_,_,b,_⟩ | ⟨_,_,_,_,b,_⟩ | ⟨_,y,hy,c⟩
    · cases (a.injective_l k b).1
    · cases (a.injective_l k b).1
    · cases (a.injective_l k b).1
    · exact ⟨y,hy,q,hq,c⟩
  · rintro ⟨y,hy,q,hq,c⟩
    have qt := net.nodes c net.limit (Or.inr (Or.inl hy))
    exact ⟨q,qt,(net.edge q p).mpr ⟨qt,pt,Or.inr (Or.inr (Or.inr ⟨a,y,hy,c⟩))⟩,hq⟩

end YesMetaZFC.SetTheory.Descriptive
