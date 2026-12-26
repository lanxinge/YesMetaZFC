import YesMetaZFC.SetTheory.Descriptive.Partition.Bits
import YesMetaZFC.SetTheory.Collapse.RelationRank
open scoped YesMetaZFC.Tactic.Slim

/-! # 一族截面的共同序数界

R 给出辅助节点上的比较，H 决定每个局面 s 的截面。
在良基截面的不交并上统一求秩，避免同时为各截面选择良序或编号。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ks_slice_d / ks_slice_m (Y H s X) in M :=
  ⟪∀ y, y ∈ X ↔ y ∈ Y ∧ Rd_entry_d(s,y,H)⟫

set_predicate Ks_tag_d / ks_tag_m (Y H R p) in M :=
  ⟪∃ s y X, KPair_d(p,s,y) ∧ Ks_slice_d(Y,H,s,X) ∧ Wf_rel_d(X,R) ∧ y ∈ X⟫

set_predicate Ks_edge_d / ks_edge_m (R p q) in M :=
  ⟪∃ s y t, KPair_d(p,s,y) ∧ KPair_d(q,s,t) ∧ Rd_entry_d(y,t,R)⟫

set_predicate Ks_value_d / ks_value_m (f s y i) in M :=
  ⟪∃ p, KPair_d(p,s,y) ∧ Rd_entry_d(p,i,f)⟫

noncomputable defₛ Ks_bound_d (J : kpair_convention_l.Interpretation M) (S Y H R τ : M.Domain) : Prop :=
  ∀ s X, M.mem s S → Ks_slice_d Y H s X → Wf_rel_d X R →
    ∃ α g, M.IsOrdinal α ∧ M.MemberSubset α τ ∧ Fn0_d X α g ∧
      (∀ i, M.mem i α → ∃ y, M.mem y X ∧ Rd_entry_d y i g) ∧
      Wr_d J X R g

variable {S Y H R T W : M.Domain}

include Z in
theoremₛ ks_slice_l (Y H s : M.Domain) : ∃ X, Ks_slice_d Y H s X := by
  letₛ X := ⟪y ∈ Y | Rd_entry_d(s,y,H)⟫
  exact ⟨X,hX⟩

theoremₛ Ks_slice_d.sub_l {s X : M.Domain} (h : Ks_slice_d Y H s X) : M.MemberSubset X Y :=
  fun y hy => ((h y).mp hy).1

theoremₛ Ks_slice_d.unique_l (ext : Extensional M) {s X X'} (h : Ks_slice_d Y H s X)
    (u : Ks_slice_d Y H s X') : X = X' := ext.eq_of_same_members X X' fun y => (h y).trans (u y).symm

variable (node : ∀ p s y, I.Codes p s y →
    (M.mem p T ↔ M.mem s S ∧ ∃ X, Ks_slice_d Y H s X ∧ Wf_rel_d X R ∧ M.mem y X))
    (tags : ∀ p, M.mem p T → ∃ s y, I.Codes p s y)
    (edge : ∀ p q, Rd_entry_d p q W ↔ M.mem p T ∧ M.mem q T ∧ Ks_edge_d R p q)
include node edge

include tags in
theoremₛ ks_wf_l : Wf_rel_d T W := by
  rintro A sub ⟨p,hp⟩
  obtain ⟨s,y,sy⟩ := tags p (sub _ hp)
  obtain ⟨_,X,slice,wf,yx⟩ := (node p s y sy).mp (sub _ hp)
  letₛ C := ⟪v ∈ X | ∃ q ∈ A, KPair_d(q,s,v)⟫
  obtain ⟨v,hv,min⟩ := wf C (fun a h => ((hC a).mp h).1) ⟨y,(hC y).mpr ⟨yx,p,hp,sy⟩⟩
  obtain ⟨_,q,hq,sv⟩ := (hC v).mp hv
  refine ⟨q,hq,?_⟩
  intro r hr rq
  obtain ⟨rt,_,s',w,v',sw,sv',wv⟩ := (edge r q).mp rq
  obtain ⟨rfl,rfl⟩ := I.injective sv sv'
  obtain ⟨_,X',slice',_,wx⟩ := (node r s w sw).mp rt
  obtain rfl := slice.unique_l Z.1 slice'
  exact min w ((hC w).mpr ⟨wx,r,hr,sw⟩) wv

theoremₛ ks_bound_l {α f} (rank : Wr_d I T W f) (fn : M.IsSetFunctionFromTo I f T α) :
    Ks_bound_d I S Y H R α := by
  intro s X hs slice wf
  obtain ⟨β,g,ob,fg,onto,rg⟩ := wr_exists_l I Z wf
  have below : M.MemberSubset β α := by
    obtainₛ (point) u,fu,read := ⟪y ∈ X ↦ i ∈ α | Ks_value_d(f,s,y,i)⟫ using I
    case value =>
      intro y hy
      obtain ⟨p,sy⟩ := I.total s y
      obtain ⟨i,hi,pi⟩ := fn.2.2 p ((node p s y sy).mpr ⟨hs,X,slice,wf,hy⟩)
      refine ⟨i,hi,⟨p,sy,pi⟩,?_⟩
      rintro j ⟨q,sy',qj⟩
      exact fn.1.2 p i j pi (I.unique sy' sy ▸ qj)
    have rank' : Wr_d I X R u := by
      refine ⟨fu.1,fu.2.1,?_⟩
      intro y i yi
      obtain ⟨hy,p,sy,pi⟩ := (read y i).mp yi
      obtain ⟨oi,step⟩ := rank.2.2 p i pi
      refine ⟨oi,fun j => (step j).trans ⟨?_,?_⟩⟩
      · rintro ⟨q,l,qt,qp,ql,jl⟩
        obtain ⟨_,_,s',v,y',sv,sy',vy⟩ := (edge q p).mp qp
        obtain ⟨rfl,rfl⟩ := I.injective sy sy'
        obtain ⟨_,X',slice',_,vx⟩ := (node q s v sv).mp qt
        obtain rfl := slice.unique_l Z.1 slice'
        exact ⟨v,l,vx,vy,(read v l).mpr ⟨vx,q,sv,ql⟩,jl⟩
      · rintro ⟨v,l,vx,vy,vl,jl⟩
        obtain ⟨_,q,sv,ql⟩ := (read v l).mp vl
        have qt := (node q s v sv).mpr ⟨hs,X,slice,wf,vx⟩
        exact ⟨q,l,qt,(edge q p).mpr ⟨qt,(node p s y sy).mpr ⟨hs,X,slice,wf,hy⟩,s,v,y,sv,sy,vy⟩,ql,jl⟩
    obtain rfl := wr_unique_l I Z wf rg rank'
    intro i hi
    obtain ⟨y,_,yi⟩ := onto i hi
    exact fu.output_mem_of_pairMember yi
  exact ⟨β,g,ob,below,fn0_of_function_l k fg,onto,rg⟩

omit node edge in
theoremₛ ks_sections_l {ω B κ} (cap : Ao_bound_d I ω B κ)
    (ss : M.CardinalLessOrEqual I S κ) (sy : M.CardinalLessOrEqual I Y κ) (H R : M.Domain) :
    ∃ α, M.IsOrdinal α ∧ M.CardinalLessOrEqual I α κ ∧ Ks_bound_d I S Y H R α := by
  letₛ P := ⟪S × Y⟫ using I
  letₛ T := ⟪p ∈ P | Ks_tag_d(Y,H,R,p)⟫
  obtainₛ W,rel,edge := ⟪p, q ∈ T | Ks_edge_d(R,p,q)⟫ using I
  have sub : M.MemberSubset T P := fun p hp => ((hT p).mp hp).1
  have tags p (hp : M.mem p T) : ∃ s y, I.Codes p s y := by
    obtain ⟨s,_,y,_,pair⟩ := (hP p).mp (sub _ hp)
    exact ⟨s,y,pair⟩
  have node p s y (pair : I.Codes p s y) :
      M.mem p T ↔ M.mem s S ∧ ∃ X, Ks_slice_d Y H s X ∧ Wf_rel_d X R ∧ M.mem y X := by
    rw [hT,hP]
    constructor
    · rintro ⟨⟨s',hs,y',_,p'⟩,u,v,X,p'',h⟩
      obtain ⟨rfl,rfl⟩ := I.injective pair p'
      obtain ⟨rfl,rfl⟩ := I.injective pair p''
      exact ⟨hs,X,h⟩
    · rintro ⟨hs,X,h,wf,hx⟩
      exact ⟨⟨s,hs,y,h.sub_l _ hx,pair⟩,s,y,X,pair,h,wf,hx⟩
  have size := (show M.CardinalLessOrEqual I T P from ZF.exists_inclusionInjection Z I sub).comp_l Z
    (cap.product_l Z ss sy hP)
  obtain ⟨α,f,oa,fn,onto,rank⟩ := wr_exists_l I Z (ks_wf_l Z node tags edge)
  exact ⟨α,oa,ZF.ordinal_image_bound_l I Z cap.card.1.1 size fn onto,ks_bound_l Z node edge rank fn⟩

end YesMetaZFC.SetTheory.Descriptive
