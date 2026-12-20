import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveEvaluation

/-! # 无参数程序的恒等和坐标运算在商中保持

坐标见证属于输入有序对的两重并，故可以只用纯有界式读取，
在非序对处也保留原来的回退约定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {R η L a W N j Ξ F G p x : M.Domain}

variable (e : Extensional M) (left : Bool) in
private set_predicate Dj_axis_d / dj_axis_m (p x) in M using e,left :=
  ⟪(∃ s ∈ p, ∃ y ∈ s, if left then kpair0_sat_l(p,x,y) else kpair0_sat_l(p,y,x)) ∨
    (¬ ri_valid_sat_l(p) ∧ Formula.satisfies_extensionalEq_iff_eq(x,p))⟫

private theoremₛ dj_axis_read_l {left} (tw : M.TransitiveSet W) (pw : M.mem p W) :
    Ra_coord_d left W p x ↔ Dj_axis_d left p x := by
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨y,_,pair⟩
    have inside : ∃ s, M.mem s p ∧ M.mem y s := by
      cases left
      · exact (kpair_union_l M pair y).mpr (.inl rfl)
      · exact (kpair_union_l M pair y).mpr (.inr rfl)
    obtain_dep ⟨s,sp,ys⟩ := inside
    exact ⟨s,sp,y,ys,pair⟩
  · rintro ⟨s,sp,y,ys,pair⟩
    exact ⟨y,tw s (tw p pw s sp) y ys,pair⟩

namespace Dj_collapse_m
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Dj_collapse_m k R η L a W N j Ξ)
local_alias "Track" => Dj_tracks_d η W Ξ j t.F t.B
include t

private theoremₛ bounded_l (fn : Fn0_d W W F) (gn : Fn0_d t.U t.U G)
    {φ : Formula 1 2} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    {D : M.Domain → M.Domain → Prop} (read : ∀ ρ : Env M 2, Formula.satisfies ρ φ ↔ D (ρ.bound 0) (ρ.bound 1))
    (src : ∀ p x, Rd_entry_d p x F → D p x)
    (dst : ∀ p x, M.mem p t.U → M.mem x t.U → D p x → Rd_entry_d p x G) :
    Ra_comm_d t.g F G ∧ Track F G := by
  suffices tr : Track F G from ⟨tr.constant_l Z t (fn0_function_l k fn) (fn0_function_l k gn),tr⟩
  apply dj_tracks_l Z t
  intro s p x hit
  have law := p.delta₂_l Z x hd hc read
  obtain_dep ⟨i,⟨iv,call⟩,eq⟩ := s.win.realize_l Z (s.win.inter_l Z (s.win.principal_l Z s.coord) hit) law
  obtain_dep ⟨u,_,iu⟩ := p.row_l iv
  obtain_dep ⟨v,_,iv'⟩ := x.row_l iv
  exact dst _ _ p.inside_l x.inside_l ((eq u v iu iv').mp (src u v (call u v iu iv')))

theoremₛ identity_l (src : Ra_id_graph_d W F) (dst : Ra_id_graph_d t.U G) :
    Ra_comm_d t.g F G ∧ Track F G := by
  apply t.bounded_l Z src.1 dst.1 (φ := Formula.extensionalEq .newest (.bound 1)) (.atom ..)
    ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
    (D := Eq) (fun ρ => Formula.satisfies_extensionalEq_iff_eq Z.1 ρ .newest (.bound 1))
  · exact fun p x px => (fn0_function_l k src.1).1.2 p p x (src.2 p (src.1.bound_l px).1) px
  · rintro p _ pu _ rfl
    exact dst.2 p pu

theoremₛ coordinate_l {left} (src : Ra_coord_graph_d left W F) (dst : Ra_coord_graph_d left t.U G) :
    Ra_comm_d t.g F G ∧ Track F G := by
  let φ := dj_axis_m left (.newest : Term 2) (.bound 1)
  have hd : φ.IsDelta0 := .disj (.existsMem _ (.existsMem _ (by cases left <;> exact kpair0_delta_l ..)))
    (.conj (.neg (ri_valid_delta_l ..)) (.atom ..))
  have hc : φ.FreeClosed := by cases left <;> simp -implicitDefEqProofs [φ,dj_axis_m,Definitional.Formula.FreeClosed]
  apply t.bounded_l Z src.1 dst.1 hd hc (D := Dj_axis_d left)
    (fun ρ => dj_axis_sat_l Z.1 left ρ .newest (.bound 1))
  · exact fun p x px => (dj_axis_read_l (t.base_l Z).trans (src.1.bound_l px).1).mp (src.2 p x px)
  · intro p x pu _ hit
    obtain_dep ⟨y,_,py⟩ := dst.1.2.1 p pu
    have coord := (dj_axis_read_l t.iso.transitive pu).mpr hit
    exact (dst.2 _ _ py).unique_l coord ▸ py

end Dj_collapse_m
end YesMetaZFC.SetTheory.InnerModel
