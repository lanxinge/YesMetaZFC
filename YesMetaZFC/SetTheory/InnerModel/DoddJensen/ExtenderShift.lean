import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftLayer

/-! # 把底层的移位提升到扩大代表族所得的坍塌
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F g p R : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal


variable (e : Extensional M) in
/-- 只移动坐标，代表函数本身保持不变。 -/
set_predicate Dj_coordinate_d / dj_coordinate_m (δ G F g x y) in M using e :=
  ⟪∃ a ∈ G, ∃ ξ ∈ δ, ∃ η ∈ δ, rd_entry0_sat_l(ξ,η,g) ∧
    Dj_realize_d(F,a,ξ,x) ∧ Dj_realize_d(F,a,η,y)⟫

variable (e : Extensional M) in
set_predicate Dj_shift_graph_d / dj_shift_graph_m (δ G T F g p) in M using e :=
  ⟪Fn0_d(T,T,p) ∧ ∀ x y, rd_entry0_sat_l(x,y,p) ↔ Dj_coordinate_d(δ,G,F,g,x,y)⟫

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  (m : Dj_base_d k δ Y V δ Y V g) (fix : ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g)
include s m fix

theoremₛ lift_l : ∃ p, Dj_shift_graph_d δ G T F g p := by
  have fn := (m.inject_l Z).1
  obtainₛ p, fp, read := ⟪x ∈ T ↦ y ∈ T | Dj_coordinate_d(δ,G,F,g,x,y)⟫ using I
  case total =>
    intro x xt
    obtain_dep ⟨r,rx⟩ := s.onto_l Z xt
    obtain_dep ⟨η,_,xy⟩ := fn.2.2 r.pt (m.trans δ (fn.input_mem_of_pairMember m.move) _ r.index)
    have yd := (m.mem_iff_l Z xy m.move).mp r.index
    obtain_dep ⟨y,_,ry⟩ := s.value_l Z ⟨r.fn,η,r.member,yd⟩
    exact ⟨y,r.fn,r.member,r.pt,r.index,η,yd,xy,rx,ry⟩
  case unique =>
    rintro x _ y z ⟨a,ag,ξ,xd,η,yd,xy,ax,ay⟩ ⟨b,bg,ρ,rd,σ,sd,rs,bx,bz⟩
    have eq := (s.eq_l Z (x := ⟨a,ξ,ag,xd⟩) (y := ⟨b,ρ,bg,rd⟩) ax bx).mp rfl
    obtain_dep ⟨P,Q,pq,hit,test⟩ := eq
    obtain_dep ⟨_,_,_,_,src,dst,h⟩ := m.graph
    exact (s.eq_l Z (x := ⟨a,η,ag,yd⟩) (y := ⟨b,σ,bg,sd⟩) ay bz).mpr
      ⟨P,Q,pq,(h.entry_l k src dst m.trans m.trans xy rs (fix P Q pq)).mp hit,test⟩
  case bound =>
    rintro _ _ _ ⟨a,ag,_,_,η,yd,_,_,ay⟩
    exact s.bound_l Z (x := ⟨a,η,ag,yd⟩) ay
  refine ⟨p,fn0_of_function_l k fp,fun x y => (read x y).trans ⟨And.right, fun v => ⟨?_,v⟩⟩⟩
  obtain_dep ⟨a,ag,ξ,xd,_,_,_,ax,_⟩ := v
  exact s.bound_l Z (x := ⟨a,ξ,ag,xd⟩) ax

omit fix in
theoremₛ coordinate_l (lift : Dj_shift_graph_d δ G T F g p)
    {ξ η a x y} (xd : M.mem ξ δ) (xy : Rd_entry_d ξ η g) (ag : M.mem a G)
    (ax : Dj_realize_d F a ξ x) (val : Rd_entry_d x y p) : Dj_realize_d F a η y := by
  have yd := (m.mem_iff_l Z xy m.move).mp xd
  obtain_dep ⟨z,_,az⟩ := s.value_l Z ⟨a,η,ag,yd⟩
  have xz := (lift.2 x z).mpr ⟨a,ag,ξ,xd,η,yd,xy,ax,az⟩
  exact (fn0_function_l k lift.1).1.2 x z y xz val ▸ az

/-- 两次 Łoś 判定可在同一原像点上读取，因为移位固定首箭头的整个像。 -/
theoremₛ lift_delta_l (choice : Dj_choice_d κ X G) (lift) {n} {φ : Formula 1 n}
    (dp : φ.IsDelta0) (cp : φ.FreeClosed) (ρ σ : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  obtain_dep ⟨ξ,xd,h,hg,row⟩ := s.common_l Z ρ.bound (fun i => (lift.1.bound_l (par i)).1)
  obtain_dep ⟨η,_,xy⟩ := (m.inject_l Z).1.2.2 ξ
    (m.trans δ ((m.inject_l Z).1.input_mem_of_pairMember m.move) ξ xd)
  have yd := (m.mem_iff_l Z xy m.move).mp xd
  have los := s.los_l Z choice dp cp
  have second := los η yd h hg σ (fun i => s.coordinate_l Z m lift xd xy (hg i) (row i) (par i))
  have old := s.inter_l Z (s.principal_l Z xd) (los ξ xd h hg ρ row)
  obtain_dep ⟨B,C,bc,xb,first⟩ := old
  obtain_dep ⟨u,⟨uk,left⟩,right⟩ := s.realize_l Z (show Dj_at_seed_d j η _ from
    ⟨B,C,bc,(m.mem_iff_l Z xy (fix B C bc)).mp xb,first⟩) second
  obtain_dep ⟨e,ev⟩ := Classical.axiomOfChoice fun i => (s.functions _ (hg i)).2.1 u uk
  have val i := (ev i).2
  exact (left e val).symm.trans (right e val)

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
