import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveInvariant

/-! # 在代表函数上施行移位

只移动函数，保留低定义域和目标坐标。不同定义域上的相等表由纯有界式
判定，所以同一商点的不同代表在移位后仍代表同一点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {η W Ξ T g R L a N j v δ f u x y F B b : M.Domain}

structure Dj_shift_base_d (k : M.Models KP) (η W Ξ T g : M.Domain) : Prop extends
    Ra_delta_map_d k T T g where
  low : ∀ i, M.mem i η → Rd_entry_d i i g
  carrier : Rd_entry_d W W g
  sub : M.MemberSubset W T
  stock : M.MemberSubset Ξ T
  image : ∀ ⦃v f u⦄, M.mem v η → M.mem f Ξ → Fn0_d v W f → Rd_entry_d f u g → M.mem u Ξ

variable (e : Extensional M) in
set_predicate Dj_on_reps_d / dj_on_reps_m (η W Ξ j F B g x y) in M using e :=
  ⟪∃ v ∈ η, ∃ δ, rd_entry0_sat_l(v,δ,j) ∧ ∃ ξ ∈ δ, ∃ f ∈ Ξ, ∃ u ∈ Ξ,
    Fn0_d(v,W,f) ∧ Fn0_d(v,W,u) ∧ rd_entry0_sat_l(f,u,g) ∧
      Dj_output_d(F,B,f,ξ,x) ∧ Dj_output_d(F,B,u,ξ,y)⟫

variable (e : Extensional M) in
set_predicate Dj_shift_quot_d / dj_shift_quot_m (η W Ξ j F B U g b) in M using e :=
  ⟪Fn0_d(U,U,b) ∧ ∀ x y, rd_entry0_sat_l(x,y,b) ↔ Dj_on_reps_d(η,W,Ξ,j,F,B,g,x,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η W Ξ j

theoremₛ Dj_collapse_m.output_eq_l (t : Dj_collapse_m k R η L a W N j Ξ)
    {p q : Rep} (px : Dj_output_d t.F t.B p.fn p.pt x) (qy : Dj_output_d t.F t.B q.fn q.pt y) :
    x = y ↔ p.test q Eq := by
  obtain_dep ⟨c,pc,cx⟩ := px
  obtain_dep ⟨d,qd,dy⟩ := qy
  rw [← t.quotient.equal pc qd]
  constructor
  · rintro rfl
    exact t.iso.injective _ (t.iso.function.bound_l cx).1 _ (t.iso.function.bound_l dy).1
      _ (t.iso.function.bound_l cx).2 cx dy
  · rintro rfl
    exact (fn0_function_l k t.iso.function).1.2 _ _ _ cx dy

theoremₛ Dj_on_reps_d.pack_l {p q : Rep} (dom : p.dom = q.dom) (pt : p.pt = q.pt)
    (edge : Rd_entry_d p.fn q.fn g) (px : Dj_output_d F B p.fn p.pt x)
    (qy : Dj_output_d F B q.fn q.pt y) : Dj_on_reps_d η W Ξ j F B g x y :=
  ⟨p.dom,p.low,p.image,p.move,p.pt,p.index,p.fn,p.member,q.fn,q.member,p.graph,
    dom.symm ▸ q.graph,edge,px,pt.symm ▸ qy⟩

theoremₛ Dj_on_reps_d.unpack_l (h : Dj_on_reps_d η W Ξ j F B g x y) :
    ∃ p q : Rep, p.dom = q.dom ∧ p.pt = q.pt ∧ Rd_entry_d p.fn q.fn g ∧
      Dj_output_d F B p.fn p.pt x ∧ Dj_output_d F B q.fn q.pt y := by
  obtain_dep ⟨v,ve,δ,vd,ξ,xd,f,fa,u,ua,fn,un,fu,fx,uy⟩ := h
  exact ⟨⟨v,δ,f,ξ,ve,vd,xd,fa,fn⟩,⟨v,δ,u,ξ,ve,vd,xd,ua,un⟩,rfl,rfl,fu,fx,uy⟩

namespace Dj_shift_base_d
variable (e : Dj_shift_base_d k η W Ξ T g)
include e

theoremₛ fn_l (ve : M.mem v η) (fn : Fn0_d v W f) (fu : Rd_entry_d f u g) : Fn0_d v W u := by
  transferₛ from fn via e.delta using [e.low v ve,e.carrier,fu,fn0_delta_l] reading fn0_sat_l

theoremₛ row_l {i} (ie : M.mem i η) (fu : Rd_entry_d f u g)
    (xy : Rd_entry_d x y g) : Rd_entry_d i x f ↔ Rd_entry_d i y u := by
  transferₛ via e.delta using [e.low i ie,xy,fu,rd_entry0_delta_l] reading rd_entry0_sat_l

theoremₛ point_l {i} (ie : M.mem i η) (fn : Fn0_d v W f) (un : Fn0_d v W u)
    (fu : Rd_entry_d f u g) (ix : Rd_entry_d i x f) (iy : Rd_entry_d i y u) : Rd_entry_d x y g := by
  obtain_dep ⟨z,_,xz⟩ := e.inject.1.2.2 x (e.sub x (fn.bound_l ix).2)
  exact (fn0_function_l k un).1.2 i z y ((e.row_l Z ie fu xz).mp ix) iy ▸ xz

/-- 正向已经足以证明商上作用单值，反向的单射性随后由 Łoś 给出。 -/
theoremₛ test_l (oe : M.IsOrdinal η) {p q s t : Rep}
    (pt : p.pt = s.pt) (qt : q.pt = t.pt) (ps : Rd_entry_d p.fn s.fn g) (qt' : Rd_entry_d q.fn t.fn g)
    (hit : p.test q Eq) : s.test t Eq := by
  obtain_dep ⟨A,B,ab,edge,read⟩ := hit
  refine ⟨A,B,ab,pt ▸ qt ▸ edge,?_⟩
  intro i l il
  obtain_dep ⟨x,_,ix,lx,rfl⟩ := read il
  have ie := oe.transitive p.dom p.low i (p.graph.bound_l ix).1
  have le := oe.transitive q.dom q.low l (q.graph.bound_l lx).1
  obtain_dep ⟨y,_,xy⟩ := e.inject.1.2.2 x (e.sub x (p.graph.bound_l ix).2)
  exact ⟨y,y,(e.row_l Z ie ps xy).mp ix,(e.row_l Z le qt' xy).mp lx,rfl⟩

theoremₛ quotient_l (t : Dj_collapse_m k R η L a W N j Ξ) :
    ∃ b, Dj_shift_quot_d η W Ξ j t.F t.B t.U g b := by
  let U := t.U
  let F := t.F
  let B := t.B
  obtainₛ b,rel,read := ⟪x,y ∈ U | Dj_on_reps_d(η,W,Ξ,j,F,B,g,x,y)⟫ using I
  have graph x y : Rd_entry_d x y b ↔ Dj_on_reps_d η W Ξ j F B g x y := by
    refine (read x y).trans ⟨fun q => q.2.2,fun h => ?_⟩
    obtain_dep ⟨_,_,_,_,_,⟨_,_,cx⟩,⟨_,_,dy⟩⟩ := h.unpack_l
    exact ⟨(t.iso.function.bound_l cx).2,(t.iso.function.bound_l dy).2,h⟩
  refine ⟨b,⟨?_,?_,?_⟩,graph⟩
  · intro p pb
    obtain_dep ⟨x,y,tag⟩ := rel.1 p pb
    obtain ⟨xu,yu⟩ := rel.2 x y ⟨p,tag,pb⟩
    exact ⟨x,xu,y,yu,tag⟩
  · intro x xu
    obtain_dep ⟨s,f,fw,fx⟩ := t.onto_l Z xu
    obtain ⟨fn,fa⟩ := (s.win.pool f).mp fw
    obtain_dep ⟨u,_,fu⟩ := e.inject.1.2.2 f (e.stock f fa)
    have un := e.fn_l Z s.low fn fu
    have ua := e.image s.low fa fn fu
    obtain_dep ⟨y,yu,uy⟩ := t.total_l Z s ((s.win.pool u).mpr ⟨un,ua⟩)
    exact ⟨y,yu,(graph x y).mpr ⟨s.v,s.low,s.δ,s.win.move,s.ξ,s.coord,f,fa,u,ua,fn,un,fu,fx,uy⟩⟩
  · intro x _ y _ z _ xy xz
    obtain_dep ⟨p,s,_,ps,move,px,sy⟩ := ((graph x y).mp xy).unpack_l
    obtain_dep ⟨q,u,_,qu,move',qx,uz⟩ := ((graph x z).mp xz).unpack_l
    exact (t.output_eq_l Z (p := s) (q := u) sy uz).mpr (e.test_l Z t.family.limit.1 ps qu move move'
      ((t.output_eq_l Z (p := p) (q := q) px qx).mp rfl))

end Dj_shift_base_d
end YesMetaZFC.SetTheory.InnerModel
