import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderShift

/-! # 提升移位和支撑到新代表族
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F g p R H S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)


variable (e : Extensional M) in
set_predicate Dj_shift_param_d / dj_shift_param_m (δ G F S x p) in M using e :=
  ⟪∃ ξ ∈ δ, ∃ a ∈ G, rd_entry0_sat_l(ξ,p,S) ∧ Dj_realize_d(F,a,ξ,x)⟫

namespace Dj_extension_d
variable (sys : Fs_layer_d k ω δ Y H S)
  (root : ∀ ⦃i l f g⦄, Ot_shift_d I δ i l f → Rd_entry_d f g H →
    Dj_base_d k δ Y V δ Y V g ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g)
include s sys

theoremₛ support_l :
    ∃ R, ∀ x p, Rd_entry_d x p R ↔ Dj_shift_param_d δ G F S x p := by
  obtainₛ P, pow := ⟪𝒫(δ)⟫
  obtainₛ D, put := ⟪T ∪ P⟫
  obtainₛ R, _rr, read := ⟪x,p ∈ D | Dj_shift_param_d(δ,G,F,S,x,p)⟫ using I
  refine ⟨R, fun x p => (read x p).trans ⟨fun h => h.2.2,fun h => ?_⟩⟩
  obtain_dep ⟨ξ,xd,a,ag,xp,ax⟩ := h
  exact ⟨(put x).mpr (.inl (s.bound_l Z (x := ⟨a,ξ,ag,xd⟩) ax)),
    (put p).mpr (.inr ((pow p).mpr (sys.finite xp).2.2)),ξ,xd,a,ag,xp,ax⟩

theoremₛ support_action_l (code : ∀ x p, Rd_entry_d x p R ↔ Dj_shift_param_d δ G F S x p)
    {i l f} (sh : Ot_shift_d I δ i l f) (fg : Rd_entry_d f g H)
    (m : Dj_base_d k δ Y V δ Y V g) (lift : Dj_shift_graph_d δ G T F g p) :
    Fs_action_d k δ T R i l f p := by
  have act := sys.action sh fg
  refine ⟨sh,lift.1,?_,?_,?_⟩
  · intro x u y xu xy
    obtain_dep ⟨ξ,xd,a,ag,xp,ax⟩ := (code x u).mp xu
    obtain_dep ⟨η,_,e⟩ := act.map.2.1 ξ (sys.finite xp).1
    obtain_dep ⟨v,yq,q⟩ := act.push xp e
    exact ⟨v,(code y v).mpr ⟨η,(m.mem_iff_l Z e m.move).mp xd,a,ag,yq,
      s.coordinate_l Z m lift xd e ag ax xy⟩,q⟩
  · intro y v yv avoid
    obtain_dep ⟨η,yd,a,ag,yq,ay⟩ := (code y v).mp yv
    obtain_dep ⟨ξ,u,xp,e,q⟩ := act.pull yq avoid
    have xd := (m.mem_iff_l Z e m.move).mpr yd
    obtain_dep ⟨x,_,ax⟩ := s.value_l Z ⟨a,ξ,ag,xd⟩
    exact ⟨x,u,(code x u).mpr ⟨ξ,xd,a,ag,xp,ax⟩,(lift.2 x y).mpr ⟨a,ag,ξ,xd,η,yd,e,ax,ay⟩,q⟩
  · intro x u xu fixed
    obtain_dep ⟨ξ,xd,a,ag,xp,ax⟩ := (code x u).mp xu
    exact (lift.2 x x).mpr ⟨a,ag,ξ,xd,ξ,xd,act.fixed xp fixed,ax,ax⟩

include root

theoremₛ shift_layer_l (choice : Dj_choice_d κ X G) (cl : Rd_closed_d T) (dt : M.mem δ T)
    (coords : ∃ a, M.mem a G ∧ ∀ ξ, M.mem ξ δ → Dj_realize_d F a ξ ξ) :
    ∃ P R, Fs_layer_d k ω δ T P R := by
  obtain_dep ⟨R,code⟩ := s.support_l Z sys
  obtainₛ D, dd := ⟪δ ⟶ δ⟫ using I
  obtainₛ C, tc := ⟪T ⟶ T⟫ using I
  obtainₛ L, join := ⟪D ∪ C⟫
  obtainₛ P, _rp, read := ⟪f,p ∈ L | ∃ g, rd_entry0_sat_l(f,g,H) ∧ Dj_shift_graph_d(δ,G,T,F,g,p)⟫ using I
  have pull {f p} (fp : Rd_entry_d f p P) := ((read f p).mp fp).2.2
  have system : Fs_system_d k ω δ T P R := by
    constructor
    · intro x xt
      obtain_dep ⟨r,rx⟩ := s.onto_l Z xt
      obtain_dep ⟨u,ru⟩ := sys.total r.pt (sys.trans δ sys.index r.pt r.index)
      exact ⟨u,(code x u).mpr ⟨r.pt,r.index,r.fn,r.member,ru,rx⟩⟩
    · intro x u xu
      obtain_dep ⟨ξ,xd,a,ag,xp,ax⟩ := (code x u).mp xu
      exact ⟨s.bound_l Z (x := ⟨a,ξ,ag,xd⟩) ax,(sys.finite xp).2⟩
    · intro i l f sh
      obtain_dep ⟨g,fg⟩ := sys.realize sh
      obtain ⟨m,fix⟩ := root sh fg
      obtain_dep ⟨p,lift⟩ := s.lift_l Z m fix
      exact ⟨p,(read f p).mpr ⟨(join f).mpr (.inl ((dd f).mpr (sh.map_l I))),
        (join p).mpr (.inr ((tc p).mpr (fn0_function_l k lift.1))),g,fg,lift⟩⟩
    · intro _ _ _ _ sh fp
      obtain_dep ⟨_,fg,lift⟩ := pull fp
      exact s.support_action_l Z sys code sh fg (root sh fg).1 lift
  refine ⟨P,R,system,s.trans_l Z,?_,dt,?_,?_⟩
  · exact fun x y z xt yt pair => cl .opair x y x xt yt xt z (rd_opair_value_l Z.1 pair)
  · intro _ _ _ _ sh fp φ dp cp
    obtain_dep ⟨_,fg,lift⟩ := pull fp
    obtain ⟨m,fix⟩ := root sh fg
    exact s.lift_delta_l Z m fix choice lift dp cp
  · obtain_dep ⟨E,c,seed⟩ := sys.seeds
    obtain_dep ⟨a,ag,id⟩ := coords
    refine ⟨E, c, ?_⟩
    intro _ _ _ p sh fp x y xe ye xy
    obtain_dep ⟨_,fg,lift⟩ := pull fp
    have xd := c.1.1 x xe
    have yd := c.1.1 y ye
    exact (lift.2 x y).mpr ⟨a,ag,x,xd,y,yd,seed sh fg xe ye xy,id x xd,id y yd⟩

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
