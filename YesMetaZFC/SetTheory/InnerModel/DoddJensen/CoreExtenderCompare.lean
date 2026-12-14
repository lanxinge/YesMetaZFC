import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderTerms

/-! # 不同载体上的代表按同一关系表比较

把两个载体放进 K 内同一传递集即可比较。等号和隶属关系的判据都
不含支撑的上界，可直接用于不同长度之间的过渡。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

namespace Dj_long_d
variable (s : Dj_long_d k ω κ X θ Y j δ)
include s

theoremₛ expand_l {B H R L} (a : Dj_board_d k ω κ j δ A G T F)
    (b : Dj_board_d k ω κ j δ B H R L) (sub : M.MemberSubset A B)
    (fg : M.mem f G) (fx : Dj_realize_d F f ξ x) :
    M.mem f H ∧ Dj_realize_d L f ξ x := by
  have p := (s.read_l C hw a).1
  have q := (s.read_l C hw b).1
  obtain_dep ⟨ca,ta,ka,sp,_⟩ := a
  have hp := b.2.2.2.1
  obtain_dep ⟨z,tag,zx⟩ := fx
  exact ⟨(hp f).mpr (((sp f).mp fg).imp_left fun fn => fn.mono_target_l sub),
    z,tag,s.coherent_l C hw ca ka sub sp hp q ta p z x zx⟩

variable (fx : Dj_eval_d k ω κ j δ f ξ x) (gy : Dj_eval_d k ω κ j δ g η y)
include fx gy

theoremₛ compare_l :
    (x = y ↔ Dj_two_d κ j ξ η (Dj_apply_d f g Eq)) ∧
    (M.mem x y ↔ Dj_two_d κ j ξ η (Dj_apply_d f g M.mem)) := by
  obtain_dep ⟨A,G,T,F,a,fg,xd,v⟩ := fx
  obtain_dep ⟨B,H,R,L,b,gh,yd,w⟩ := gy
  let d : D.Domain := ⟨A,a.1⟩
  let u : D.Domain := ⟨B,b.1⟩
  obtainₛ P, pair := ⟪{d,u}⟫ via l
  obtain_dep ⟨E,Q,m,⟨ce,te,ke,S,p,hp,raw,_⟩,pe⟩ := (s.diagram_l C hw s.wf).cover P.property
  have c : Dj_board_d k ω κ j δ E S Q p := ⟨ce,te,ke,hp,raw⟩
  obtain ⟨fs,fv⟩ := s.expand_l C hw a c (te A (te P.val pe A ((pair d).mpr (.inl rfl)))) fg v
  obtain ⟨gs,gw⟩ := s.expand_l C hw b c (te B (te P.val pe B ((pair u).mpr (.inr rfl)))) gh w
  let t : Dj_term_m S δ := ⟨f,ξ,fs,xd⟩
  let r : Dj_term_m S δ := ⟨g,η,gs,yd⟩
  have real := (s.read_l C hw c).1
  exact ⟨real.eq_l Z (x := t) (y := r) fv gw,real.member_l Z (x := t) (y := r) fv gw⟩

omit gy in
theoremₛ unique_l (other : Dj_eval_d k ω κ j δ f ξ y) : x = y :=
  (s.compare_l C hw fx other).1.mpr ((s.compare_l C hw fx fx).1.mp rfl)

omit gy in
theoremₛ in_board_l (a : Dj_board_d k ω κ j δ A G T F) (fg) : Dj_realize_d F f ξ x := by
  obtain_dep ⟨_,_,_,_,_,_,xd,_⟩ := show Dj_eval_d k ω κ j δ f ξ x from fx
  obtain_dep ⟨u,_,fu⟩ := (s.read_l C hw a).1.value_l Z ⟨f,ξ,fg,xd⟩
  exact (s.unique_l C hw fx (y := u) ⟨A,G,T,F,a,fg,xd,fu⟩).symm ▸ fu

omit fx gy in
theoremₛ switch_l {α} (fx' : Dj_eval_d k ω κ j α f ξ x)
    (xd : M.mem ξ δ) : ∃ y, Dj_eval_d k ω κ j δ f ξ y := by
  obtain_dep ⟨A,G,T,F,a,fg,_,_⟩ := fx'
  obtain_dep ⟨H,R,L,b⟩ := s.board_l C hw a.1 a.2.1 a.2.2.1
  have fh := (b.2.2.2.1 f).mpr ((a.2.2.2.1 f).mp fg)
  obtain_dep ⟨y,_,fy⟩ := (s.read_l C hw b).1.value_l Z ⟨f,ξ,fh,xd⟩
  exact ⟨y,A,H,R,L,b,fh,xd,fy⟩

end Dj_long_d

variable {p : M.Models KP} in
omit hw in
theoremₛ Dj_eval_d.index_l (v : Dj_eval_d p ω κ j δ f ξ x) : M.mem ξ δ := by
  obtain_dep ⟨_,_,_,_,_,_,hit,_⟩ := v
  exact hit

end YesMetaZFC.SetTheory.InnerModel
