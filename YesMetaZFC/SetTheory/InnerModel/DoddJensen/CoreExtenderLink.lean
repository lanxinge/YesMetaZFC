import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCompare

/-! # 支撑初段之间的自然映射

过渡只保留同一个代表与坐标。常值项的相容性保证过渡共尾，
同一组代表数次换支撑的结果与直接换支撑一致。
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
variable (s : Dj_long_d k ω κ X θ Y j α) (t : Dj_long_d k ω κ X θ Y j β)
  (sub : M.MemberSubset α β)
include s t sub

theoremₛ link_total_l (cx : Dj_core_d k ω x) :
    ∃ y, Dj_link_d k ω κ j α β x y := by
  obtain_dep ⟨f,ξ,v⟩ := s.represent_l C hw cx
  obtain_dep ⟨y,w⟩ := t.switch_l C hw v (sub _ v.index_l)
  exact ⟨y,f,ξ,v,w⟩

variable (xy : Dj_link_d k ω κ j α β x y)
include xy

omit sub in
theoremₛ link_ends_l : Dj_core_d k ω x ∧ Dj_core_d k ω y := by
  obtain_dep ⟨_,_,v,w⟩ := xy
  exact ⟨s.output_l C hw v,t.output_l C hw w⟩

theoremₛ link_eval_l (v : Dj_eval_d k ω κ j α f ξ x) : Dj_eval_d k ω κ j β f ξ y := by
  obtain_dep ⟨g,η,p,q⟩ := xy
  obtain_dep ⟨z,w⟩ := t.switch_l C hw v (sub _ v.index_l)
  have eq := (t.compare_l C hw w q).1.mpr ((s.compare_l C hw v p).1.mp rfl)
  exact eq ▸ w

omit sub in
theoremₛ link_eq_l {a b} (ab : Dj_link_d k ω κ j α β a b) : x = a ↔ y = b := by
  obtain_dep ⟨_,_,fx,fy⟩ := xy
  obtain_dep ⟨_,_,ga,gb⟩ := ab
  exact (s.compare_l C hw fx ga).1.trans (t.compare_l C hw fy gb).1.symm

omit sub in
theoremₛ link_mem_l {a b} (ab) : M.mem x a ↔ M.mem y b := by
  obtain_dep ⟨_,_,fx,fy⟩ := xy
  obtain_dep ⟨_,_,ga,gb⟩ := ab
  exact (s.compare_l C hw fx ga).2.trans (t.compare_l C hw fy gb).2.symm

omit sub in
theoremₛ link_unique_l (xz : Dj_link_d k ω κ j α β x z) : y = z :=
  (s.link_eq_l C hw t xy xz).mp rfl

omit s sub in
theoremₛ link_comp_l (r : Dj_long_d k ω κ X θ Y j γ) (bg : M.MemberSubset β γ)
    (yz : Dj_link_d k ω κ j β γ y z) : Dj_link_d k ω κ j α γ x z := by
  obtain_dep ⟨f,ξ,v,w⟩ := xy
  exact ⟨f,ξ,v,t.link_eval_l C hw r bg yz w⟩

omit s xy in
theoremₛ link_jump_l (a : Dj_jump_d (Dj_long_piece_d k ω κ j α) x y)
    (b : Dj_jump_d (Dj_long_piece_d k ω κ j β) x z) : Dj_link_d k ω κ j α β y z := by
  obtain_dep ⟨A,T,m,⟨ca,ta,ka,G,F,sp,raw,main⟩,xm⟩ := a
  obtain_dep ⟨xa,f,fg,con,ξ,ha,val⟩ := (main.2 x y).mp xm
  have v : Dj_eval_d k ω κ j α f ξ y := ⟨A,G,T,F,⟨ca,ta,ka,sp,raw⟩,fg,ha,val⟩
  obtain_dep ⟨B,n,p⟩ := t.collapse_l C hw t.wf ca ta ka
  have p' := p
  obtain_dep ⟨_,_,_,H,L,hp,rl,mn⟩ := p
  have fh := (hp f).mpr ((sp f).mp fg)
  obtain_dep ⟨w,_,xw⟩ := mn.1.2.1 x xa
  have eq := (t.diagram_l C hw t.wf).unique_l C hw (x := x) (y := w) ⟨A,B,n,p',xw⟩ b
  have real := t.real_l C hw ca ta ka hp rl
  exact ⟨f,ξ,v,A,H,B,L,⟨ca,ta,ka,hp,rl⟩,fh,sub ξ ha,
    real.const_at_l Z mn (sub ξ ha) fh con (eq ▸ xw)⟩

end Dj_long_d

end YesMetaZFC.SetTheory.InnerModel
