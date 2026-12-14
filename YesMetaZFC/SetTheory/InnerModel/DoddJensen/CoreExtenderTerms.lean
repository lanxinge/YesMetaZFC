import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDiagram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure

/-! # 良基扩张中的项及坐标限制

代表函数与坐标唯一确定坍塌值。定义保留任意足够大的传递载体，
便于将有限多组赋值搬到同一张图中。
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

variable (p : M.Models KP) in
set_predicate Dj_board_d / dj_board_m (ω κ j δ A G T F) in M using p, p.1, (kp_pair_l p) :=
  ⟪Dj_core_d(ω,A) ∧ Formula.satisfies_isTransitive_iff(A) ∧ κ ∈ A ∧
    Dj_reps_d(ω,κ,A,G) ∧ Dj_ext_raw_d(κ,δ,j,G,T,F)⟫

variable (p : M.Models KP) in
set_predicate Dj_eval_d / dj_eval_m (ω κ j δ f ξ x) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ A G T F, Dj_board_d(ω,κ,j,δ,A,G,T,F) ∧ f ∈ G ∧ ξ ∈ δ ∧ Dj_realize_d(F,f,ξ,x)⟫

variable (p : M.Models KP) in
set_predicate Dj_link_d / dj_link_m (ω κ j α β x y) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ f ξ, Dj_eval_d(ω,κ,j,α,f,ξ,x) ∧ Dj_eval_d(ω,κ,j,β,f,ξ,y)⟫

structure Dj_long_d (p : M.Models KP) (ω κ X θ Y j δ : M.Domain) : Prop extends
    Dj_support_d p ω κ X θ Y j δ where
  wf : Dj_long_wf_d p ω κ j δ

omit hw in
theoremₛ Dj_long_wf_d.restrict_l (wf : Dj_long_wf_d k ω κ j δ) (sub : M.MemberSubset α δ) :
    Dj_long_wf_d k ω κ j α := by
  intro A G B S ca ta ka sp prod read
  obtainₛ Q, sq := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, test := ⟪p,q ∈ Q | Dj_ext_edge_d(κ,j,p,q)⟫ using I
  have bq : M.MemberSubset B Q := by
    intro p pb
    obtain_dep ⟨f,fg,x,xa,tag⟩ := (prod p).mp pb
    exact (sq p).mpr ⟨f,fg,x,sub x xa,tag⟩
  intro T tb ne
  obtain_dep ⟨x,xt,least⟩ := wf ca ta ka sp sq test T (fun p pt => bq p (tb p pt)) ne
  exact ⟨x,xt,fun y yt yx => least y yt ((test y x).mpr
    ⟨bq y (tb y yt),bq x (tb x xt),((read y x).mp yx).2.2⟩)⟩

namespace Dj_long_d
variable (s : Dj_long_d k ω κ X θ Y j δ)
include s

omit hw in
theoremₛ restrict_l (sub : M.MemberSubset α δ) (ne : ∃ i, M.mem i α)
    (dir : Dj_directed_d κ α j) : Dj_long_d k ω κ X θ Y j α :=
  ⟨⟨s.toDj_region_map_d,fun i hi => s.part i (sub i hi),ne,dir⟩,s.wf.restrict_l C sub⟩

theoremₛ board_l (ca : Dj_core_d k ω A) (ta : M.TransitiveSet A) (ka : M.mem κ A) :
    ∃ G T F, Dj_board_d k ω κ j δ A G T F := by
  obtain_dep ⟨T,m,_,_,_,G,F,sp,raw,_⟩ := s.collapse_l C hw s.wf ca ta ka
  exact ⟨G,T,F,ca,ta,ka,sp,raw⟩

theoremₛ read_l (b : Dj_board_d k ω κ j δ A G T F) :
    Dj_real_d k κ X θ δ Y j A G T F ∧ Dj_choice_d κ X G := by
  obtain_dep ⟨ca,ta,ka,sp,raw⟩ := b
  exact ⟨s.real_l C hw ca ta ka sp raw,(s.stock_l C hw sp).choice_l C ca ta ka
    (fun _ cx sub => s.subsets (s.inject.1.input_mem_of_pairMember s.move) cx sub)⟩

theoremₛ output_l (fx : Dj_eval_d k ω κ j δ f ξ x) : Dj_core_d k ω x := by
  obtain_dep ⟨A,G,T,F,b,fg,xd,v⟩ := fx
  obtain_dep ⟨ca,ta,ka,sp,raw⟩ := b
  obtain_dep ⟨m,p⟩ := s.piece_l C hw ca ta ka sp raw
  have ct := (s.diagram_l C hw s.wf).target_l C hw p
  exact ct.transitive_l Z ((s.real_l C hw ca ta ka sp raw).bound_l Z (x := ⟨f,ξ,fg,xd⟩) v)

theoremₛ represent_l (cx : Dj_core_d k ω x) : ∃ f ξ, Dj_eval_d k ω κ j δ f ξ x := by
  obtain_dep ⟨A,T,m,⟨ca,ta,ka,G,F,sp,raw,_⟩,xt⟩ :=
    ((s.diagram_l C hw s.wf).equality_l C hw x).mpr cx
  obtain_dep ⟨r,rx⟩ := (s.real_l C hw ca ta ka sp raw).onto_l Z xt
  exact ⟨r.fn,r.pt,A,G,T,F,⟨ca,ta,ka,sp,raw⟩,r.member,r.index,rx⟩

end Dj_long_d

end YesMetaZFC.SetTheory.InnerModel
