import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderLink
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHOD

/-! # 过渡在 K 上的初等性及序数码的不动性

从较短扩张的一个实际坍塌中，取同一坐标表示全部有限参数。
原像和目标在相同坐标上使用相同的函数，故读出同一份有界真值。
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

theoremₛ link_delta_l {n} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed)
    (ρ σ : Env M n) (par : ∀ i, Dj_link_d k ω κ j α β (ρ.bound i) (σ.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  let a (i : Fin n) : D.Domain := ⟨ρ.bound i,(s.link_ends_l C hw t (par i)).1⟩
  obtain_dep ⟨B,all⟩ := kp_finite_cover_l l (List.ofFn a)
  obtain_dep ⟨A,T,m,⟨ca,ta,ka,G,F,sp,raw,_⟩,bt⟩ :=
    ((s.diagram_l C hw s.wf).equality_l C hw B.val).mpr B.property
  have b : Dj_board_d k ω κ j α A G T F := ⟨ca,ta,ka,sp,raw⟩
  obtain ⟨p,left⟩ := s.read_l C hw b
  obtain_dep ⟨ξ,xa,f,fg,old⟩ := p.common_l Z ρ.bound (fun i =>
    p.trans_l Z B.val bt _ (all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2)
  obtain_dep ⟨H,R,L,c⟩ := t.board_l C hw ca ta ka
  have eq := Z.1.eq_of_same_members H G fun g => (c.2.2.2.1 g).trans (sp g).symm
  subst H
  obtain ⟨q,right⟩ := t.read_l C hw c
  have new i := t.in_board_l C hw (s.link_eval_l C hw t sub (par i)
    (f := f i) (ξ := ξ) ⟨A,G,T,F,b,fg i,xa,old i⟩) c (fg i)
  have bot := p.los_l Z left dp cp ξ xa f fg ρ old
  have top := q.los_l Z right dp cp ξ (sub ξ xa) f fg σ new
  obtain_dep ⟨i,ik,lo,hi⟩ := p.realize_l Z (p.principal_l Z (s.part ξ xa)) (p.inter_l Z bot top)
  obtain_dep ⟨v,row⟩ := dj_point_coords_l (fun i => p.functions _ (fg i)) ik
  exact (lo v row).symm.trans (hi v row)

theoremₛ link_l :
    Gf_map_d (M := D) (N := D) (fun a b => Dj_link_d k ω κ j α β a.val b.val) := by
  constructor
  · intro a
    obtain_dep ⟨y,ay⟩ := s.link_total_l C hw t sub a.property
    exact ⟨⟨y,(s.link_ends_l C hw t ay).2⟩,ay⟩
  · intro b
    obtain_dep ⟨x,y,xy,by'⟩ := ((t.diagram_l C hw t.wf).self_l C hw).cofinal b
    obtain_dep ⟨z,xz⟩ := ((s.diagram_l C hw s.wf).self_l C hw).total x
    exact ⟨z,y,t.link_jump_l C hw sub xz xy,by'⟩
  · intro n φ dp cp ρ σ par
    have im := dj_core_inner_l Z ω
    exact (delta0_image_l e im.inj im.full dp ρ).trans
      ((s.link_delta_l C hw t sub dp cp (image_env_l (M := D) (N := M) e ρ)
        (image_env_l (M := D) (N := M) e σ) par).trans (delta0_image_l e im.inj im.full dp σ).symm)

/-- 在定义码上固定的过渡同时固定被定义的集合。 -/
theoremₛ link_code_l {q a : D.Domain} (code : Od_eval_d J q a)
    (fixed : Dj_link_d k ω κ j α β q.val q.val) :
    Dj_link_d k ω κ j α β a.val a.val := by
  have g := s.link_l C hw t sub
  obtain_dep ⟨b,ab⟩ := g.total a
  obtainₛ o,ho := ⟪ωₛ[D]⟫ via W
  let φ : Formula 1 2 := od_eval_m (𝒞 := kpair_convention_l) (.bound 1) .newest
  let ρ (x : D.Domain) : Env D 2 := ⟨Fin.cases x (fun _ => q),fun _ => x⟩
  have read x : Formula.satisfies (ρ x) φ ↔ Od_eval_d J q x := od_eval_sat_l J W.1 ..
  have law := g.elementary_l W ho φ (by simp -implicitDefEqProofs [φ]) (ρ a) (ρ b)
    (Fin.cases ab (fun _ => fixed))
  have eq := od_eval_unique_l J W ((read b).mp (law.mp ((read a).mpr code))) code
  exact eq ▸ ab

end Dj_long_d

end YesMetaZFC.SetTheory.InnerModel
