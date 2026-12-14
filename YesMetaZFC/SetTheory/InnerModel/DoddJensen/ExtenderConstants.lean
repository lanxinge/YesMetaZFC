import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderLos

/-! # 常值代表给出的主嵌入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (e : Extensional M)

set_predicate Dj_cval_d / dj_cval_m (κ δ G F x y) in M using e :=
  ⟪∃ f ∈ G, rs_const_sat_l(κ,x,f) ∧ ∃ ξ ∈ δ, Dj_realize_d(F,f,ξ,y)⟫

set_predicate Dj_principal_d / dj_principal_m (κ δ A G T F m) in M using e :=
  ⟪Fn0_d(A,T,m) ∧ ∀ x y, rd_entry0_sat_l(x,y,m) ↔ x ∈ A ∧ Dj_cval_d(κ,δ,G,F,x,y)⟫
end

include Z in
theoremₛ Dj_stock_d.constant_l {P : M.Domain → Prop} {H x}
    (pool : Dj_stock_d κ A G P) (ch : P H) (ah : M.MemberSubset A H) (cx : P x) (xa : M.mem x A) :
    ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ Formula.extensionalEq (.bound 1) (.bound 2)
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have read i u : φ.denote ρ u i ↔ u = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  have xh := ah x xa
  obtain_dep ⟨g, cg, fn, sel⟩ := pool.select ch φ ρ
    (fun _ => cx) (fun i _ => ⟨x, xh, (read i x).mpr rfl⟩)
  have eq {i u} (iu : Rd_entry_d i u g) := (read i u).mp (sel i u iu)
  refine ⟨g, (pool.read g).mpr ⟨fn.retarget_l (fun _ _ iu => (eq iu).symm ▸ xa), cg⟩, fun i hi => ?_⟩
  obtain_dep ⟨u, _, iu⟩ := fn.2.1 i hi
  exact eq iu ▸ iu

namespace Dj_real_d
variable (s : Dj_real_d k κ X θ δ Y j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

theoremₛ constant_iff_l {a b u v} (au : Dj_cval_d κ δ G F a u)
    (bv : Dj_cval_d κ δ G F b v) : u = v ↔ a = b := by
  obtain_dep ⟨f, fg, ca, ξ, xd, fu⟩ := au
  obtain_dep ⟨g, gg, cb, η, yd, gv⟩ := bv
  let x : Dj_term_m G δ := ⟨f, ξ, fg, xd⟩
  let y : Dj_term_m G δ := ⟨g, η, gg, yd⟩
  obtain_dep ⟨ζ, p, q, zd, xp, yq⟩ := s.joint xd yd
  obtain_dep ⟨r, _, pr⟩ := s.reduce_l Z (x := x) s.project xp
  obtain_dep ⟨t, _, qt⟩ := s.reduce_l Z (x := y) s.project yq
  have test := s.truth_l Z (x := x) (y := y) zd xp yq (s.equal _ _ fg gg) pr qt
  obtain_dep ⟨i, ik, truth⟩ := s.realize_l Z (s.principal_l Z (s.sub _ zd)) test
  obtain_dep ⟨l, lk, il⟩ := xp.1.2.1 i ik
  obtain_dep ⟨m, mk, im⟩ := yq.1.2.1 i ik
  have ia := (pr.value_l xp.1 (s.functions _ fg) il).mpr (ca l lk)
  have ib := (qt.value_l yq.1 (s.functions _ gg) im).mpr (cb m mk)
  exact (s.eq_l Z (x := x) (y := y) fu gv).trans (truth a b ia ib).symm

theoremₛ principal_map_l (const : ∀ x, M.mem x A → ∃ f, M.mem f G ∧ Rs_const_d κ x f) :
    ∃ m, Dj_principal_d κ δ A G T F m := by
  obtain_dep ⟨ξ, xd⟩ := s.ne
  obtainₛ m, fn, spec := ⟪x ∈ A ↦ u ∈ T | Dj_cval_d(κ, δ, G, F, x, u)⟫ using I
  case total =>
    intro x xa
    obtain_dep ⟨f, fg, c⟩ := const x xa
    obtain_dep ⟨u, _, val⟩ := s.value_l Z ⟨f, ξ, fg, xd⟩
    exact ⟨u, ⟨f, fg, c, ξ, xd, val⟩⟩
  case unique => exact fun x _ u v a b => (s.constant_iff_l Z a b).mpr rfl
  case bound =>
    intro x u _ hu
    obtain_dep ⟨f, fg, _, η, yd, val⟩ := hu
    exact s.bound_l Z (x := ⟨f, η, fg, yd⟩) val
  exact ⟨m, fn0_of_function_l k fn, spec⟩

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
