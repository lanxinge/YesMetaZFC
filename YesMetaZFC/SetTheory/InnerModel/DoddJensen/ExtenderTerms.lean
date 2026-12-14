import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMatrix

/-! # 双坐标关系的合成与等价代表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ Λ ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 每个项只使用一枚坐标，项对和项组三者都可投影到共同坐标。 -/
structure Dj_term_m (G δ : M.Domain) where
  fn : M.Domain
  pt : M.Domain
  member : M.mem fn G
  index : M.mem pt δ

def Dj_term_m.test (t u : Dj_term_m G δ) (κ j : M.Domain) (P : M.Domain → M.Domain → Prop) :=
  Dj_two_d κ j t.pt u.pt (Dj_apply_d t.fn u.fn P)

/-- δ 可以只是全部坐标 θ 的一个初段。要求其中任意二点有共同的投影源。 -/
def Dj_directed_d (κ δ j : M.Domain) : Prop :=
  ∀ ⦃ξ η⦄, M.mem ξ δ → M.mem η δ →
    ∃ ζ p q, M.mem ζ δ ∧ Dj_proj_d κ j ζ ξ p ∧ Dj_proj_d κ j ζ η q

structure Dj_ext_d (k : M.Models KP) (κ X θ δ Y j A G : M.Domain) : Prop extends
    Dj_frame_d k κ X θ Y j where
  sub : M.MemberSubset δ θ
  ne : ∃ ξ, M.mem ξ δ
  joint : Dj_directed_d κ δ j
  functions : ∀ f, M.mem f G → Fn0_d κ A f
  equal : ∀ f g, M.mem f G → M.mem g G → Dj_matrix_in_d κ X (Dj_apply_d f g Eq)
  member : ∀ f g, M.mem f G → M.mem g G → Dj_matrix_in_d κ X (Dj_apply_d f g M.mem)

theoremₛ Dj_stock_d.extender_l {Q T} {P : M.Domain → Prop} (base : Dj_frame_d k κ X θ Y j)
    (sub : M.MemberSubset δ θ) (ne : ∃ ξ, M.mem ξ δ) (joint : Dj_directed_d κ δ j)
    (sq : M.IsCartesianProduct I Q κ κ) (cq : P Q)
    (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (pool : Dj_stock_d κ A G P) (ct : P T) (at' : M.MemberSubset A T) :
    Dj_ext_d k κ X θ δ Y j A G := by
  have mat {f g} (fg : M.mem f G) (gg : M.mem g G) (φ : Delta0BinarySchema 0) :=
    pool.matrix_l Z sq cq full ct at' fg gg φ ⟨Fin.elim0, fun _ => κ⟩ (fun i => i.elim0)
  refine ⟨base,sub,ne,joint,fun f hf => ((pool.read f).mp hf).1,?_,?_⟩
  · let φ : Delta0BinarySchema 0 := {
      code := closedₛ Formula.extensionalEq (.bound 1) .newest
      delta0 := deltaₛ .atom .. }
    have eq : φ.denote (ℳ := M) ⟨Fin.elim0, fun _ => κ⟩ = Eq :=
      funext fun x => funext fun y => propext (readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    intro f g fg gg
    exact eq ▸ mat fg gg φ
  · let φ : Delta0BinarySchema 0 := { code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem .. }
    have eq : φ.denote (ℳ := M) ⟨Fin.elim0, fun _ => κ⟩ = M.mem :=
      funext fun x => funext fun y => propext (readₛ Formula.satisfies_mem_iff ..)
    intro f g fg gg
    exact eq ▸ mat fg gg φ

namespace Dj_ext_d
variable (s : Dj_ext_d k κ X θ δ Y j A G)
include s

theoremₛ three_l (x y z : Dj_term_m G δ) :
    ∃ ξ p q r, M.mem ξ δ ∧ Dj_proj_d κ j ξ x.pt p ∧ Dj_proj_d κ j ξ y.pt q ∧ Dj_proj_d κ j ξ z.pt r := by
  obtain_dep ⟨η, a, b, hd, xa, yb⟩ := s.joint x.index y.index
  obtain_dep ⟨ξ, u, r, xd, hu, zr⟩ := s.joint hd z.index
  obtain_dep ⟨p, xp, _⟩ := s.comp_l Z hu xa
  obtain_dep ⟨q, yq, _⟩ := s.comp_l Z hu yb
  exact ⟨ξ, p, q, r, xd, xp, yq, zr⟩

variable {x y z : Dj_term_m G δ} {P Q R : M.Domain → M.Domain → Prop}

theoremₛ compose_l (xy : x.test y κ j P) (yz : y.test z κ j Q)
    (mat : Dj_matrix_in_d κ X (Dj_apply_d x.fn z.fn R))
    (step : ∀ a b c, P a b → Q b c → R a c) : x.test z κ j R := by
  obtain_dep ⟨ξ, p, q, r, xd, xp, yq, zr⟩ := s.three_l Z x y z
  apply (s.test_l Z (s.sub _ xd) xp zr mat).mpr
  refine (s.inter_l Z (s.pull_two_l Z (s.sub _ xd) xp yq xy) (s.pull_two_l Z (s.sub _ xd) yq zr yz)).mono_l ?_
  rintro t ⟨⟨i, u, ti, tu, a, b, ia, ub, ab⟩, ⟨v, l, tv, tl, d, c, vd, lc, dc⟩⟩ i' l' ti' tl'
  have eq := (fn0_function_l k yq.1).1.2 t u v tu tv
  have bd := (fn0_function_l k (s.functions _ y.member)).1.2 v b d (eq ▸ ub) vd
  have ii := (fn0_function_l k xp.1).1.2 t i i' ti ti'
  have ll := (fn0_function_l k zr.1).1.2 t l l' tl tl'
  exact ⟨a, c, ii ▸ ia, ll ▸ lc, step a d c (bd ▸ ab) dc⟩

theoremₛ symm_l (xy : x.test y κ j Eq) : y.test x κ j Eq := by
  obtain_dep ⟨ξ, p, q, xd, xp, yq⟩ := s.joint x.index y.index
  apply (s.test_l Z (s.sub _ xd) yq xp (s.equal _ _ y.member x.member)).mpr
  refine ((s.test_l Z (s.sub _ xd) xp yq (s.equal _ _ x.member y.member)).mp xy).mono_l ?_
  intro t ht v u tv tu
  obtain_dep ⟨a, b, ua, vb, eq⟩ := ht u v tu tv
  exact ⟨b, a, vb, ua, eq.symm⟩

theoremₛ refl_l (x : Dj_term_m G δ) : x.test x κ j Eq := by
  obtain_dep ⟨p, xp, _⟩ := s.identity_l Z (s.sub _ x.index)
  apply (s.test_l Z (s.sub _ x.index) xp xp (s.equal _ _ x.member x.member)).mpr
  refine (s.principal_l Z (s.sub _ x.index)).mono_l ?_
  intro t _ u v tu tv
  obtain_dep ⟨a, _, ua⟩ := (s.functions _ x.member).2.1 u (xp.1.bound_l tu).2
  exact ⟨a, a, ua, (fn0_function_l k xp.1).1.2 t u v tu tv ▸ ua, rfl⟩

end Dj_ext_d

end YesMetaZFC.SetTheory.InnerModel
