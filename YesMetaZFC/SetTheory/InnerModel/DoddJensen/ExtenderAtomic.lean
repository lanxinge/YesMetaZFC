import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderChoice

/-! # 共同坐标上的原子真值与布尔运算
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 选一枚共同坐标。在命中集上，每个逐点赋值与坍塌后的赋值给出相同真值。 -/
def Dj_los_d (δ j G F : M.Domain) {n} (φ : Formula 1 n) : Prop :=
  ∀ ξ, M.mem ξ δ → ∀ (f : Fin n → M.Domain), (∀ r, M.mem (f r) G) → ∀ ρ : Env M n,
    (∀ r, Dj_realize_d F (f r) ξ (ρ.bound r)) →
    Dj_at_seed_d j ξ fun i => ∀ e : Fin n → M.Domain, (∀ r, Rd_entry_d i (e r) (f r)) →
      (Formula.satisfies (⟨e, fun _ => i⟩ : Env M n) φ ↔ Formula.satisfies ρ φ)

namespace Dj_los_d
variable {n} {φ ψ : Formula 1 n}

theoremₛ congr_l (h : Dj_los_d δ j G F φ)
    (eq : ∀ ρ : Env M n, Formula.satisfies ρ φ ↔ Formula.satisfies ρ ψ) : Dj_los_d δ j G F ψ := by
  intro ξ xd g hg ρ val
  exact (h ξ xd g hg ρ val).mono_l fun i hi e he =>
    (eq ⟨e, fun _ => i⟩).symm.trans ((hi e he).trans (eq ρ))

theoremₛ neg_l (h) : Dj_los_d δ j G F (.neg φ) := by
  intro ξ xd g hg ρ val
  refine (h ξ xd g hg ρ val).mono_l fun i hi e he => ?_
  rw [Formula.satisfies_neg_iff, Formula.satisfies_neg_iff, hi e he]

end Dj_los_d

/-- 固定坐标上的原子测试只用到比较表，先于商的良基坍塌成立。 -/
theoremₛ Dj_ext_d.simultaneous_l (s : Dj_ext_d k κ X θ δ Y j A G) {ξ : M.Domain} {x y : Dj_term_m G δ} {P : M.Domain → M.Domain → Prop}
    (xd : M.mem ξ δ) (xe : x.pt = ξ) (ye : y.pt = ξ)
    (mat : Dj_matrix_in_d κ X (Dj_apply_d x.fn y.fn P)) :
    Dj_at_seed_d j ξ (fun i => ∀ u v, Rd_entry_d i u x.fn → Rd_entry_d i v y.fn →
      (P u v ↔ x.test y κ j P)) := by
  obtain_dep ⟨p, id, same⟩ := s.identity_l Z (s.sub _ xd)
  have comp g (gg : M.mem g G) : Cp0_d κ κ A p g g := by
    have fg := s.functions g gg
    refine ⟨fg, fun i ik => ?_⟩
    obtain_dep ⟨v, va, iv⟩ := fg.2.1 i ik
    exact ⟨i, ik, v, va, same i ik, iv, iv⟩
  exact s.truth_l Z xd (xe.symm ▸ id) (ye.symm ▸ id) mat (comp _ x.member) (comp _ y.member)

namespace Dj_real_d
variable (s : Dj_real_d k κ X θ δ Y j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

theoremₛ mem_l (u v : Term n) (cu : u.freeSupport = []) (cv : v.freeSupport = []) :
    Dj_los_d δ j G F (.mem u v) := by
  cases u with
  | free => cases cu
  | bound a =>
    cases v with
    | free => cases cv
    | bound b =>
      intro ξ xd g hg ρ val
      let x : Dj_term_m G δ := ⟨g a, ξ, hg a, xd⟩
      let y : Dj_term_m G δ := ⟨g b, ξ, hg b, xd⟩
      have hit := s.simultaneous_l Z (x := x) (y := y) xd rfl rfl (s.member _ _ x.member y.member)
      refine hit.mono_l fun i hi e he => ?_
      rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff]
      exact (hi (e a) (e b) (he a) (he b)).trans
        (s.member_l Z (x := x) (y := y) (val a) (val b)).symm

theoremₛ equality_l (u v cu cv) :
    Dj_los_d δ j G F (Formula.extensionalEq u v) := by
  cases u with
  | free => cases cu
  | bound a =>
    cases v with
    | free => cases cv
    | bound b =>
      intro ξ xd g hg ρ val
      let x : Dj_term_m G δ := ⟨g a, ξ, hg a, xd⟩
      let y : Dj_term_m G δ := ⟨g b, ξ, hg b, xd⟩
      have hit := s.simultaneous_l Z (x := x) (y := y) xd rfl rfl (s.equal _ _ x.member y.member)
      refine hit.mono_l fun i hi e he => ?_
      rw [Formula.satisfies_extensionalEq_iff_eq Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
      exact (hi (e a) (e b) (he a) (he b)).trans
        (s.eq_l Z (x := x) (y := y) (val a) (val b)).symm

/-- 同时检验两个子式，再直接使用相应的真值运算。 -/
theoremₛ bool_l {χ} (op : Prop → Prop → Prop) (p : Dj_los_d δ j G F φ)
    (q : Dj_los_d δ j G F ψ) (law : ∀ ρ : Env M n,
      Formula.satisfies ρ χ ↔ op (Formula.satisfies ρ φ) (Formula.satisfies ρ ψ)) : Dj_los_d δ j G F χ := by
  intro ξ xd g hg ρ val
  refine (s.inter_l Z (p ξ xd g hg ρ val) (q ξ xd g hg ρ val)).mono_l fun i hi e he => ?_
  rw [law, law ρ, hi.1 e he, hi.2 e he]

theoremₛ and_l (p q) : Dj_los_d δ j G F (.conj φ ψ) :=
  s.bool_l Z And p q (fun _ => Formula.satisfies_conj_iff ..)

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
