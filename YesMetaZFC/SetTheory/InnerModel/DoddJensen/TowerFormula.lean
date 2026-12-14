import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerAdjoin

/-! # 标签满射下有界公式的统一解释
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Good" => Dj_rel_d k ω L δ j H
local_alias "Var" => Dj_expr_d k ω L δ j H
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Dj_tower_d k ω κ L U δ V j X Y H)
variable {D : M.Domain} (h : Dj_chart_m k ω L δ j H D)

def Dj_vary_d {l : M.Models KP} {ω L δ j H D : M.Domain} (h : Dj_chart_m l ω L δ j H D)
    {n} (v : M.Domain → Env M n) : Prop :=
  ∀ i, ∃ f, Dj_expr_d l ω L δ j H f ∧ ∀ x, (v x).bound i = h.π (f x)

section
variable {h}
variable {n : Nat} {v : M.Domain → Env M n}

theoremₛ Dj_vary_d.term_l (p : Dj_vary_d h v) {r : Term n} (hr : r.freeSupport = []) :
    ∃ f, Var f ∧ ∀ x, r.eval (v x) = h.π (f x) := by
  cases r with
  | free => cases hr
  | bound i => exact p i

include t

theoremₛ Dj_vary_d.push_l (p) (a : Var f) (b : Var g) :
    Dj_vary_d h (fun x => (v (f x)).push (h.π (g x))) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨g, b, fun _ => rfl⟩
  | succ i =>
    obtain_dep ⟨q, hq, eq⟩ := p i
    exact ⟨_, hq.comp_l Z t a, fun x => by simpa only [Env.push, fin_cases_succ] using eq (f x)⟩

end

namespace Dj_chart_m
variable {n : Nat} {v : M.Domain → Env M n}
include t h

theoremₛ incl_l : Good (fun x y => M.MemberSubset (h.π x) (h.π y)) := by
  have m := h.member.flip_l Z t
  refine ((m.comp_l Z t ((m.neg_l Z t).flip_l Z t)).neg_l Z t).congr_l Z ?_
  intro x xl y _
  constructor
  · intro no u ux
    obtain_dep ⟨z, zl, rfl⟩ := h.onto u (h.tr _ (h.into_l Z xl) u ux)
    exact Classical.byContradiction fun miss => no ⟨z, zl, ux, miss⟩
  · rintro sub ⟨z, _, zx, zy⟩
    exact zy (sub _ zx)

/-- 量词在真实的集合上取值，反向用传递性和满射为见证选一个标签。
赋值可逐坐标任意代入，并允许多个坐标读同一标签。 -/
theoremₛ delta_l {φ} (d : φ.IsDelta0) (c : φ.FreeClosed) (p : Dj_vary_d h v) :
    Good (fun x _ => Formula.satisfies (v x) φ) := by
  induction d with
  | falsum => exact ((t.truth_l Z).neg_l Z t).congr_l Z fun _ _ _ _ => by simp only [Formula.satisfies_falsum_iff, not_true]
  | truth => exact (t.truth_l Z).congr_l Z fun _ _ _ _ => (Formula.satisfies_truth_iff _).symm
  | mem u w =>
    obtain_dep ⟨f, a, e⟩ := p.term_l Z c.1
    obtain_dep ⟨g, b, e'⟩ := p.term_l Z c.2
    exact (h.member.subst_l Z t a b).congr_l Z fun x _ _ _ => by rw [Formula.satisfies_mem_iff, e x, e' x]
  | atom r _ args =>
    cases r with
    | extensionalEq =>
      obtain_dep ⟨f, a, e⟩ := p.term_l Z (c 0)
      obtain_dep ⟨g, b, e'⟩ := p.term_l Z (c 1)
      exact ((h.equal_l Z t).subst_l Z t a b).congr_l Z fun x _ _ _ => by
        rw [Formula.satisfies_atom_extensionalEq_iff, e x, e' x]
        exact ⟨fun eq => eq ▸ fun _ => Iff.rfl, Z.1.eq_of_same_members _ _⟩
    | subset =>
      obtain_dep ⟨f, a, e⟩ := p.term_l Z (c 0)
      obtain_dep ⟨g, b, e'⟩ := p.term_l Z (c 1)
      exact ((h.incl_l Z t).subst_l Z t a b).congr_l Z fun x _ _ _ => by
        rw [Formula.satisfies_atom_subset_iff, e x, e' x]
        exact Iff.rfl
  | neg _ ih => exact ((ih c p).neg_l Z t).congr_l Z fun _ _ _ _ => (Formula.satisfies_neg_iff ..).symm
  | conj _ _ l r =>
    exact ((l c.1 p).and_l Z t (r c.2 p)).congr_l Z fun _ _ _ _ => (Formula.satisfies_conj_iff ..).symm
  | disj _ _ l r =>
    exact ((l c.1 p).or_l Z t (r c.2 p)).congr_l Z fun _ _ _ _ => (Formula.satisfies_disj_iff ..).symm
  | imp _ _ l r =>
    exact ((l c.1 p).imp_l Z t (r c.2 p)).congr_l Z fun _ _ _ _ => (Formula.satisfies_imp_iff ..).symm
  | iff _ _ l r =>
    exact ((l c.1 p).iff_l Z t (r c.2 p)).congr_l Z fun _ _ _ _ => (Formula.satisfies_iff_iff ..).symm
  | existsMem r d ih =>
    obtain ⟨hr, hc⟩ := (Formula.existsMem_freeClosed ..).mp c
    obtain_dep ⟨q, hq, eq⟩ := p.term_l Z hr
    rename_i n ψ
    have body := t.bind_l Z (fun x y => M.mem (h.π y) (h.π (q x)) ∧
        Formula.satisfies ((v x).push (h.π y)) ψ) (fun _ _ a b =>
      (h.member.subst_l Z t b (hq.comp_l Z t a)).and_l Z t (ih hc (p.push_l Z t a b)))
    refine (body.ex_l Z t).congr_l Z ?_
    intro x xl _ _
    rw [Formula.satisfies_existsMem_iff, eq x]
    exact ⟨fun ⟨y, _, m, val⟩ => ⟨_, m, val⟩, fun ⟨u, um, val⟩ => by
      obtain_dep ⟨y, yl, rfl⟩ := h.onto u (h.tr _ (h.into_l Z (hq.into x xl)) u um)
      exact ⟨y, yl, um, val⟩⟩
  | forallMem r d ih =>
    obtain ⟨hr, hc⟩ := (Formula.forallMem_freeClosed ..).mp c
    obtain_dep ⟨q, hq, eq⟩ := p.term_l Z hr
    rename_i n ψ
    have body := t.bind_l Z (fun x y => M.mem (h.π y) (h.π (q x)) →
        Formula.satisfies ((v x).push (h.π y)) ψ) (fun _ _ a b =>
      (h.member.subst_l Z t b (hq.comp_l Z t a)).imp_l Z t (ih hc (p.push_l Z t a b)))
    refine (body.all_l Z t).congr_l Z ?_
    intro x xl _ _
    rw [Formula.satisfies_forallMem_iff, eq x]
    exact ⟨fun all u um => by
      obtain_dep ⟨y, yl, rfl⟩ := h.onto u (h.tr _ (h.into_l Z (hq.into x xl)) u um)
      exact all y yl um, fun all y _ => all (h.π y)⟩

end Dj_chart_m

end YesMetaZFC.SetTheory.InnerModel
