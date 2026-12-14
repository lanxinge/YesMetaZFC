import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationAlgebra

/-! # 可搬运关系的标签、代入与量词
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ L : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Rj_expr_d (L : M.Domain) (G : M.Domain → Prop) (f : M.Domain → M.Domain) : Prop where
  into : ∀ x, M.mem x L → M.mem (f x) L
  graph : Rj_rel_d L G (fun x y => y = f x)

local_alias "Good" => Rj_rel_d L G
local_alias "Var" => Rj_expr_d L G
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Rj_algebra_d κ L G)

include t

namespace Rj_algebra_d

theoremₛ truth_l : Good (fun _ _ => True) :=
  t.bounded (t.index) (φ := .truth) .truth trivial (fun _ _ _ => True)
    (fun ρ => Formula.satisfies_truth_iff ρ)

theoremₛ membership_l : Good M.mem :=
  t.bounded (t.index) (φ := .mem (.bound 1) .newest) (.mem ..) ⟨rfl, rfl⟩
    (fun _ => M.mem) (fun _ => Formula.satisfies_mem_iff ..)

include Z

theoremₛ id_l : Var (fun x => x) :=
  ⟨fun _ h => h, t.bounded (t.index) (φ := Formula.extensionalEq .newest (.bound 1)) (.atom ..)
    (by simp) (fun _ x y => y = x) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)⟩

theoremₛ const_l {c} (cl : M.mem c L) : Var (fun _ => c) :=
  ⟨fun _ _ => cl, t.bounded cl (φ := Formula.extensionalEq .newest (.bound 2)) (.atom ..)
    (by simp) (fun d _ y => y = d) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)⟩

end Rj_algebra_d

namespace Rj_rel_d
variable (p : Good P)
include p

theoremₛ or_l (q : Good Q) : Good (fun x y => P x y ∨ Q x y) :=
  (((p.neg_l t).and_l t (q.neg_l t)).neg_l t).congr_l fun x _ y _ => by
    simp only [not_and, Classical.not_not]
    exact ⟨fun h => (Classical.em (P x y)).imp_right h, fun h a => h.resolve_left a⟩

theoremₛ imp_l (q) : Good (fun x y => P x y → Q x y) :=
  ((p.and_l t (q.neg_l t)).neg_l t).congr_l fun _ _ _ _ => by
    simp only [not_and, Classical.not_not]

theoremₛ iff_l (q) : Good (fun x y => P x y ↔ Q x y) :=
  ((p.imp_l t q).and_l t (q.imp_l t p)).congr_l fun _ _ _ _ => iff_iff_implies_and_implies.symm

theoremₛ ex_l : Good (fun x _ => ∃ y, M.mem y L ∧ P x y) :=
  (p.comp_l t (t.truth_l)).congr_l fun _ _ _ _ => exists_congr fun _ => and_congr_right fun _ => and_iff_left trivial

theoremₛ all_l : Good (fun x _ => ∀ y, M.mem y L → P x y) :=
  (((p.neg_l t).ex_l t).neg_l t).congr_l fun _ _ _ _ => by
    simp only [not_exists, not_and, Classical.not_not]

theoremₛ pre_l (a : Var f) : Good (fun x y => P (f x) y) := by
  refine (a.graph.comp_l t p).congr_l ?_
  intro x xl y _
  exact ⟨fun ⟨_, _, e, h⟩ => e ▸ h, fun h => ⟨_, a.into x xl, rfl, h⟩⟩

theoremₛ post_l (a : Var g) : Good (fun x y => P x (g y)) := ((p.flip_l t).pre_l t a).flip_l t

theoremₛ subst_l (a : Var f) (b : Var g) : Good (fun x _ => P (f x) (g x)) := by
  refine (((p.pre_l t a).and_l t b.graph).ex_l t).congr_l ?_
  intro x xl _ _
  exact ⟨fun ⟨_, _, h, e⟩ => e ▸ h, fun h => ⟨_, b.into x xl, h, rfl⟩⟩

end Rj_rel_d

namespace Rj_expr_d
variable (a : Var f)
include a

theoremₛ comp_l (b : Var g) : Var (fun x => f (g x)) :=
  ⟨fun x xl => a.into _ (b.into x xl), a.graph.pre_l t b⟩

include Z in
theoremₛ eq_l (b) : Good (fun x _ => f x = g x) :=
  Rj_rel_d.subst_l t (P := fun x y => y = x) (t.id_l Z).graph b a

theoremₛ mem_l (b) : Good (fun x _ => M.mem (f x) (g x)) := (t.membership_l).subst_l t a b

end Rj_expr_d

end YesMetaZFC.SetTheory.InnerModel
