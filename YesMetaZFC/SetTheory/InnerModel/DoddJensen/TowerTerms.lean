import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerAtomic

/-! # 可搬运关系的标签、代入与量词
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Dj_expr_d (k : M.Models KP) (ω L δ j H : M.Domain) (f : M.Domain → M.Domain) : Prop where
  into : ∀ x, M.mem x L → M.mem (f x) L
  graph : Dj_rel_d k ω L δ j H (fun x y => y = f x)

local_alias "Good" => Dj_rel_d k ω L δ j H
local_alias "Var" => Dj_expr_d k ω L δ j H
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Dj_tower_d k ω κ L U δ V j X Y H)

include t

namespace Dj_tower_d

theoremₛ trans_l : M.TransitiveSet L := by
  obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
  obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
  obtain_dep ⟨_, _, lev⟩ := (t.base_l Z a).level
  exact ja_value_trans_l K lev

theoremₛ pair_l {x y z} (xl : M.mem x L) (yl : M.mem y L) (p : KPair_d M z x y) : M.mem z L := by
  obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
  obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
  exact (t.base_l Z a).closed_l Z .opair x y x xl yl xl z (rd_opair_value_l Z.1 p)

theoremₛ truth_l : Good (fun _ _ => True) :=
  t.bounded_l Z (t.index_l Z) (φ := .truth) .truth trivial (fun _ _ _ => True)
    (fun ρ => Formula.satisfies_truth_iff ρ)

theoremₛ membership_l : Good M.mem :=
  t.bounded_l Z (t.index_l Z) (φ := .mem (.bound 1) .newest) (.mem ..) ⟨rfl, rfl⟩
    (fun _ => M.mem) (fun _ => Formula.satisfies_mem_iff ..)

theoremₛ id_l : Var (fun x => x) :=
  ⟨fun _ h => h, t.bounded_l Z (t.index_l Z) (φ := Formula.extensionalEq .newest (.bound 1)) (.atom ..)
    (by simp) (fun _ x y => y = x) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)⟩

theoremₛ const_l {c} (cl : M.mem c L) : Var (fun _ => c) :=
  ⟨fun _ _ => cl, t.bounded_l Z cl (φ := Formula.extensionalEq .newest (.bound 2)) (.atom ..)
    (by simp) (fun d _ y => y = d) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)⟩

end Dj_tower_d

namespace Dj_rel_d
variable (p : Good P)
include p

theoremₛ or_l (q : Good Q) : Good (fun x y => P x y ∨ Q x y) :=
  (((p.neg_l Z t).and_l Z t (q.neg_l Z t)).neg_l Z t).congr_l Z fun x _ y _ => by
    simp only [not_and, Classical.not_not]
    exact ⟨fun h => (Classical.em (P x y)).imp_right h, fun h a => h.resolve_left a⟩

theoremₛ imp_l (q) : Good (fun x y => P x y → Q x y) :=
  ((p.and_l Z t (q.neg_l Z t)).neg_l Z t).congr_l Z fun _ _ _ _ => by
    simp only [not_and, Classical.not_not]

theoremₛ iff_l (q) : Good (fun x y => P x y ↔ Q x y) :=
  ((p.imp_l Z t q).and_l Z t (q.imp_l Z t p)).congr_l Z fun _ _ _ _ => iff_iff_implies_and_implies.symm

theoremₛ ex_l : Good (fun x _ => ∃ y, M.mem y L ∧ P x y) :=
  (p.comp_l Z t (t.truth_l Z)).congr_l Z fun _ _ _ _ => exists_congr fun _ => and_congr_right fun _ => and_iff_left trivial

theoremₛ all_l : Good (fun x _ => ∀ y, M.mem y L → P x y) :=
  (((p.neg_l Z t).ex_l Z t).neg_l Z t).congr_l Z fun _ _ _ _ => by
    simp only [not_exists, not_and, Classical.not_not]

theoremₛ pre_l (a : Var f) : Good (fun x y => P (f x) y) := by
  refine (a.graph.comp_l Z t p).congr_l Z ?_
  intro x xl y _
  exact ⟨fun ⟨_, _, e, h⟩ => e ▸ h, fun h => ⟨_, a.into x xl, rfl, h⟩⟩

theoremₛ post_l (a : Var g) : Good (fun x y => P x (g y)) := ((p.flip_l Z t).pre_l Z t a).flip_l Z t

theoremₛ subst_l (a : Var f) (b : Var g) : Good (fun x _ => P (f x) (g x)) := by
  refine (((p.pre_l Z t a).and_l Z t b.graph).ex_l Z t).congr_l Z ?_
  intro x xl _ _
  exact ⟨fun ⟨_, _, h, e⟩ => e ▸ h, fun h => ⟨_, b.into x xl, h, rfl⟩⟩

end Dj_rel_d

namespace Dj_expr_d
variable (a : Var f)
include a

theoremₛ comp_l (b : Var g) : Var (fun x => f (g x)) :=
  ⟨fun x xl => a.into _ (b.into x xl), a.graph.pre_l Z t b⟩

theoremₛ eq_l (b) : Good (fun x _ => f x = g x) :=
  Dj_rel_d.subst_l Z t (P := fun x y => y = x) (t.id_l Z).graph b a

theoremₛ mem_l (b) : Good (fun x _ => M.mem (f x) (g x)) := (t.membership_l Z).subst_l Z t a b

end Dj_expr_d

end YesMetaZFC.SetTheory.InnerModel
