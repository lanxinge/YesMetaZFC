import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerPair
import YesMetaZFC.SetTheory.Fiber

/-! # 以原层为标签集的传递集编码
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

variable (l : M.Models KP) in
/-- 编码用满射、成员表和原层元素的识别表。两张关系表都须有实际的相容解释。 -/
set_predicate Dj_coded_d / dj_coded_m (ω L δ j H D) in M using l, l.1 :=
  ⟪Formula.satisfies_isTransitive_iff(D) ∧ L ⊆ D ∧ ∃ e R A, Fn0_d(L,D,e) ∧
    (∀ x ∈ D, ∃ a ∈ L, rd_entry0_sat_l(a,x,e)) ∧ Dj_good_d(ω,δ,j,H,R) ∧ Dj_good_d(ω,δ,j,H,A) ∧
    ∀ a b x y, rd_entry0_sat_l(a,x,e) → rd_entry0_sat_l(b,y,e) →
      (rd_entry0_sat_l(a,b,R) ↔ x ∈ y) ∧ (rd_entry0_sat_l(a,b,A) ↔ Formula.satisfies_extensionalEq_iff_eq(x,b))⟫

/-- 将已编码满射的取值记作 π；不要求标签唯一。 -/
structure Dj_chart_m (k : M.Models KP) (ω L δ j H D : M.Domain) where
  tr : M.TransitiveSet D
  sub : M.MemberSubset L D
  e : M.Domain
  fn : Fn0_d L D e
  π : M.Domain → M.Domain
  val : ∀ a, M.mem a L → Rd_entry_d a (π a) e
  onto : ∀ x, M.mem x D → ∃ a, M.mem a L ∧ π a = x
  member : Dj_rel_d k ω L δ j H (fun a b => M.mem (π a) (π b))
  old : Dj_rel_d k ω L δ j H (fun a b => π a = b)

theoremₛ dj_eval_l {D e} (fn : Fn0_d L D e) :
    ∃ π : M.Domain → M.Domain, ∀ a, M.mem a L → Rd_entry_d a (π a) e := by
  refine Classical.axiomOfChoice (β := fun _ : M.Domain => M.Domain) (r := fun a x => M.mem a L → Rd_entry_d a x e) ?_
  intro a
  by_cases al : M.mem a L
  · obtain_dep ⟨x, _, ax⟩ := fn.2.1 a al
    exact ⟨x, fun _ => ax⟩
  · exact ⟨a, fun h => (al h).elim⟩

theoremₛ Dj_coded_d.chart_l {D} (h : Dj_coded_d k ω L δ j H D) :
    Nonempty (Dj_chart_m k ω L δ j H D) := by
  obtain_dep ⟨tr, sub, e, R, A, fn, onto, gr, ga, read⟩ := h
  obtain_dep ⟨π, val⟩ := dj_eval_l fn
  refine ⟨tr, sub, e, fn, π, val, ?_,
    ⟨R, gr, fun a al b bl => (read a b _ _ (val a al) (val b bl)).1⟩,
    ⟨A, ga, fun a al b bl => (read a b _ _ (val a al) (val b bl)).2⟩⟩
  intro x xd
  obtain_dep ⟨a, al, ax⟩ := onto x xd
  exact ⟨a, al, (fn0_function_l k fn).1.2 a _ x (val a al) ax⟩

namespace Dj_chart_m
variable {D : M.Domain} (h : Dj_chart_m k ω L δ j H D)
include h

theoremₛ into_l {a} (al : M.mem a L) : M.mem (h.π a) D := (h.fn.bound_l (h.val a al)).2

theoremₛ eq_l {a x} (ax : Rd_entry_d a x h.e) : h.π a = x :=
  (fn0_function_l k h.fn).1.2 a _ x (h.val _ (h.fn.bound_l ax).1) ax

theoremₛ coded_l : Dj_coded_d k ω L δ j H D := by
  obtain_dep ⟨R, gr, mr⟩ := h.member
  obtain_dep ⟨A, ga, ma⟩ := h.old
  refine ⟨h.tr, h.sub, h.e, R, A, h.fn, ?_, gr, ga, ?_⟩
  · intro x xd
    obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
    exact ⟨a, al, h.val a al⟩
  · intro a b x y ax by'
    have al := (h.fn.bound_l ax).1
    have bl := (h.fn.bound_l by').1
    rw [← h.eq_l Z ax, ← h.eq_l Z by']
    exact ⟨mr a al b bl, ma a al b bl⟩

end Dj_chart_m

include t in
theoremₛ Dj_tower_d.coded_l : Dj_coded_d k ω L δ j H L := by
  obtain_dep ⟨e, fn, read⟩ := fn0_identity_l k L
  have h : Dj_chart_m k ω L δ j H L :=
    ⟨t.trans_l Z, fun _ h => h, e, fn, id, fun x xl => (read x x).mpr ⟨xl, rfl⟩,
      fun x xl => ⟨x, xl, rfl⟩, t.membership_l Z, (t.id_l Z).graph.flip_l Z t⟩
  exact h.coded_l Z

include t in
/-- 两行在所有标签上有相同成员。 -/
theoremₛ Dj_rel_d.same_l (p : Good P) (q : Good Q) :
    Good (fun x y => ∀ z, M.mem z L → (P x z ↔ Q y z)) := by
  have l := (p.comp_l Z t ((q.neg_l Z t).flip_l Z t)).neg_l Z t
  have r := ((p.neg_l Z t).comp_l Z t (q.flip_l Z t)).neg_l Z t
  refine (l.and_l Z t r).congr_l Z ?_
  intro x _ y _
  exact ⟨fun ⟨a, b⟩ z zl =>
    ⟨fun p' => Classical.byContradiction fun q' => a ⟨z, zl, p', q'⟩,
     fun q' => Classical.byContradiction fun p' => b ⟨z, zl, p', q'⟩⟩,
    fun h => ⟨fun ⟨z, zl, p', q'⟩ => q' ((h z zl).mp p'), fun ⟨z, zl, p', q'⟩ => p' ((h z zl).mpr q')⟩⟩

end YesMetaZFC.SetTheory.InnerModel
