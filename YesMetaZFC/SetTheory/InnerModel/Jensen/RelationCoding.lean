import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationPair
import YesMetaZFC.SetTheory.Fiber

/-! # 以原层为标签集的传递集编码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ L : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Good" => Rj_rel_d L G
local_alias "Var" => Rj_expr_d L G
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Rj_algebra_d κ L G)

variable (e : Extensional M) in
/-- 两张关系表分别记录标签像之间的成员关系，以及标签像与原层元素的相等关系。 -/
set_predicate Rj_table_d / rj_table_m (L D R A) in M using e :=
  ⟪∃ f, Fn0_d(L,D,f) ∧ (∀ x ∈ D, ∃ a ∈ L, rd_entry0_sat_l(a,x,f)) ∧
    ∀ a b x y, rd_entry0_sat_l(a,x,f) → rd_entry0_sat_l(b,y,f) →
      (rd_entry0_sat_l(a,b,R) ↔ x ∈ y) ∧ (rd_entry0_sat_l(a,b,A) ↔ Formula.satisfies_extensionalEq_iff_eq(x,b))⟫

def Rj_coded_d (L : M.Domain) (G : M.Domain → Prop) (D : M.Domain) : Prop :=
  M.TransitiveSet D ∧ M.MemberSubset L D ∧ ∃ R A, G R ∧ G A ∧ Rj_table_d L D R A

/-- 将已编码满射的取值记作 π；不要求标签唯一。 -/
structure Rj_chart_m (L : M.Domain) (G : M.Domain → Prop) (D : M.Domain) where
  tr : M.TransitiveSet D
  sub : M.MemberSubset L D
  e : M.Domain
  fn : Fn0_d L D e
  π : M.Domain → M.Domain
  val : ∀ a, M.mem a L → Rd_entry_d a (π a) e
  onto : ∀ x, M.mem x D → ∃ a, M.mem a L ∧ π a = x
  member : Rj_rel_d L G (fun a b => M.mem (π a) (π b))
  old : Rj_rel_d L G (fun a b => π a = b)

theoremₛ rj_eval_l {D e} (fn : Fn0_d L D e) :
    ∃ π : M.Domain → M.Domain, ∀ a, M.mem a L → Rd_entry_d a (π a) e := by
  refine Classical.axiomOfChoice (β := fun _ : M.Domain => M.Domain) (r := fun a x => M.mem a L → Rd_entry_d a x e) ?_
  intro a
  by_cases al : M.mem a L
  · obtain_dep ⟨x, _, ax⟩ := fn.2.1 a al
    exact ⟨x, fun _ => ax⟩
  · exact ⟨a, fun h => (al h).elim⟩

theoremₛ Rj_coded_d.chart_l {D} (h : Rj_coded_d L G D) :
    Nonempty (Rj_chart_m L G D) := by
  obtain_dep ⟨tr, sub, R, A, gr, ga, e, fn, onto, read⟩ := h
  obtain_dep ⟨π, val⟩ := rj_eval_l fn
  refine ⟨tr, sub, e, fn, π, val, ?_,
    ⟨R, gr, fun a al b bl => (read a b _ _ (val a al) (val b bl)).1⟩,
    ⟨A, ga, fun a al b bl => (read a b _ _ (val a al) (val b bl)).2⟩⟩
  intro x xd
  obtain_dep ⟨a, al, ax⟩ := onto x xd
  exact ⟨a, al, fn.2.2 a al _ (fn.bound_l (val a al)).2 x xd (val a al) ax⟩

namespace Rj_chart_m
variable {D : M.Domain} (h : Rj_chart_m L G D)
include h

theoremₛ into_l {a} (al : M.mem a L) : M.mem (h.π a) D := (h.fn.bound_l (h.val a al)).2

include Z

theoremₛ eq_l {a x} (ax : Rd_entry_d a x h.e) : h.π a = x :=
  (fn0_function_l k h.fn).1.2 a _ x (h.val _ (h.fn.bound_l ax).1) ax

theoremₛ coded_l : Rj_coded_d L G D := by
  obtain_dep ⟨R, gr, mr⟩ := h.member
  obtain_dep ⟨A, ga, ma⟩ := h.old
  refine ⟨h.tr, h.sub, R, A, gr, ga, h.e, h.fn, ?_, ?_⟩
  · intro x xd
    obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
    exact ⟨a, al, h.val a al⟩
  · intro a b x y ax by'
    have al := (h.fn.bound_l ax).1
    have bl := (h.fn.bound_l by').1
    rw [← h.eq_l Z ax, ← h.eq_l Z by']
    exact ⟨mr a al b bl, ma a al b bl⟩

end Rj_chart_m

include Z t in
theoremₛ Rj_algebra_d.coded_l : Rj_coded_d L G L := by
  obtain_dep ⟨e, fn, read⟩ := fn0_identity_l k L
  have h : Rj_chart_m L G L :=
    ⟨t.trans, fun _ h => h, e, fn, id, fun x xl => (read x x).mpr ⟨xl, rfl⟩,
      fun x xl => ⟨x, xl, rfl⟩, t.membership_l, (t.id_l Z).graph.flip_l t⟩
  exact h.coded_l Z

include t in
/-- 两行在所有标签上有相同成员。 -/
theoremₛ Rj_rel_d.same_l (p : Good P) (q : Good Q) :
    Good (fun x y => ∀ z, M.mem z L → (P x z ↔ Q y z)) := by
  have l := (p.comp_l t ((q.neg_l t).flip_l t)).neg_l t
  have r := ((p.neg_l t).comp_l t (q.flip_l t)).neg_l t
  refine (l.and_l t r).congr_l ?_
  intro x _ y _
  exact ⟨fun ⟨a, b⟩ z zl =>
    ⟨fun p' => Classical.byContradiction fun q' => a ⟨z, zl, p', q'⟩,
     fun q' => Classical.byContradiction fun p' => b ⟨z, zl, p', q'⟩⟩,
    fun h => ⟨fun ⟨z, zl, p', q'⟩ => q' ((h z zl).mp p'), fun ⟨z, zl, p', q'⟩ => p' ((h z zl).mpr q')⟩⟩

end YesMetaZFC.SetTheory.InnerModel
