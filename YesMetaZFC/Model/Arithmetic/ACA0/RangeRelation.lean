import YesMetaZFC.Logic.Arithmetic.ACA0.InjectionRange
import YesMetaZFC.Model.Arithmetic.Z2.Pairing

/-! # 集合编码的单射与值域闭句 -/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Range
open Logic FirstOrder Logic.Arithmetic.ACA0.Range
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
local notation "S" => Logic.Arithmetic.Z2.sort_m.set
variable {L : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}
local notation "D" => Z2.num_l L
local notation "M" => Z2.reduct_m L

def Edge_d (G : Z2.set_l L) (x y : D) : Prop := ∃ z, Pairing.graph_l (ℳ := M) x y z ∧ Z2.mem_l z G

theorem edge_relation_m (η : Env L Γ Δ) (G : Term τ Γ Δ S) (x y : Term τ Γ Δ N) :
    (edge_m G x y).satisfies η ↔ Edge_d (G.eval η) (x.eval η) (y.eval η) := by
  simp only [edge_m, Formula.satisfies, Z2.Pairing.graph_m, Logic.Arithmetic.Z2.mem_m, Term.eval, Arguments.eval,
    Term.eval_weakenBound, Edge_d]
  rfl

theorem relation_range_m (rule : range_m.TrueIn L) (G : Z2.set_l L) {R : D → D → Prop}
    (eq : ∀ x y, Edge_d G x y ↔ R x y) (total : ∀ x, ∃ y, R x y)
    (single : ∀ {x y z}, R x y → R x z → y=z) (inj : ∀ {x y z}, R x z → R y z → x=y) :
    ∃ Y : Z2.set_l L, ∀ y, Z2.mem_l y Y ↔ ∃ x, R x y := by
  let η : Env L [] [S] := Env.empty.pushFree G
  have h := (Automation.ModelClosure.forall_close_iff _).mp rule η
  have hg : injection_m.satisfies η := by
    simp only [injection_m, Formula.satisfies, edge_relation_m]
    exact ⟨fun x => (total x).imp (fun y hy => (eq x y).mpr hy), fun x y z =>
      ⟨fun a b => single ((eq x y).mp a) ((eq x z).mp b), fun a b => inj ((eq x z).mp a) ((eq y z).mp b)⟩⟩
  obtain ⟨Y, hy⟩ := (Z2.comprehension_sat_m image_m η).mp (h hg)
  refine ⟨Y, fun y => (hy y).trans ?_⟩
  simp only [image_m, Formula.satisfies, edge_relation_m]
  exact exists_congr (fun x => eq x y)

end YesMetaZFC.Model.Arithmetic.ACA0.Range
