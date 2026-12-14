import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Bounded
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.FamilyBound

/-! # 传递层上可编码的二元关系代数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ L : M.Domain} {G : M.Domain → Prop}

/-- G 检验实际关系图，P 只在 L 的两个标签上求值。 -/
def Rj_rel_d (L : M.Domain) (G : M.Domain → Prop) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∃ R, G R ∧ ∀ x, M.mem x L → ∀ y, M.mem y L → (Rd_entry_d x y R ↔ P x y)

/-- 关系图对布尔运算、换位和复合封闭。λ 层的移位以及迭代扩张的
传输律均只需给出这四种运算和有界公式的读法。 -/
structure Rj_algebra_d (κ L : M.Domain) (G : M.Domain → Prop) : Prop where
  trans : M.TransitiveSet L
  pair : ∀ ⦃x y z⦄, M.mem x L → M.mem y L → KPair_d M z x y → M.mem z L
  index : M.mem κ L
  nonempty : ∃ i, M.mem i κ
  bounded : ∀ ⦃d⦄, M.mem d L → ∀ ⦃φ : Formula 1 3⦄, φ.IsDelta0 → φ.FreeClosed →
    ∀ P : M.Domain → M.Domain → M.Domain → Prop,
    (∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ P (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) → Rj_rel_d L G (P d)
  comp : ∀ ⦃R S⦄, G R → G S →
    Rj_rel_d L G (fun x y => ∃ z, M.mem z L ∧ Rd_entry_d x z R ∧ Rd_entry_d z y S)
  inter : ∀ ⦃R S⦄, G R → G S → Rj_rel_d L G (fun x y => Rd_entry_d x y R ∧ Rd_entry_d x y S)
  compl : ∀ ⦃R⦄, G R → Rj_rel_d L G (fun x y => ¬ Rd_entry_d x y R)
  flip : ∀ ⦃R⦄, G R → Rj_rel_d L G (fun x y => Rd_entry_d y x R)

namespace Rj_rel_d
variable {P Q : M.Domain → M.Domain → Prop}

theoremₛ congr_l (h : Rj_rel_d L G P)
    (eq : ∀ x, M.mem x L → ∀ y, M.mem y L → (P x y ↔ Q x y)) : Rj_rel_d L G Q := by
  obtain_dep ⟨R, r, read⟩ := h
  exact ⟨R, r, fun x xl y yl => (read x xl y yl).trans (eq x xl y yl)⟩

variable (t : Rj_algebra_d κ L G) (h : Rj_rel_d L G P)
include t h

theoremₛ comp_l (q : Rj_rel_d L G Q) :
    Rj_rel_d L G (fun x y => ∃ z, M.mem z L ∧ P x z ∧ Q z y) := by
  obtain_dep ⟨_, r, first⟩ := h
  obtain_dep ⟨_, s, last⟩ := q
  exact (t.comp r s).congr_l fun x xl y yl => exists_congr fun z => and_congr_right fun zl =>
    and_congr (first x xl z zl) (last z zl y yl)

theoremₛ and_l (q) : Rj_rel_d L G (fun x y => P x y ∧ Q x y) := by
  obtain_dep ⟨_, r, first⟩ := h
  obtain_dep ⟨_, s, last⟩ := q
  exact (t.inter r s).congr_l fun x xl y yl => and_congr (first x xl y yl) (last x xl y yl)

theoremₛ neg_l : Rj_rel_d L G (fun x y => ¬ P x y) := by
  obtain_dep ⟨_, r, read⟩ := h
  exact (t.compl r).congr_l fun x xl y yl => not_congr (read x xl y yl)

theoremₛ flip_l : Rj_rel_d L G (fun x y => P y x) := by
  obtain_dep ⟨_, r, read⟩ := h
  exact (t.flip r).congr_l fun x xl y yl => read y yl x xl

end Rj_rel_d

end YesMetaZFC.SetTheory.InnerModel
