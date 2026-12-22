import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 两个完整外延呈示之间的原关系实现

两侧共有同一批代表，均完整反映代表关系并覆盖每个已到达点的全部前驱。
外延性因而识别两张求值图的相等纤维，实际替换构造两侧之间的单射。
左侧关系只参与证明；构造的定义公式只量化两张已有集合图，不要求良基性。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ rr_span_realize_l {A B e C W v : M.Domain} {base : M.Domain → M.Domain → Prop}
    (left : M.Domain → M.Domain → Prop)
    (fe : Fn0_d A B e) (onto : ∀ x, M.mem x B → ∃ u, M.mem u A ∧ Rd_entry_d u x e)
    (leftExt : ∀ x, M.mem x B → ∀ y, M.mem y B → (∀ z, M.mem z B → (left z x ↔ left z y)) → x = y)
    (exact : ∀ u w x y, Rd_entry_d u x e → Rd_entry_d w y e → (base u w ↔ left x y))
    (leftCover : ∀ u x, Rd_entry_d u x e → ∀ y, left y x → ∃ w, M.mem w A ∧ Rd_entry_d w y e)
    (fv : Fn0_d A C v) (ext : Wc_ext_d C W)
    (relation : ∀ u w E H, Rd_entry_d u E v → Rd_entry_d w H v → (base u w ↔ Rd_entry_d E H W))
    (cover : ∀ u E, Rd_entry_d u E v → ∀ H, Rd_entry_d H E W → ∃ w, M.mem w A ∧ Rd_entry_d w H v) :
    ∃ k, M.IsSetInjectionFromTo I k B C ∧
      (∀ x E, Rd_entry_d x E k ↔ ∃ u, M.mem u A ∧ Rd_entry_d u x e ∧ Rd_entry_d u E v) ∧
      (∀ x y E H, Rd_entry_d x E k → Rd_entry_d y H k → (left x y ↔ Rd_entry_d E H W)) ∧
      ∀ x E, Rd_entry_d x E k → ∀ H, Rd_entry_d H E W ↔ ∃ y, left y x ∧ Rd_entry_d y H k := by
  have kernel u w x y E H (hx : Rd_entry_d u x e) (hy : Rd_entry_d w y e)
      (hE : Rd_entry_d u E v) (hH : Rd_entry_d w H v) : x = y ↔ E = H := by
    constructor
    · intro eq
      subst y
      apply ext E (fv.bound_l hE).2 H (fv.bound_l hH).2
      chaseₛ
    · intro eq
      subst H
      apply leftExt x (fe.bound_l hx).2 y (fe.bound_l hy).2
      chaseₛ
  obtainₛ (point) k, fk, spec := ⟪x ∈ B ↦ E ∈ C | ∃ u ∈ A, Rd_entry_d(u, x, e) ∧ Rd_entry_d(u, E, v)⟫ using I
  case value =>
    intro x hx
    obtain_dep ⟨u, hu, hux⟩ := onto x hx
    chaseₛ [fv] at u as ⟨E, _, huE⟩
    refine ⟨E, (fv.bound_l huE).2, ⟨u, hu, hux, huE⟩, ?_⟩
    balance via []
  have read x E : Rd_entry_d x E k ↔ ∃ u, M.mem u A ∧ Rd_entry_d u x e ∧ Rd_entry_d u E v :=
    (spec x E).trans (
      ⟨And.right, fun h => ⟨h.elim fun _ h => (fe.bound_l h.2.1).2, h⟩⟩)
  have member x y E H (hx : Rd_entry_d x E k) (hy : Rd_entry_d y H k) : left x y ↔ Rd_entry_d E H W := by
    obtain_dep ⟨u, _, hux, huE⟩ := (read x E).mp hx
    obtain_dep ⟨w, _, hwy, hwH⟩ := (read y H).mp hy
    exact (exact u w x y hux hwy).symm.trans (relation u w E H huE hwH)
  refine ⟨k, ⟨fk, fun x y E hx hy => ?_⟩, read, member, fun x E hx H => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨u, _, hux, huE⟩ := (read x E).mp hx
    balance [Iff.mpr, kernel, Eq.refl] via [(read y E).mp hy]
  · chaseₛ
  · balance [Iff.mp, member] via []

end YesMetaZFC.SetTheory
