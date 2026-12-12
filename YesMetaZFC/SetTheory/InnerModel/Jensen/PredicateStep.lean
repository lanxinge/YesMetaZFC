import YesMetaZFC.SetTheory.InnerModel.Jensen.Operator

/-! # 带谓词的 rudimentary 一步扩张 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ra_cut_d / ra_cut_m (A x y) in M :=
  ⟪(∀ t ∈ y, t ∈ x ∧ t ∈ A) ∧ (∀ t ∈ x, t ∈ A → t ∈ y)⟫

theorem ra_cut_iff_l {A x y : M.Domain} :
    Ra_cut_d A x y ↔ ∀ t, M.mem t y ↔ M.mem t x ∧ M.mem t A :=
  ⟨fun h t => ⟨h.1 t, fun ht => h.2 t ht.1 ht.2⟩,
    fun h => ⟨fun t => (h t).mp, fun t hx ha => (h t).mpr ⟨hx, ha⟩⟩⟩

theorem ra_cut_delta_l {n} (A x y : Term n) : (ra_cut_m A x y).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem _ _) (.mem _ _)))
    (.forallMem _ (.imp (.mem _ _) (.mem _ _)))

theorem ra_cut_exists_l (h : M.Models KP) (A x : M.Domain) : ∃ y, Ra_cut_d A x y :=
  (KP.intersection_exists_d h x A).imp (fun _ => ra_cut_iff_l.mpr)

theorem ra_cut_unique_l (h : Extensional M) {A x y z : M.Domain}
    (hy : Ra_cut_d A x y) (hz : Ra_cut_d A x z) : y = z :=
  h.eq_of_same_members y z (fun t => ((ra_cut_iff_l.mp hy) t).trans ((ra_cut_iff_l.mp hz) t).symm)

def Ra_value_d (A X y : M.Domain) : Prop := ∃ x, M.mem x X ∧ Ra_cut_d A x y

def Ra_step_d (A X Y : M.Domain) : Prop :=
  ∀ y, M.mem y Y ↔ M.mem y X ∨ Rd_value_d X y ∨ Ra_value_d A X y

set_predicate Ra_extend_d / ra_extend_m (A X V Y) in M :=
  ⟪V ⊆ Y ∧ (∀ y ∈ Y, y ∈ V ∨ ∃ x ∈ X, ra_cut_sat_l(A, x, y)) ∧
    (∀ x ∈ X, ∃ y ∈ Y, ra_cut_sat_l(A, x, y))⟫

theorem ra_extend_delta_l {n} (A X V Y : Term n) : (ra_extend_m A X V Y).IsDelta0 :=
  .conj (.atom _ _ _) (.conj (.forallMem _ (.disj (.mem _ _) (.existsMem _ (ra_cut_delta_l ..))))
    (.forallMem _ (.existsMem _ (ra_cut_delta_l ..))))

theorem ra_extend_iff_l (h : M.Models KP) {A X V Y : M.Domain} :
    Ra_extend_d A X V Y ↔ ∀ y, M.mem y Y ↔ M.mem y V ∨ Ra_value_d A X y := by
  constructor
  · intro hy y
    refine ⟨hy.2.1 y, fun ht => ht.elim (hy.1 y) ?_⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hxz⟩ := hy.2.2 x hx
    exact ra_cut_unique_l h.1 hxz hxy ▸ hz
  · intro hy
    refine ⟨fun y ht => (hy y).mpr (Or.inl ht), fun y => (hy y).mp, fun x hx => ?_⟩
    obtain ⟨y, hxy⟩ := ra_cut_exists_l h A x
    exact ⟨y, (hy y).mpr (Or.inr ⟨x, hx, hxy⟩), hxy⟩

theorem ra_step_iff_l (h : M.Models KP) {A X V Y : M.Domain} (hv : Rd_step_d X V) :
    Ra_extend_d A X V Y ↔ Ra_step_d A X Y := by
  rw [ra_extend_iff_l h, Ra_step_d]
  exact forall_congr' (fun y => iff_congr Iff.rfl ((or_congr (hv y) Iff.rfl).trans or_assoc))

theorem ra_extend_exists_l (h : M.Models KP) (A X V : M.Domain) : ∃ Y, Ra_extend_d A X V Y := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ ra_cut_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ ra_cut_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  have hφ x y : φ.toBinarySchema.denote ρ x y ↔ Ra_cut_d A x y :=
    readₛ ra_cut_sat_l _ _ _ _
  obtain ⟨P, hp⟩ := KP.d0_image_l h φ ρ X
    (fun x _ => (ra_cut_exists_l h A x).imp (fun y => (hφ x y).mpr))
    (fun x _ y z hy hz => ra_cut_unique_l h.1 ((hφ x y).mp hy) ((hφ x z).mp hz))
  obtain ⟨Y, hy⟩ := KP.exists_unionOfTwo h V P
  exact ⟨Y, (ra_extend_iff_l h).mpr (fun t => by rw [hy t, hp t]; simp only [Ra_value_d, hφ])⟩

theorem ra_step_mono_l {A X Y X' Y' : M.Domain} (h : M.MemberSubset X X')
    (hY : Ra_step_d A X Y) (hY' : Ra_step_d A X' Y') : M.MemberSubset Y Y' := by
  intro y hy
  apply (hY' y).mpr
  rcases (hY y).mp hy with hy | ⟨k, a, b, c, ha, hb, hc, hy⟩ | ⟨x, hx, hy⟩
  · exact Or.inl (h y hy)
  · exact Or.inr (Or.inl ⟨k, a, b, c, h a ha, h b hb, h c hc, hy⟩)
  · exact Or.inr (Or.inr ⟨x, h x hx, hy⟩)

theorem ra_step_trans_l (h : M.Models KP) {A X Y : M.Domain} (ht : M.TransitiveSet X)
    (hy : Ra_step_d A X Y) : M.TransitiveSet Y := by
  obtain ⟨V, hv⟩ := rd_step_exists_l h X
  have he := (ra_extend_iff_l h).mp ((ra_step_iff_l h hv).mpr hy)
  intro y hyY z hzy
  apply (he z).mpr; apply Or.inl
  rcases (he y).mp hyY with hyV | ⟨x, hx, hxy⟩
  · balance [rd_step_transitive_l h.1]
  · exact (hv z).mpr (Or.inl (ht x hx z (hxy.1 z hzy).1))

end YesMetaZFC.SetTheory.InnerModel
