import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck

/-! # 线性测度迭代的实际商

每个代表是阶段指标与该阶段中元素的有序对。先对带谓词的分量关系取直极限，
再分离真正隶属边；传递阶段的外延性由同一共同后继上的元素见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Dj_limit_raw_d / dj_limit_raw_m (α L Q G A p H R q c C S E) in M using hE :=
  ⟪it_system_sat_l(α, L, Q, G, A, p, H, R) ∧ di_limit_sat_l(A, p, H, R, q, C, S) ∧ Di_classes_d(A, H, q) ∧
    Smdl0_d(c, C, S) ∧ Di_mem_d(C, S, E) ∧ wc_ext_sat_l(C, E)⟫

theorem Dj_limit_raw_d.unique_l (k : M.Models KP) {α L Q G A p H R q c C S E A' p' H' R' q' c' C' S' E' : M.Domain}
    (a : Dj_limit_raw_d α L Q G A p H R q c C S E) (b : Dj_limit_raw_d α L Q G A' p' H' R' q' c' C' S' E') :
    A = A' ∧ p = p' ∧ q = q' ∧ c = c' ∧ C = C' ∧ S = S' ∧ E = E' := by
  obtain ⟨rfl, rfl, es, er⟩ := a.1.same_l k b.1
  have eq x y : Di_eq_d H x y ↔ Di_eq_d H' x y := exists_congr fun z => and_congr (es x z) (es y z)
  have rel x y : Di_rel_d p H R x y ↔ Di_rel_d p H' R' x y := by simp only [Di_rel_d, es, er]
  obtain ⟨rfl, rfl, rfl⟩ := di_canonical_unique_l k a.2.1 b.2.1 a.2.2.1 b.2.2.1 eq rel
  have ca := ((smdl0_iff_l k).mp a.2.2.2.1).1
  have cb := ((smdl0_iff_l k).mp b.2.2.2.1).1
  exact ⟨rfl, rfl, rfl, kpair_unique_l M k.1 ca cb, rfl, rfl, a.2.2.2.2.1.unique_l k b.2.2.2.2.1⟩

theorem dj_tag_rel_l {α Q A p R D i c X S u v x y : M.Domain}
    (tags : It_tag_d α Q A p R) (hq : Fn0_d α D Q) (ic : Rd_entry_d i c Q) (pair : KPair_d M c X S)
    (ux : KPair_d M u i x) (vy : KPair_d M v i y) (ui : Rd_entry_d u i p) (vi : Rd_entry_d v i p) :
    Rd_entry_d u v R ↔ Rd_entry_d x y S :=
  (tags.relation_l ux vy).trans (((and_iff_right (tags.projection.bound_l ui).1).trans
    (and_iff_right (tags.projection.bound_l vi).1)).trans (ep_rel_read_l hq ic pair))

theorem dj_tag_mem_l (k : M.Models KP) {α Q A p R D i c X S V u v x y : M.Domain}
    (tags : It_tag_d α Q A p R) (hq : Fn0_d α D Q) (ic : Rd_entry_d i c Q)
    (stage : Spred_d (kp_pair_l k) c X V S)
    (ux : KPair_d M u i x) (vy : KPair_d M v i y) (ui : Rd_entry_d u i p) (vi : Rd_entry_d v i p) :
    (Rd_entry_d u v R ∧ u ≠ v) ↔ M.mem x y := by
  have sep : u ≠ v ↔ x ≠ y := not_congr ⟨fun e => (kpair_injective_l M (e ▸ ux) vy).2,
    fun e => kpair_unique_l M k.1 (e ▸ ux) vy⟩
  have hx := (ep_at_read_l hq ic stage.1.1).mp (tags.at_l (tags.projection.bound_l ui).1 ux)
  have hy := (ep_at_read_l hq ic stage.1.1).mp (tags.at_l (tags.projection.bound_l vi).1 vy)
  exact (and_congr (dj_tag_rel_l tags hq ic stage.1.1 ux vy ui vi) sep).trans
    ((spred_read_l (kp_pair_l k) k stage x y).2.trans ((and_iff_right hx).trans (and_iff_right hy)))

theorem dj_limit_raw_l (Z : M.Models ZF) {α L Q G : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (ne : ∃ i, M.mem i α) (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L)
    (stages : ∀ i c X S, Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S →
      ∃ V, M.TransitiveSet X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V S) :
    ∃ A p H R q c C S E, Dj_limit_raw_d α L Q G A p H R q c C S E := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have ord : Di_order_d α L := ⟨h.order.refl, h.order.trans, h.order.bound,
    fun i j hi hj => (linear i j hi hj).elim (fun e => ⟨j, hj, e, h.order.refl j hj⟩)
      (fun e => ⟨i, hi, h.order.refl i hi, e⟩)⟩
  obtain_dep ⟨_, tr, hQ⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) Q
  obtain_dep ⟨A, p, H, R, sys⟩ := it_rel_system_kp_l k (ZF.separates_l Z) tr hQ h ord (fun _ hi => hi)
    (fun i j => ⟨fun e => ⟨(ord.bound i j e).1, (ord.bound i j e).2, e⟩, fun e => e.2.2⟩)
  obtain_dep ⟨D, hq⟩ := it_model_family_l k h.model_function h.model_domain
  have nonempty : ∃ z, M.mem z A := by
    obtain_dep ⟨i, hi⟩ := ne
    obtain_dep ⟨c, ic⟩ := (h.model_domain i).mp hi
    obtain_dep ⟨X, S, mx⟩ := h.models i c ic
    obtain_dep ⟨x, hx⟩ := mx.2.1
    obtain ⟨z, zi⟩ := I.total i x
    exact ⟨z, (sys.tags.nodes z).mpr ⟨i, x, hi, zi, c, X, S, ic, mx.1, hx⟩⟩
  obtain_dep ⟨q, C, S, lim, classes⟩ := di_canonical_limit_l k sys.system
  obtain_dep ⟨u, hu⟩ := nonempty
  obtain_dep ⟨b, hb, _⟩ := lim.projection.2.1 u hu
  obtain ⟨c, hc⟩ := I.total C S
  have sm : Smdl_d I c C S := ⟨hc, ⟨b, hb⟩, lim.graph, lim.bounded⟩
  obtain_dep ⟨E, mem⟩ := di_mem_exists_l k C S
  refine ⟨A, p, H, R, q, c, C, S, E, sys, lim, classes,
    (smdl0_iff_l k).mpr sm, mem, di_mem_ext_l sys.system lim mem ?_⟩
  intro i u v ui vi same
  obtain_dep ⟨x, ux, ex⟩ := sys.tags.label_l ui
  obtain_dep ⟨y, vy, ey⟩ := sys.tags.label_l vi
  obtain_dep ⟨c', ic⟩ := (h.model_domain i).mp (sys.tags.projection.bound_l ui).2
  obtain_dep ⟨X, S', sm'⟩ := h.models i c' ic
  obtain_dep ⟨V, tx, pred⟩ := stages i c' X S' ic sm'
  have hx := (ep_at_read_l hq ic sm'.1).mp ex
  have hy := (ep_at_read_l hq ic sm'.1).mp ey
  have compare z (hz : M.mem z X) : M.mem z x ↔ M.mem z y := by
    obtain ⟨w, wz⟩ := I.total i z
    have hw := (sys.tags.nodes w).mpr ⟨i, z, (sys.tags.projection.bound_l ui).2, wz, c', X, S', ic, sm'.1, hz⟩
    have wi := (sys.tags.index w i z wz).mpr hw
    exact (dj_tag_mem_l k sys.tags hq ic pred wz ux wi ui).symm.trans
      ((same w wi).trans (dj_tag_mem_l k sys.tags hq ic pred wz vy wi vi))
  have eq := Z.1.eq_of_same_members x y fun z => ⟨fun hz => (compare z (tx x hx z hz)).mp hz,
    fun hz => (compare z (tx y hy z hz)).mpr hz⟩
  exact I.unique (eq ▸ ux) vy

end YesMetaZFC.SetTheory.InnerModel
