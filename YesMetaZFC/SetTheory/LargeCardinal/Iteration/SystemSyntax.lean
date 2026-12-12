import YesMetaZFC.SetTheory.LargeCardinal.Iteration.System

/-! # 关系迭代图与带标号系统的原语言读取

分量关系和箭头均按已有的模型列与箭头列读取。两个实现有相同的标号载体、
指标以及逐点的关系，足以唯一确定规范商。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate It_rel_diagram0_d / it_rel_diagram_m (α L Q G) in M using k, k.1, (kp_pair_l k) :=
  ⟪it_order_sat_l(α, L) ∧ esp_function(Q) ∧ esp_domain(α, Q) ∧
    (∀ i c, esp_entry(i, c, Q) → ∃ X R, Smdl_d(c, X, R)) ∧ esp_function(G) ∧ esp_domain(L, G) ∧
    (∀ i j f c X R d Y S, It_map_d(G, i, j, f) → esp_entry(i, c, Q) → esp_entry(j, d, Q) →
      Smdl_d(c, X, R) → Smdl_d(d, Y, S) → Formula.satisfies_isInjectionFromTo_iff(f, X, Y) ∧
      (∀ x y z t, esp_entry(x, z, f) → esp_entry(y, t, f) → (esp_entry(x, y, R) ↔ esp_entry(z, t, S)))) ∧
    (∀ i f, It_map_d(G, i, i, f) → ∀ x y, esp_entry(x, y, f) → esp_eq(x, y)) ∧
    (∀ i j k f g h, It_map_d(G, i, j, f) → It_map_d(G, j, k, g) → It_map_d(G, i, k, h) →
      ∀ x y z, esp_entry(x, y, f) → esp_entry(y, z, g) → esp_entry(x, z, h))⟫

theorem it_rel_diagram0_iff_l (k : M.Models KP) {α L Q G : M.Domain} :
    It_rel_diagram0_d k α L Q G ↔ It_rel_diagram_d (kp_pair_l k) α L Q G :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
    fun h => ⟨h.order, h.model_function, h.model_domain, h.models, h.map_function, h.map_domain, h.relation, h.identity, h.comp⟩⟩

set_predicate It_tag_native_d / it_tag_m (B Q A p R) in M satisfies it_tag_read_l :=
  ⟪(∀ u, u ∈ A ↔ ∃ i x, i ∈ B ∧ eb_pair(u, i, x) ∧ Ep_at_d(Q, i, x)) ∧
    Fn0_d(A, B, p) ∧
    (∀ u i x, eb_pair(u, i, x) → (esp_entry(u, i, p) ↔ u ∈ A)) ∧
    (∀ u v, esp_entry(u, v, R) ↔ u ∈ A ∧ v ∈ A ∧
    (∃ i x y, eb_pair(u, i, x) ∧ eb_pair(v, i, y) ∧ Ep_rel_d(Q, i, x, y)))⟫

theorem it_tag_sat_l (hE : Extensional M) {d} (η : Env M d) (B Q A p R : Term d) :
    Formula.satisfies η (it_tag_m B Q A p R) ↔ It_tag_d (B.eval η) (Q.eval η) (A.eval η) (p.eval η) (R.eval η) := by
  simp (disch := assumption) only [it_tag_read_l, It_tag_native_d]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.nodes, h.projection, h.index, h.relations⟩⟩

set_predicate It_system_native_d / it_system_m (B L Q G A p H R) in M satisfies it_system_read_l :=
  ⟪it_tag_sat_l(B, Q, A, p, R) ∧ di_system_sat_l(B, L, A, p, H, R) ∧
    (∀ u v i j x y, eb_pair(u, i, x) → eb_pair(v, j, y) →
    (esp_entry(u, v, H) ↔ u ∈ A ∧ v ∈ A ∧ It_arrow_d(G, i, j, x, y)))⟫

theorem it_system_sat_l (hE : Extensional M) {d} (η : Env M d) (B L Q G A p H R : Term d) :
    Formula.satisfies η (it_system_m B L Q G A p H R) ↔
      It_system_d (B.eval η) (L.eval η) (Q.eval η) (G.eval η) (A.eval η) (p.eval η) (H.eval η) (R.eval η) := by
  simp (disch := assumption) only [it_system_read_l, It_system_native_d]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.tags, h.system, h.arrows⟩⟩

theorem It_system_d.same_l (k : M.Models KP) {B L Q G A p H R A' p' H' R' : M.Domain}
    (h : It_system_d B L Q G A p H R) (h' : It_system_d B L Q G A' p' H' R') :
    A = A' ∧ p = p' ∧ (∀ x y, Rd_entry_d x y H ↔ Rd_entry_d x y H') ∧
      (∀ x y, Rd_entry_d x y R ↔ Rd_entry_d x y R') := by
  have ha := k.1.eq_of_same_members _ _ fun x => (h.tags.nodes x).trans (h'.tags.nodes x).symm
  subst A'
  have hp := h.tags.projection.ext_l k.1 h'.tags.projection fun x hx => by
    obtain_dep ⟨i, u, _, tag, _⟩ := (h.tags.nodes x).mp hx
    exact ⟨i, (h.tags.index x i u tag).mpr hx, (h'.tags.index x i u tag).mpr hx⟩
  refine ⟨rfl, hp, ?_, fun x y => (h.tags.relations x y).trans (h'.tags.relations x y).symm⟩
  intro x y
  have same {p H R p' H' R'} (h : It_system_d B L Q G A p H R) (h' : It_system_d B L Q G A p' H' R')
      (xy : Rd_entry_d x y H) : Rd_entry_d x y H' := by
    have ⟨hx, hy⟩ := h.system.bound x y xy
    obtain_dep ⟨i, u, _, tag, _⟩ := (h.tags.nodes x).mp hx
    obtain_dep ⟨j, v, _, tag', _⟩ := (h.tags.nodes y).mp hy
    exact (h'.arrows x y i j u v tag tag').mpr ((h.arrows x y i j u v tag tag').mp xy)
  exact ⟨same h h', same h' h⟩

end YesMetaZFC.SetTheory.LargeCardinal
