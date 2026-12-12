import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePrefix

/-! # 单测度迭代的对象语言历史

一条历史以四张函数图保存模型、测度序数、测度及过渡映射。后继读规范超幂，
极限读真实前缀的规范直极限；截短后仍满足同一历史公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Dj_at_d / dj_at_m (Q K U i a X V c R) in M using hE :=
  ⟪rd_entry0_sat_l(i, a, K) ∧ rd_entry0_sat_l(i, V, U) ∧ rd_entry0_sat_l(i, c, Q) ∧ Smdl0_d(c, X, R)⟫

variable (k : M.Models KP) in
set_predicate Dj_history0_d / dj_history_m (D₀ X₀ U₀ α L Q G K U) in M using k, k.1, (kp_pair_l k) :=
  ⟪It_rel_diagram0_d(α, L, Q, G) ∧
    (∀ i ∈ α, ∀ j ∈ α, rd_entry0_sat_l(i, j, L) ∨ rd_entry0_sat_l(j, i, L)) ∧
    esp_function(K) ∧ esp_domain(α, K) ∧ esp_function(U) ∧ esp_domain(α, U) ∧
    (∀ i a X V c R, Dj_at_d(Q, K, U, i, a, X, V, c, R) →
      Dj_stage0_d(a, X, V) ∧ ∃ A, Dj_stage_model_d(X, V, c, A, R)) ∧
    (∀ i j f a b, It_map_d(G, i, j, f) → rd_entry0_sat_l(i, a, K) → rd_entry0_sat_l(j, b, K) → rd_entry0_sat_l(a, b, f)) ∧
    (∀ i a X V c R, Formula.satisfies_isEmpty_iff(i) → Dj_at_d(Q, K, U, i, a, X, V, c, R) →
      esp_eq(a, D₀) ∧ esp_eq(X, X₀) ∧ esp_eq(V, U₀)) ∧
    (∀ i j a X V c R b Y W d S, KP.succ0_sat_l(j, i) → Dj_at_d(Q, K, U, i, a, X, V, c, R) →
      Dj_at_d(Q, K, U, j, b, Y, W, d, S) → ∃ f, It_map_d(G, i, j, f) ∧ Dj_succ_d(a, X, V, b, Y, W, f)) ∧
    (∀ j b Y W d S, Formula.satisfies_isLimitOrdinal_iff(j) → Dj_at_d(Q, K, U, j, b, Y, W, d, S) →
      ∃ l q g a u P, Dj_prefix_d(j, L, Q, G, K, U, l, q, g, a, u) ∧ Dj_limit_succ_d(j, l, q, g, a, b, Y, W, P) ∧
        (∀ i f, rd_entry0_sat_l(i, f, P) ↔ i ∈ j ∧ It_map_d(G, i, j, f)))⟫

structure Dj_history_d (k : M.Models KP) (D₀ X₀ U₀ α L Q G K U : M.Domain) : Prop where
  diagram : It_rel_diagram_d (kp_pair_l k) α L Q G
  linear : ∀ i, M.mem i α → ∀ j, M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L
  index_function : M.IsSetFunction (kp_pair_l k) K
  index_domain : M.IsDomainOf (kp_pair_l k) α K
  measure_function : M.IsSetFunction (kp_pair_l k) U
  measure_domain : M.IsDomainOf (kp_pair_l k) α U
  stages : ∀ i a X V c R, Dj_at_d Q K U i a X V c R →
    Dj_stage_d a X V ∧ ∃ A, Dj_stage_model_d (kp_pair_l k) X V c A R
  critical : ∀ i j f a b, It_map_d G i j f → Rd_entry_d i a K → Rd_entry_d j b K → Rd_entry_d a b f
  root : ∀ i a X V c R, (∀ x, ¬ M.mem x i) → Dj_at_d Q K U i a X V c R → a = D₀ ∧ X = X₀ ∧ V = U₀
  successor : ∀ i j a X V c R b Y W d S, M.SuccessorOf j i → Dj_at_d Q K U i a X V c R →
    Dj_at_d Q K U j b Y W d S → ∃ f, It_map_d G i j f ∧ Dj_succ_d a X V b Y W f
  limit : ∀ j b Y W d S, M.IsLimitOrdinal j → Dj_at_d Q K U j b Y W d S →
    ∃ l q g a u P, Dj_prefix_d j L Q G K U l q g a u ∧ Dj_limit_succ_d j l q g a b Y W P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i j ∧ It_map_d G i j f

theorem dj_history0_iff_l (k : M.Models KP) {D₀ X₀ U₀ α L Q G K U : M.Domain} :
    Dj_history0_d k D₀ X₀ U₀ α L Q G K U ↔ Dj_history_d k D₀ X₀ U₀ α L Q G K U := by
  constructor
  · rintro ⟨d, l, kf, kd, uf, ud, s, m, r, n, t⟩
    exact ⟨(it_rel_diagram0_iff_l k).mp d, l, kf, kd, uf, ud, fun i a X V c R hi =>
      ⟨dj_stage0_iff_l.mp (s i a X V c R hi).1, (s i a X V c R hi).2⟩, m, r, n, t⟩
  · intro h
    exact ⟨(it_rel_diagram0_iff_l k).mpr h.diagram, h.linear, h.index_function, h.index_domain,
      h.measure_function, h.measure_domain, fun i a X V c R hi =>
        ⟨dj_stage0_iff_l.mpr (h.stages i a X V c R hi).1, (h.stages i a X V c R hi).2⟩,
      h.critical, h.root, h.successor, h.limit⟩

theorem dj_history_read_l (k : M.Models KP) {n} (ρ : Env M n) (D₀ X₀ U₀ α L Q G K U : Term n) :
    Formula.satisfies ρ (dj_history_m D₀ X₀ U₀ α L Q G K U) ↔
      Dj_history_d k (D₀.eval ρ) (X₀.eval ρ) (U₀.eval ρ) (α.eval ρ) (L.eval ρ) (Q.eval ρ) (G.eval ρ) (K.eval ρ) (U.eval ρ) :=
  (dj_history_sat_l k ρ D₀ X₀ U₀ α L Q G K U).trans (dj_history0_iff_l k)

theorem Dj_history_d.at_l {k : M.Models KP} {D₀ X₀ U₀ α L Q G K U i : M.Domain}
    (h : Dj_history_d k D₀ X₀ U₀ α L Q G K U) (hi : M.mem i α) :
    ∃ a X V c R, Dj_at_d Q K U i a X V c R := by
  obtain_dep ⟨a, ia⟩ := (h.index_domain i).mp hi
  obtain_dep ⟨V, iv⟩ := (h.measure_domain i).mp hi
  obtain_dep ⟨c, ic⟩ := (h.diagram.model_domain i).mp hi
  obtain_dep ⟨X, R, sm⟩ := h.diagram.models i c ic
  exact ⟨a, X, V, c, R, ia, iv, ic, (smdl0_iff_l k).mpr sm⟩

theorem Dj_history_d.prefix_l {k : M.Models KP} {D₀ X₀ U₀ α L Q G K U β l q g a u : M.Domain}
    (h : Dj_history_d k D₀ X₀ U₀ α L Q G K U) (ob : M.IsOrdinal β) (sub : M.MemberSubset β α)
    (p : Dj_prefix_d β L Q G K U l q g a u) : Dj_history_d k D₀ X₀ U₀ β l q g a u := by
  have ⟨diag, linear⟩ := p.rel_diagram_l k h.diagram (fun i j hi hj => h.linear i hi j hj) ob sub
  have ki := p.2.2.2.2.1.domain_l k h.index_domain sub
  have at_old {i b X V c R} (st : Dj_at_d q a u i b X V c R) : Dj_at_d Q K U i b X V c R :=
    ⟨((p.2.2.2.2.1.2 i b).mp st.1).2, ((p.2.2.2.2.2.2 i V).mp st.2.1).2,
      ((p.2.2.1.2 i c).mp st.2.2.1).2, st.2.2.2⟩
  have arrows i j f := p.map_l k h.diagram.map_domain (i := i) (j := j) (f := f)
  refine ⟨diag, (fun i hi j hj => linear i j hi hj), p.2.2.2.2.1.function_l k h.index_function, ki,
    p.2.2.2.2.2.function_l k h.measure_function, p.2.2.2.2.2.domain_l k h.measure_domain sub,
    fun i b X V c R a => h.stages i b X V c R (at_old a), ?_,
    fun i b X V c R zero a => h.root i b X V c R zero (at_old a), ?_, ?_⟩
  · intro i j f b d hf ib jd
    balance [h.critical, ((arrows i j f).mp hf).2.2, ((p.2.2.2.2.1.2 i b).mp ib).2,
      ((p.2.2.2.2.1.2 j d).mp jd).2]
  · intro i j b X V c R d Y W e S ij si sj
    obtain_dep ⟨f, hf, next⟩ := h.successor i j b X V c R d Y W e S ij (at_old si) (at_old sj)
    exact ⟨f, (arrows i j f).mpr ⟨(ki i).mpr ⟨b, si.1⟩, (ki j).mpr ⟨d, sj.1⟩, hf⟩, next⟩
  · intro j b Y W d S oj sj
    obtain_dep ⟨l', q', g', a', u', P, pref, next, col⟩ := h.limit j b Y W d S oj (at_old sj)
    have hj := (ki j).mpr ⟨b, sj.1⟩
    have le : M.MemberSubset j β := fun i hi => ob.transitive j hj i hi
    refine ⟨l', q', g', a', u', P, p.factor_l k pref le, next, fun i f => ?_⟩
    exact (col i f).trans (and_congr_right fun hi => ((arrows i j f).trans
      ((and_iff_right (le i hi)).trans (and_iff_right hj))).symm)

end YesMetaZFC.SetTheory.InnerModel
