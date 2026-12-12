import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagram

/-! # 单测度迭代阶段列的实际前缀

载体、测度与测度序数列按阶段限制，箭头表按截短后的序关系限制。
较短前缀可以从原图或任一包含它的中间前缀读取，所得集合完全相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Dj_restr_d / dj_restr_m (T D R) in M :=
  ⟪(∀ p ∈ R, ∃ x y, kpair_sat_l(p, x, y)) ∧
    (∀ x y, rd_entry0_sat_l(x, y, R) ↔ x ∈ D ∧ rd_entry0_sat_l(x, y, T))⟫

theorem Dj_restr_d.unique_l (k : M.Models KP) {T D R S : M.Domain}
    (h : Dj_restr_d T D R) (g : Dj_restr_d T D S) : R = S :=
  Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l k) k.1 h.1 g.1
    (fun x y => (h.2 x y).trans (g.2 x y).symm)

theorem Dj_restr_d.function_l (k : M.Models KP) {T D R : M.Domain} (h : Dj_restr_d T D R)
    (hf : M.IsSetFunction (kp_pair_l k) T) : M.IsSetFunction (kp_pair_l k) R :=
  ⟨h.1, fun x y z hy hz => hf.2 x y z ((h.2 x y).mp hy).2 ((h.2 x z).mp hz).2⟩

theorem Dj_restr_d.domain_l (k : M.Models KP) {T D R E : M.Domain} (h : Dj_restr_d T D R)
    (ht : M.IsDomainOf (kp_pair_l k) E T) (sub : M.MemberSubset D E) : M.IsDomainOf (kp_pair_l k) D R := by
  intro x
  exact ⟨fun hx => ((ht x).mp (sub x hx)).imp fun y hy => (h.2 x y).mpr ⟨hx, hy⟩,
    fun ⟨y, hy⟩ => ((h.2 x y).mp hy).1⟩

set_predicate Dj_prefix_d / dj_prefix_m (β L Q G K U l q g a u) in M :=
  ⟪(∀ p ∈ l, ∃ i j, kpair_sat_l(p, i, j)) ∧
    (∀ i j, rd_entry0_sat_l(i, j, l) ↔ i ∈ β ∧ j ∈ β ∧ rd_entry0_sat_l(i, j, L)) ∧
    Dj_restr_d(Q, β, q) ∧ Dj_restr_d(G, l, g) ∧ Dj_restr_d(K, β, a) ∧ Dj_restr_d(U, β, u)⟫

theorem dj_prefix_exists_l (Z : M.Models ZF) (β L Q G K U : M.Domain) : ∃ l q g a u, Dj_prefix_d β L Q G K U l q g a u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  obtain_dep ⟨l, hl⟩ := rw_rel_exists_l k φ ⟨fun _ => L, fun _ => L⟩ β
  obtain_dep ⟨q, hq⟩ := ZF.exists_restriction Z I Q β
  obtain_dep ⟨g, hg⟩ := ZF.exists_restriction Z I G l
  obtain_dep ⟨a, ha⟩ := ZF.exists_restriction Z I K β
  obtain_dep ⟨u, hu⟩ := ZF.exists_restriction Z I U β
  refine ⟨l, q, g, a, u, ?_, ?_, hq, hg, ha, hu⟩
  · intro p hp
    obtain_dep ⟨i, _, j, _, pair, _⟩ := (hl p).mp hp
    exact ⟨i, j, pair⟩
  · intro i j
    exact (hl.entry_l k).trans (and_congr_right fun _ => and_congr_right fun _ => by
      simp only [φ, schema_read, rd_entry0_sat_l k.1]; rfl)

theorem Dj_prefix_d.order_subset_l (k : M.Models KP) {β L Q G K U l q g a u : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) : M.MemberSubset l L := by
  intro r hr
  obtain_dep ⟨i, j, ij⟩ := p.1 r hr
  obtain_dep ⟨s, sj, hs⟩ := ((p.2.1 i j).mp ⟨r, ij, hr⟩).2.2
  exact kpair_unique_l M k.1 sj ij ▸ hs

theorem Dj_prefix_d.map_l (k : M.Models KP) {β L Q G K U l q g a u i j f : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) (hg : M.IsDomainOf (kp_pair_l k) L G) :
    It_map_d g i j f ↔ M.mem i β ∧ M.mem j β ∧ It_map_d G i j f := by
  constructor
  · rintro ⟨r, ij, rf⟩
    have ⟨hr, rG⟩ := (p.2.2.2.1.2 r f).mp rf
    have ⟨hi, hj, _⟩ := (p.2.1 i j).mp ⟨r, ij, hr⟩
    exact ⟨hi, hj, r, ij, rG⟩
  · rintro ⟨hi, hj, r, ij, rf⟩
    obtain_dep ⟨s, sj, hs⟩ := (p.2.1 i j).mpr ⟨hi, hj, r, ij, (hg r).mpr ⟨f, rf⟩⟩
    exact ⟨r, ij, (p.2.2.2.1.2 r f).mpr ⟨kpair_unique_l M k.1 sj ij ▸ hs, rf⟩⟩

theorem Dj_prefix_d.unique_l (k : M.Models KP) {β L Q G K U l q g a u l' q' g' a' u' : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) (p' : Dj_prefix_d β L Q G K U l' q' g' a' u') :
    l = l' ∧ q = q' ∧ g = g' ∧ a = a' ∧ u = u' := by
  have eq : l = l' := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l k) k.1 p.1 p'.1
    fun i j => (p.2.1 i j).trans (p'.2.1 i j).symm
  subst l'
  exact ⟨rfl, p.2.2.1.unique_l k p'.2.2.1, p.2.2.2.1.unique_l k p'.2.2.2.1,
    p.2.2.2.2.1.unique_l k p'.2.2.2.2.1, p.2.2.2.2.2.unique_l k p'.2.2.2.2.2⟩

theorem Dj_prefix_d.factor_l (k : M.Models KP) {β γ L Q G K U l q g a u l' q' g' a' u' : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) (p' : Dj_prefix_d γ L Q G K U l' q' g' a' u')
    (sub : M.MemberSubset γ β) : Dj_prefix_d γ l q g a u l' q' g' a' u' := by
  have order i j : Rd_entry_d i j l' ↔ M.mem i γ ∧ M.mem j γ ∧ Rd_entry_d i j l :=
    (p'.2.1 i j).trans (and_congr_right fun hi => and_congr_right fun hj =>
      ((p.2.1 i j).trans ((and_iff_right (sub i hi)).trans (and_iff_right (sub j hj)))).symm)
  have incl r (hr : M.mem r l') : M.mem r l := by
    obtain_dep ⟨i, j, pair⟩ := p'.1 r hr
    obtain_dep ⟨s, tag, hs⟩ := ((order i j).mp ⟨r, pair, hr⟩).2.2
    exact kpair_unique_l M k.1 tag pair ▸ hs
  have restrict {T S R b d : M.Domain} (a : Dj_restr_d T b S) (a' : Dj_restr_d T d R)
      (lt : M.MemberSubset d b) : Dj_restr_d S d R :=
    ⟨a'.1, fun x y => (a'.2 x y).trans (and_congr_right fun hx => ((a.2 x y).trans (and_iff_right (lt x hx))).symm)⟩
  exact ⟨p'.1, order, restrict p.2.2.1 p'.2.2.1 sub, restrict p.2.2.2.1 p'.2.2.2.1 incl,
    restrict p.2.2.2.2.1 p'.2.2.2.2.1 sub, restrict p.2.2.2.2.2 p'.2.2.2.2.2 sub⟩

theorem Dj_prefix_d.rel_diagram_l (k : M.Models KP) {α β L Q G K U l q g a u : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) (h : It_rel_diagram_d (kp_pair_l k) α L Q G)
    (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L)
    (ob : M.IsOrdinal β) (sub : M.MemberSubset β α) :
    It_rel_diagram_d (kp_pair_l k) β l q g ∧ (∀ i j, M.mem i β → M.mem j β → Rd_entry_d i j l ∨ Rd_entry_d j i l) := by
  let I := kp_pair_l k
  have later i j (hi : M.mem i α) (hj : M.mem j α) (ij : i = j ∨ M.mem i j) : Rd_entry_d i j L := by
    rcases ij with rfl | ij
    · exact h.order.refl i hi
    · rcases linear i j hi hj with f | g
      · exact f
      · rcases h.order.forward j i g with rfl | ji
        · exact (KP.mem_irrefl_d k _ ij).elim
        · exact (KP.mem_irrefl_d k _ ((h.order.ordinal.mem hi).transitive j ji i ij)).elim
  obtain_dep ⟨l₀, order, lin, _⟩ := it_linear_order_l k ob
  have eq : l₀ = l := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) k.1 order.relation p.1 fun i j =>
    (lin i j).trans ((p.2.1 i j).trans (and_congr_right fun hi => and_congr_right fun hj =>
      ⟨h.order.forward i j, later i j (sub i hi) (sub j hj)⟩)).symm
  subst l₀
  have maps i j f := p.map_l k h.map_domain (i := i) (j := j) (f := f)
  have oldQ i c (ic : Rd_entry_d i c q) := ((p.2.2.1.2 i c).mp ic).2
  refine ⟨⟨order, p.2.2.1.function_l k h.model_function, p.2.2.1.domain_l k h.model_domain sub,
    fun i c ic => h.models i c (oldQ i c ic), p.2.2.2.1.function_l k h.map_function,
    p.2.2.2.1.domain_l k h.map_domain (p.order_subset_l k), ?_, ?_, ?_⟩, ?_⟩
  · intro i j f c X R d Y S hf ic jd mx my
    balance [h.relation, ((maps i j f).mp hf).2.2, oldQ]
  · exact fun i f hf => h.identity i f ((maps i i f).mp hf).2.2
  · exact fun i j k f g v hf hg hv => h.comp i j k f g v ((maps i j f).mp hf).2.2
      ((maps j k g).mp hg).2.2 ((maps i k v).mp hv).2.2
  · intro i j hi hj
    exact (linear i j (sub i hi) (sub j hj)).imp (fun h => (p.2.1 i j).mpr ⟨hi, hj, h⟩)
      (fun h => (p.2.1 j i).mpr ⟨hj, hi, h⟩)

end YesMetaZFC.SetTheory.InnerModel
