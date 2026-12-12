import YesMetaZFC.SetTheory.Combinatorics.CanjarBudget
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # Canjar 滤子递归的阶段记录与极限并 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_cof_row_d / ev_cof_row_m (r p B g) in M using I :=
  ⟪∃ u, OrderedPairConvention.Interpretation.satisfies_code_iff(r, p, u) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(u, B, g)⟫

set_predicate Ev_cof_at_d / ev_cof_at_m (F i p B g) in M using I :=
  ⟪∃ r, Formula.satisfies_orderedPairMem_iff(i, r, F) ∧ Ev_cof_row_d(r, p, B, g)⟫

set_predicate Ev_cof_next_d / ev_cof_next_m (ω N e Seed F r) in M using I :=
  ⟪∃ i p B g, Formula.satisfies_isDomain_iff(i, F) ∧ Ev_cof_row_d(r, p, B, g) ∧
    filter_sat_d(ω, p) ∧ Proper_d(p) ∧ Ev_free_d(ω, p) ∧ Ev_filter_basis_d(p, B) ∧ Ev_stage_budget_d(ω, i, B) ∧
    g ∈ N ∧ Ev_incr_d(g) ∧ Seed ⊆ p ∧
    (∀ j q L f, Ev_cof_at_d(F, j, q, L, f) → q ⊆ p ∧ Ev_mod_le_d(ω, p, f, g)) ∧
    (∀ f, Formula.satisfies_orderedPairMem_iff(i, f, e) → Ev_mod_le_d(ω, p, f, g))⟫

structure Ev_cof_stage_d (ω N e Seed F i p B g : M.Domain) : Prop where
  filter : IsFilter_d ω p
  proper : Proper_d p
  free : Ev_free_d I ω p
  basis : Ev_filter_basis_d p B
  budget : Ev_stage_budget_d I ω i B
  func : M.mem g N
  increasing : Ev_incr_d I g
  seed : M.MemberSubset Seed p
  previous : ∀ j q L f, M.mem j i → Ev_cof_at_d I F j q L f → M.MemberSubset q p ∧ Ev_mod_le_d I ω p f g
  visit : ∀ f, M.PairMember I i f e → Ev_mod_le_d I ω p f g

theorem ev_cof_code_l (p B g : M.Domain) : ∃ r, Ev_cof_row_d I r p B g := by
  obtain ⟨u, hu⟩ := I.total B g
  obtain ⟨r, hr⟩ := I.total p u
  exact ⟨r, u, hr, hu⟩

theorem ev_cof_row_eq_l {r p B g q L f} (a : Ev_cof_row_d I r p B g) (b : Ev_cof_row_d I r q L f) :
    p = q ∧ B = L ∧ g = f := by
  obtain ⟨u, ru, hu⟩ := a
  obtain ⟨v, rv, hv⟩ := b
  obtain ⟨rfl, rfl⟩ := I.injective ru rv
  exact ⟨rfl, I.injective hu hv⟩

theorem ev_cof_at_eq_l {F i p B g q L f} (hf : M.IsSetFunction I F)
    (a : Ev_cof_at_d I F i p B g) (b : Ev_cof_at_d I F i q L f) : p = q ∧ B = L ∧ g = f := by
  obtain ⟨r, ir, ra⟩ := a
  obtain ⟨s, is, rb⟩ := b
  exact ev_cof_row_eq_l I ra ((hf.2 i r s ir is).symm ▸ rb)

theorem ev_cof_index_l {F γ i p B g} (fd : M.IsDomainOf I γ F) (row : Ev_cof_at_d I F i p B g) : M.mem i γ := by
  obtain ⟨r, ir, _⟩ := row
  exact (fd i).mpr ⟨r, ir⟩

theorem ev_cof_read_l (h : M.Models ZF) {ω N e Seed F γ i p B g}
    (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F γ) (row : Ev_cof_at_d I F i p B g) :
    Ev_cof_stage_d I ω N e Seed F i p B g := by
  have hi := ev_cof_index_l I seq.1.2.2 row
  obtain ⟨r, ir, row⟩ := row
  obtain ⟨D, hd, j, p', B', g', dom, row', hp, proper, free, basis, budget, gn, incr, seed, before, visit⟩ := seq.2 i hi r ir
  have e := dom.eq h.1 (hd.isDomainOf seq.1.2.2 (seq.1.1.transitive i hi))
  subst j
  obtain ⟨rfl, rfl, rfl⟩ := ev_cof_row_eq_l I row row'
  exact ⟨hp, proper, free, basis, budget, gn, incr, seed,
    fun j q L f ji ⟨r, jr, row⟩ => before j q L f ⟨r, (hd.2 j r).mpr ⟨ji, jr⟩, row⟩, visit⟩

theorem ev_cof_at_l {ω N e Seed F γ i} (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F γ)
    (hi : M.mem i γ) : ∃ p B g, Ev_cof_at_d I F i p B g := by
  obtain ⟨r, ir⟩ := (seq.1.2.2 i).mp hi
  obtain ⟨_, _, _, p, B, g, _, row, _⟩ := seq.2 i hi r ir
  exact ⟨p, B, g, r, ir, row⟩

set_predicate Ev_cof_filter_union_d / ev_cof_filter_union_m (F Seed p) in M using I :=
  ⟪∀ T, T ∈ p ↔ T ∈ Seed ∨ ∃ i q B g, Ev_cof_at_d(F, i, q, B, g) ∧ T ∈ q⟫

private set_predicate Ev_cof_filter_at_d / ev_cof_filter_at_m (F Seed T) in M using I :=
  ⟪T ∈ Seed ∨ ∃ i q B g, Ev_cof_at_d(F, i, q, B, g) ∧ T ∈ q⟫

/-- 滤子的扩张链在极限处取实际并，保留对种子滤子的扩张。 -/
theorem ev_cof_filter_union_l (h : M.Models ZF) {ω N e Seed F γ} (init : IsFilter_d ω Seed)
    (proper : Proper_d Seed) (free : Ev_free_d I ω Seed)
    (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F γ) :
    ∃ p, IsFilter_d ω p ∧ Proper_d p ∧ Ev_free_d I ω p ∧ Ev_cof_filter_union_d I F Seed p := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 2 := {code := closedₛ (ev_cof_filter_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => F, fun _ => F⟩ : Env M 1).push Seed
  obtain ⟨p, hp⟩ := ZF.separation_exists_d h φ ρ P
  have read : Ev_cof_filter_union_d I F Seed p := fun T => by
    have sat : φ.denote ρ T ↔ Ev_cof_filter_at_d I F Seed T := readₛ ev_cof_filter_at_sat_l I ..
    refine (hp T).trans ((and_congr_right fun _ => sat).trans ⟨And.right, fun data => ⟨?_, data⟩⟩)
    exact (hP T).mpr (data.elim (init.1 T) (fun ⟨i, q, B, g, row, tq⟩ => (ev_cof_read_l I h seq row).filter.1 T tq))
  have one T (tp : M.mem T p) : ∃ q, IsFilter_d ω q ∧ Proper_d q ∧ Ev_free_d I ω q ∧ M.MemberSubset q p ∧ M.mem T q := by
    rcases (read T).mp tp with ts | ⟨i, q, B, g, row, tq⟩
    · exact ⟨Seed, init, proper, free, fun T ht => (read T).mpr (Or.inl ht), ts⟩
    · have data := ev_cof_read_l I h seq row
      exact ⟨q, data.filter, data.proper, data.free, fun T ht => (read T).mpr (Or.inr ⟨i, q, B, g, row, ht⟩), tq⟩
  have both X Y (xp : M.mem X p) (yp : M.mem Y p) : ∃ q, IsFilter_d ω q ∧ M.MemberSubset q p ∧ M.mem X q ∧ M.mem Y q := by
    rcases (read X).mp xp with xs | ⟨i, q, B, g, a, xq⟩ <;> rcases (read Y).mp yp with ys | ⟨j, q', B', g', b, yq⟩
    · exact ⟨Seed, init, fun T ht => (read T).mpr (Or.inl ht), xs, ys⟩
    · have data := ev_cof_read_l I h seq b
      exact ⟨q', data.filter, fun T ht => (read T).mpr (Or.inr ⟨j, q', B', g', b, ht⟩), data.seed X xs, yq⟩
    · have data := ev_cof_read_l I h seq a
      exact ⟨q, data.filter, fun T ht => (read T).mpr (Or.inr ⟨i, q, B, g, a, ht⟩), xq, data.seed Y ys⟩
    · have da := ev_cof_read_l I h seq a
      have db := ev_cof_read_l I h seq b
      rcases seq.1.1.compare_eq_l h.1 (ev_cof_index_l I seq.1.2.2 a) (ev_cof_index_l I seq.1.2.2 b) with rfl | ij | ji
      · exact ⟨q, da.filter, fun T ht => (read T).mpr (Or.inr ⟨i, q, B, g, a, ht⟩), xq,
          (ev_cof_at_eq_l I seq.1.2.1 a b).1.symm ▸ yq⟩
      · exact ⟨q', db.filter, fun T ht => (read T).mpr (Or.inr ⟨j, q', B', g', b, ht⟩),
          (db.previous i q B g ij a).1 X xq, yq⟩
      · exact ⟨q, da.filter, fun T ht => (read T).mpr (Or.inr ⟨i, q, B, g, a, ht⟩), xq,
          (da.previous j q' B' g' ji b).1 Y yq⟩
  refine ⟨p, ⟨?_, (read ω).mpr (Or.inl init.2.1), ?_, ?_⟩, ?_, ?_, read⟩
  · intro T tp
    obtain ⟨q, hq, _, _, _, ht⟩ := one T tp
    exact hq.1 T ht
  · intro T V tp tv vw
    obtain ⟨q, hq, _, _, sub, ht⟩ := one T tp
    balance [sub, hq.2.2.1]
  · intro X Y xp yp
    obtain ⟨q, hq, sub, hx, hy⟩ := both X Y xp yp
    exact (hq.2.2.2 X Y hx hy).imp fun T ⟨ht, rest⟩ => ⟨sub T ht, rest⟩
  · intro T tp
    obtain ⟨_, _, hq, _, _, ht⟩ := one T tp
    exact hq T ht
  · intro T tf tp
    obtain ⟨_, _, _, hq, _, ht⟩ := one T tp
    exact hq T tf ht

end YesMetaZFC.SetTheory.Combinatorics
