import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

/-! # Blass 的两个错位相邻区间合并 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Descriptive FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ev_round_start_d / ev_round_start_m (ω tag n) in M using I :=
  ⟪(Formula.satisfies_isEmpty_iff(tag) ∧ Gm_even_d(ω, n)) ∨
    (¬ Formula.satisfies_isEmpty_iff(tag) ∧ ¬ Gm_even_d(ω, n))⟫

private set_predicate Ev_round_label_d / ev_round_label_m (ω tag n k) in M using I :=
  ⟪k ∈ ω ∧ ((Formula.satisfies_extensionalEq_iff_eq(n, k) ∧
    (Ev_round_start_d(ω, tag, n) ∨ Formula.satisfies_isEmpty_iff(n))) ∨
    (Formula.satisfies_isSuccessor_iff(n, k) ∧ ¬ Ev_round_start_d(ω, tag, n)))⟫

private theorem ev_round_l (h : M.Models ZF) {ω} (hw : M.IsOmega ω) (tag : M.Domain) :
    ∃ r, M.IsSetFunctionFromTo I r ω ω ∧ Fi_finite_to_one_d I ω r ∧
      ∀ n k, M.PairMember I n k r ↔ M.mem n ω ∧ Ev_round_label_d I ω tag n k := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  let φ : BinarySchema 2 := {code := closedₛ (ev_round_label_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push tag
  have sat n k : φ.denote ρ n k ↔ Ev_round_label_d I ω tag n k := readₛ ev_round_label_sat_l I h.1 ..
  obtain ⟨r, rf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := ω) (by
    intro n nw
    classical
    by_cases yes : Ev_round_start_d I ω tag n
    · exact ⟨n, (sat n n).mpr ⟨nw, Or.inl ⟨rfl, Or.inl yes⟩⟩⟩
    · by_cases ne : ∃ i, M.mem i n
      · obtain ⟨i, iw, ni⟩ := hw.exists_predecessor_of_mem_of_nonempty h nw ne
        exact ⟨i, (sat n i).mpr ⟨iw, Or.inr ⟨ni, yes⟩⟩⟩
      · exact ⟨n, (sat n n).mpr ⟨nw, Or.inl ⟨rfl, Or.inr (fun x hx => ne ⟨x, hx⟩)⟩⟩⟩)
    (fun n _ k j hk hj => by
      obtain ⟨kw, hk⟩ := (sat n k).mp hk
      obtain ⟨_, hj⟩ := (sat n j).mp hj
      rcases hk with ⟨rfl, yes⟩ | ⟨nk, no⟩ <;> rcases hj with ⟨eq, yes'⟩ | ⟨nj, no'⟩
      · exact eq
      · exact (yes.elim no' (fun emp => emp j nj.predecessor_mem)).elim
      · exact (yes'.elim no (fun emp => emp k nk.predecessor_mem)).elim
      · exact Structure.SuccessorOf.predecessor_eq h.1 (o.mem kw) nk nj)
    (fun n k _ hk => ((sat n k).mp hk).1)
  have rr n k : M.PairMember I n k r ↔ M.mem n ω ∧ Ev_round_label_d I ω tag n k :=
    (read n k).trans (and_congr_right fun _ => sat n k)
  refine ⟨r, rf, fun k B hB => ?_, rr⟩
  classical
  by_cases ne : ∃ n, M.mem n B
  · obtain ⟨n, hn⟩ := ne
    have kw := rf.output_mem_of_pairMember ((hB n).mp hn)
    obtain ⟨j, jk, jw⟩ := hw.1.2 k kw
    obtain ⟨l, lj, lw⟩ := hw.1.2 j jw
    refine ⟨l, lw, ZF.exists_inclusionInjection h I (fun x hx => ?_)⟩
    rcases ((rr x k).mp ((hB x).mp hx)).2.2 with ⟨rfl, _⟩ | ⟨xk, _⟩
    · exact (lj x).mpr (Or.inl jk.predecessor_mem)
    · exact (xk.eq h.1 jk).symm ▸ lj.predecessor_mem
  · exact ZF.finite_empty_l I h hw (fun n hn => ne ⟨n, hn⟩)

set_predicate Ev_adjacent_rounds_d / ev_adjacent_rounds_m (ω h p q) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p, ω, ω) ∧ Fi_finite_to_one_d(ω, p) ∧
    Formula.satisfies_isFunctionFromTo_iff(q, ω, ω) ∧ Fi_finite_to_one_d(ω, q) ∧
    ∀ x y b, y ∈ ω → Ev_ord_le_d(x, y) → Formula.satisfies_orderedPairMem_iff(x, b, h) → Ev_ord_le_d(y, b) →
      (∃ n, Formula.satisfies_orderedPairMem_iff(x, n, p) ∧ Formula.satisfies_orderedPairMem_iff(y, n, p)) ∨
      ∃ n, Formula.satisfies_orderedPairMem_iff(x, n, q) ∧ Formula.satisfies_orderedPairMem_iff(y, n, q)⟫

theorem ev_finite_to_one_comp_l (h : M.Models ZF) {ω f g p} (hw : M.IsOmega ω)
    (ff : M.IsSetFunctionFromTo I f ω ω) (gf : M.IsSetFunctionFromTo I g ω ω)
    (ffo : Fi_finite_to_one_d I ω f) (gfo : Fi_finite_to_one_d I ω g)
    (read : ∀ x y, M.PairMember I x y p ↔ M.mem x ω ∧ ∃ j, M.PairMember I x j f ∧ M.PairMember I j y g) :
    Fi_finite_to_one_d I ω p := by
  intro y A ha
  obtain ⟨Y, hY⟩ := KP.exists_singleton (ZF.modelsKP h) y
  obtain ⟨B, hB⟩ := fe_pull_exists_l I h gf Y
  have by' : Fi_fiber_d I g y B := fun j => (hB j).trans ⟨fun ⟨x, hy, jx⟩ => (hY x).mp hy ▸ jx,
    fun jy => ⟨y, (hY y).mpr rfl, jy⟩⟩
  have pull : Fe_pull_d I f B A := fun x => (ha x).trans ((read x y).trans ⟨
    fun ⟨_, j, xj, jy⟩ => ⟨j, (by' j).mpr jy, xj⟩, fun ⟨j, hj, xj⟩ =>
      ⟨ff.input_mem_of_pairMember xj, j, xj, (by' j).mp hj⟩⟩)
  balance [fi_finite_pull_l, gfo]

/-- 分别合并 (0,1),(2,3),… 与 (1,2),(3,4),…，保留未合并的第零块。 -/
theorem ev_adjacent_rounds_l (Z : M.Models ZFC) {ω h} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I h ω ω) : ∃ p q, Ev_adjacent_rounds_d I ω h p q := by
  let z := ZFC.models_zf_l Z
  obtain ⟨a, ha⟩ := ev_boundaries_l I Z hw hf
  obtain ⟨b, bf, finite, block⟩ := ev_block_index_l I z hw ha
  obtain ⟨zero, hz, zw⟩ := hw.1.1
  obtain ⟨one, zo, _⟩ := hw.1.2 zero zw
  have no (h : ∀ x, ¬ M.mem x one) : False := h zero zo.predecessor_mem
  obtain ⟨r, rf, fr, rr⟩ := ev_round_l I z hw zero
  obtain ⟨s, sf, fs, ss⟩ := ev_round_l I z hw one
  obtain ⟨p, pf, pr⟩ := ZF.exists_compositionFunction z I bf rf
  obtain ⟨q, qf, qr⟩ := ZF.exists_compositionFunction z I bf sf
  refine ⟨p, q, pf, ev_finite_to_one_comp_l I z hw bf rf finite fr pr,
    qf, ev_finite_to_one_comp_l I z hw bf sf finite fs qr, ?_⟩
  intro x y v yw xy xv yv
  obtain ⟨n, nw, xn⟩ := bf.2.2 x (hf.input_mem_of_pairMember xv)
  obtain ⟨m, mw, ym⟩ := bf.2.2 y yw
  have bx := (block x n).mp xn
  have by' := (block y m).mp ym
  rcases ev_block_window_l I z hw ha xy xv yv bx.2 by'.2 with eq | nm
  · subst m
    obtain ⟨k, _, nk⟩ := rf.2.2 n nw
    exact Or.inl ⟨k, (pr x k).mpr ⟨bx.1, n, xn, nk⟩, (pr y k).mpr ⟨yw, n, ym, nk⟩⟩
  · classical
    by_cases even : Gm_even_d I ω n
    · have notm : ¬ Gm_even_d I ω m := fun hm => ((gm_even_successor_l I z hw nw nm).mp hm) even
      have rn := (rr n n).mpr ⟨nw, nw, Or.inl ⟨rfl, Or.inl (Or.inl ⟨hz, even⟩)⟩⟩
      have rm := (rr m n).mpr ⟨mw, nw, Or.inr ⟨nm, fun h => h.elim (fun h => notm h.2) (fun h => h.1 hz)⟩⟩
      exact Or.inl ⟨n, (pr x n).mpr ⟨bx.1, n, xn, rn⟩, (pr y n).mpr ⟨yw, m, ym, rm⟩⟩
    · have em := (gm_even_successor_l I z hw nw nm).mpr even
      have sn := (ss n n).mpr ⟨nw, nw, Or.inl ⟨rfl, Or.inl (Or.inr ⟨no, even⟩)⟩⟩
      have sm := (ss m n).mpr ⟨mw, nw, Or.inr ⟨nm, fun h => h.elim (fun h => no h.1) (fun h => h.2 em)⟩⟩
      exact Or.inr ⟨n, (qr x n).mpr ⟨bx.1, n, xn, sn⟩, (qr y n).mpr ⟨yw, m, ym, sm⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
