import YesMetaZFC.SetTheory.Combinatorics.Pseudointersection
import YesMetaZFC.SetTheory.Combinatorics.NextPoint
import YesMetaZFC.SetTheory.Combinatorics.Dominating
import YesMetaZFC.SetTheory.Combinatorics.Distributivity
import YesMetaZFC.SetTheory.DependentChoice

/-! # 小生成族之外的正伪交 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fe_pos_at_d / fe_pos_at_m (C B n x) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(n, A, C) ∧ x ∈ A ∧ x ∉ B ∧ n ∈ x ∧
    ∀ y ∈ A, y ∉ B → n ∈ y → y ∉ x⟫

private set_predicate Fe_pos_func_d / fe_pos_func_m (C B f) in M using I :=
  ⟪∀ n x, Formula.satisfies_orderedPairMem_iff(n, x, f) → Fe_pos_at_d(C, B, n, x)⟫

private set_predicate Fe_pos_diag_d / fe_pos_diag_m (C g x) in M using I :=
  ⟪∃ n A b, Formula.satisfies_orderedPairMem_iff(n, A, C) ∧
    Formula.satisfies_orderedPairMem_iff(n, b, g) ∧ n ∈ x ∧ x ∈ A ∧ x ∈ b⟫

/-- Rodrigues–Ynone 引理 2.4 的生成族形式。对每个生成元取最小逃逸函数，再用不被支配的截断取并。 -/
theorem fe_positive_pseudo_l (Z : M.Models ZFC) {ω P N d α C E} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d)
    (hd : Ev_d_d I ω N d) (ad : M.mem α d) (size : M.CardinalLessOrEqual I E α)
    (cf : M.IsSetFunctionFromTo I C ω P) (inf : ∀ i A, M.PairMember I i A C → ¬ Finite_d I ω A)
    (dec : ∀ i j A B, M.mem i j → M.PairMember I i A C → M.PairMember I j B C → M.MemberSubset B A)
    (pos : ∀ i A, M.PairMember I i A C → ∀ B, M.mem B E → ¬ Fe_subset_d I ω A B) :
    ∃ X, Sp_inf_d I ω X ∧ (∀ i A, M.PairMember I i A C → Fe_subset_d I ω X A) ∧
      ∀ B, M.mem B E → ¬ Fe_subset_d I ω X B := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  by_cases ne : ∃ B, M.mem B E
  · let φ : BinarySchema 1 := {code := closedₛ (fe_pos_func_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
    have sat B f : φ.denote ρ B f ↔ Fe_pos_func_d I C B f := readₛ fe_pos_func_sat_l I ..
    obtain ⟨F, ff, fr⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := E) (Y := N) (fun B be => by
      let ψ : BinarySchema 2 := {code := closedₛ (fe_pos_at_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
      let η := ρ.push B
      have read n x : ψ.denote η n x ↔ Fe_pos_at_d I C B n x := readₛ fe_pos_at_sat_l I ..
      have sub {n x} (nx : Fe_pos_at_d I C B n x) : M.mem x ω := by
        obtain ⟨A, na, xa, _⟩ := nx
        exact (hP A).mp (cf.output_mem_of_pairMember na) x xa
      obtain ⟨f, fn, edges⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := ω) (target := ω)
        (fun n nw => by
          obtain ⟨A, ap, na⟩ := cf.2.2 n nw
          obtain ⟨D, dd⟩ := KP.difference_exists_d K B A
          obtain ⟨x, xd, nx, least⟩ := bg_next_l I h hw (fun y yd => (hP A).mp ap y ((dd y).mp yd).1)
            (fun fin => pos n A na B be ((fe_subset_iff_diff_l I h dd).mpr fin)) n nw
          exact ⟨x, (read n x).mpr ⟨A, na, ((dd x).mp xd).1, ((dd x).mp xd).2, nx,
            fun y ya yb ny => least y ((dd y).mpr ⟨ya, yb⟩) ny⟩⟩)
        (fun n _ x y nx ny => by
          have xw := sub ((read n x).mp nx)
          have yw := sub ((read n y).mp ny)
          obtain ⟨A, na, xa, xb, nlt, xm⟩ := (read n x).mp nx
          obtain ⟨A', na', ya, yb, nlt', ym⟩ := (read n y).mp ny
          have eq := cf.1.2 n A A' na na'
          subst A'
          exact (wo.compare_eq_l h.1 xw yw).elim id (fun e =>
            (e.elim (ym x xa xb nlt) (xm y ya yb nlt')).elim))
        (fun n x _ nx => sub ((read n x).mp nx))
      exact ⟨f, (hN f).mpr fn, (sat B f).mpr (fun n x nx => (read n x).mp ((edges n x).mp nx).2)⟩)
    obtain ⟨S, sr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
    have fS : M.IsSetFunctionFromTo I F E S := ⟨ff.1, ff.2.1, fun B be =>
      (ff.2.2 B be).imp fun f bf => ⟨(sr f).mpr ⟨B, bf.2⟩, bf.2⟩⟩
    have small := ZF.ordinal_image_bound_l I h (dc.1.mem ad) size fS
      (fun f fs => ((sr f).mp fs).imp fun B bf => ⟨ff.input_mem_of_pairMember bf, bf⟩)
    obtain ⟨g, gn, escape⟩ := ev_not_dominating_l I hd ad (fun f fs =>
      ((sr f).mp fs).elim fun _ bf => ff.output_mem_of_pairMember bf) small
    have gf := (hN g).mp gn
    let χ : UnarySchema 2 := {code := closedₛ (fe_pos_diag_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let ξ := ρ.push g
    have diag x : χ.denote ξ x ↔ Fe_pos_diag_d I C g x := readₛ fe_pos_diag_sat_l I ..
    obtain ⟨X, xx⟩ := ZF.separation_exists_d h χ ξ ω
    have xw : M.MemberSubset X ω := fun x hx => ((xx x).mp hx).1
    have large B (be : M.mem B E) : ¬ Fe_subset_d I ω X B := by
      intro sub
      obtain ⟨n, nw, tail⟩ := (fe_subset_tail_l I h hw xw).mp sub
      obtain ⟨f, fn, bf⟩ := ff.2.2 B be
      have f' := (hN f).mp fn
      apply escape f ((sr f).mpr ⟨B, bf⟩)
      refine ⟨n, nw, fun i iw ni a b iga ifb => ?_⟩
      rcases wo.compare_eq_l h.1 (gf.output_mem_of_pairMember iga) (f'.output_mem_of_pairMember ifb) with eq | le | lt
      · exact Or.inr eq
      · exact Or.inl le
      · obtain ⟨A, ia, ba, bb, ib, _⟩ := (sat B f).mp (fr B f bf) i b ifb
        have bw := f'.output_mem_of_pairMember ifb
        have nb : ¬ M.mem b n := fun bn => ni ((wo.mem nw).transitive b bn i ib)
        exact (bb (tail b ((xx b).mpr ⟨bw, (diag b).mpr ⟨i, A, a, ia, iga, ib, ba, lt⟩⟩) nb)).elim
    refine ⟨X, ⟨xw, fun fin => ?_⟩, fun n A na => ?_, large⟩
    · obtain ⟨B, be⟩ := ne
      exact large B be ⟨X, fin, fun _ x => Or.inr x⟩
    · obtain ⟨k, kw, bound⟩ := fe_prefix_bound_l I h hw (cf.input_mem_of_pairMember na) gf
      refine (fe_subset_tail_l I h hw xw).mpr ⟨k, kw, fun x xX nx => ?_⟩
      obtain ⟨i, B, b, ib, ig, ix, xb, lt⟩ := (diag x).mp ((xx x).mp xX).2
      rcases wo.compare_eq_l h.1 (cf.input_mem_of_pairMember ib) (cf.input_mem_of_pairMember na) with eq | lt' | gt
      · subst i
        exact cf.1.2 n B A ib na ▸ xb
      · exact (nx ((wo.mem kw).transitive b (bound i b lt' ig) x lt)).elim
      · balance [dec]
  · obtain ⟨X, xw, xi, lower⟩ := fe_pseudointersection_l I h hw hP cf inf dec
    exact ⟨X, ⟨xw, xi⟩, lower, fun B be => (ne ⟨B, be⟩).elim⟩

end YesMetaZFC.SetTheory.Combinatorics
