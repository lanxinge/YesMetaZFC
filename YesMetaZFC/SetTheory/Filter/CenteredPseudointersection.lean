import YesMetaZFC.SetTheory.Filter.CountablePseudointersection
import YesMetaZFC.SetTheory.Combinatorics.PositivePseudointersection

/-! # 保持强有限交性质的可数伪交 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fi_complement_d / fi_complement_m (ω A B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ ω ∧ x ∉ A⟫

/-- Rodrigues–Ynone 引理 2.5。给定中心族中的实际 ω 列，其伪交仍和原族的每个有限交无限相交。 -/
theorem fi_centered_pseudo_l (Z : M.Models ZFC) {ω P N d μ S f} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d)
    (hd : Ev_d_d I ω N d) (md : M.mem μ d) (mi : M.IsInfiniteCardinal I ω μ) (sm : M.CardinalLessOrEqual I S μ)
    (ff : M.IsSetFunctionFromTo I f ω S) (center : Fi_free_centered_d I ω ω S) :
    ∃ X, Sp_inf_d I ω X ∧ (∀ n A, M.PairMember I n A f → Fe_subset_d I ω X A) ∧
      ∀ T, Fi_finite_base_d I ω ω S T → ¬ Fe_orth_d I ω X T := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  obtain ⟨B, bb, bm⟩ := fi_finite_base_l I h hw mi sm
  let φ : BinarySchema 1 := {code := closedₛ (fi_complement_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat T D : φ.denote ρ T D ↔ Fi_complement_d ω T D := readₛ fi_complement_sat_l ..
  obtain ⟨g, gf, gr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := B) (target := P)
    (fun T _ => (KP.difference_exists_d K T ω).imp fun D dd => (sat T D).mpr dd)
    (fun T _ D E d e => h.1.eq_of_same_members D E (fun x =>
      (((sat T D).mp d) x).trans (((sat T E).mp e) x).symm))
    (fun T D _ td => (hP D).mpr (fun x xd => ((((sat T D).mp td) x).mp xd).1))
  obtain ⟨E, er⟩ := ZF.exists_range_of_setFunction h I gf.1 gf.2.1
  have gE : M.IsSetFunctionFromTo I g B E := ⟨gf.1, gf.2.1, fun T tb =>
    (gf.2.2 T tb).imp fun D td => ⟨(er D).mpr ⟨T, td.2⟩, td.2⟩⟩
  have size := ZF.ordinal_image_bound_l I h mi.1.1 bm gE
    (fun D de => ((er D).mp de).imp fun T td => ⟨gf.input_mem_of_pairMember td, td⟩)
  have compl {T D} (td : M.PairMember I T D g) : Fi_complement_d ω T D :=
    (sat T D).mp ((gr T D).mp td).2
  obtain ⟨C, cf, cr⟩ := fi_prefix_meets_l I h hP (f := f)
  have row {n A} (na : M.PairMember I n A C) := ((cr n A).mp na).2
  have base {n A} (na : M.PairMember I n A C) :=
    fi_prefix_base_l I h hw ff (cf.input_mem_of_pairMember na) (row na)
  have positive n A (na : M.PairMember I n A C) D (de : M.mem D E) : ¬ Fe_subset_d I ω A D := by
    obtain ⟨T, td⟩ := (er D).mp de
    obtain ⟨U, uu⟩ := KP.intersection_exists_d K A T
    have ui := center U (fi_finite_base_inter_l I h hw (base na) ((bb T).mp (gf.input_mem_of_pairMember td)) uu)
    rintro ⟨F, fin, sub⟩
    exact ui (ZF.finite_subset_l I h fin (fun x xu => (sub x ((uu x).mp xu).1).resolve_left
      (fun xd => (((compl td) x).mp xd).2 ((uu x).mp xu).2)))
  obtain ⟨X, xi, low, avoids⟩ := fe_positive_pseudo_l I Z hw hP hN dc hd md size cf
    (fun _ A na => center A (base na))
    (fun n m A B nm na mb => fi_prefix_desc_l I (wo.mem (cf.input_mem_of_pairMember mb)) nm (row na) (row mb))
    positive
  refine ⟨X, xi, fun n A na => ?_, fun T tb orth => ?_⟩
  · obtain ⟨m, mn, mw⟩ := hw.1.2 n (ff.input_mem_of_pairMember na)
    obtain ⟨B, _, mb⟩ := cf.2.2 m mw
    obtain ⟨F, fin, sub⟩ := low m B mb
    exact ⟨F, fin, fun x xx => (sub x xx).imp_left (fun xb => ((row mb x).mp xb).2 n mn.predecessor_mem A na)⟩
  · obtain ⟨D, _, td⟩ := gf.2.2 T ((bb T).mpr tb)
    obtain ⟨F, fin, cover⟩ := orth
    exact avoids D ((er D).mpr ⟨T, td⟩) ⟨F, fin, fun x xx =>
      (Classical.em (M.mem x T)).elim (fun xt => Or.inr (cover x xx xt))
        (fun xt => Or.inl (((compl td) x).mpr ⟨xi.1 x xx, xt⟩))⟩

end YesMetaZFC.SetTheory.FilterZF
