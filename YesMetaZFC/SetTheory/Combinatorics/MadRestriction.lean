import YesMetaZFC.SetTheory.Combinatorics.FinitePreimage
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! # 把 MAD 族限制到无限自然数子集 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fe_a_lower_d / fe_a_lower_m (ω κ) in M using I :=
  ⟪∀ A, Fe_mad_d(ω, A) → Formula.satisfies_cardinalLessOrEqual_iff(κ, A)⟫

set_predicate Fe_mad_hits_d / fe_mad_hits_m (ω A W H) in M using I :=
  ⟪∀ a, a ∈ H ↔ a ∈ A ∧ ¬ Fe_orth_d(ω, W, a)⟫

private set_predicate Fe_hits_at_d / fe_hits_at_m (ω W a) in M using I :=
  ⟪¬ Fe_orth_d(ω, W, a)⟫

private set_predicate Fe_pre_family_d / fe_pre_family_m (f H T) in M using I :=
  ⟪∃ a ∈ H, Fe_pull_d(f, a, T)⟫

/-- 各个非有限限制沿 ω 到 W 的双射拉回后，构成等势的极大几乎不交族。 -/
theoremₛ fe_mad_restrict_l (h : M.Models ZF) {ω A W H} (hw : M.IsOmega ω) (mad : Fe_mad_d I ω A)
    (ww : M.MemberSubset W ω) (wi : ¬ Finite_d I ω W) (hit : Fe_mad_hits_d I ω A W H)
    (inf : ¬ Finite_d I ω H) : ∃ T, Fe_mad_d I ω T ∧ M.Equinumerous I H T := by
  let K := ZF.modelsKP h
  obtain ⟨f, hf⟩ := sp_infinite_omega_l I h hw ww wi
  obtainₛ g, hg, swap := ⟪invₛ(f)⟫ via hf
  have inv i x : M.PairMember I x i g ↔ M.PairMember I i x f := swap x i
  have forward {a U} (row : Fe_pull_d I f a U) : M.MemberSubset U ω := fun i hi =>
    ((row i).mp hi).elim fun x ⟨_, ix⟩ => hf.1.1.input_mem_of_pairMember ix
  have cut {a U} (row : Fe_pull_d I f a U) : ∃ B, M.MemberSubset B W ∧ Fe_pull_d I g U B ∧
      ∀ x, M.mem x B ↔ M.mem x a ∧ M.mem x W := by
    obtainₛ B, hb := ⟪z ∈ a | z ∈ W⟫
    have sub : M.MemberSubset B W := fun x hx => ((hb x).mp hx).2
    have bu : Fe_pull_d I f B U := fun i => (row i).trans ⟨fun ⟨x, hx, ix⟩ =>
      ⟨x, (hb x).mpr ⟨hx, hf.1.1.output_mem_of_pairMember ix⟩, ix⟩,
      fun ⟨x, hx, ix⟩ => ⟨x, ((hb x).mp hx).1, ix⟩⟩
    exact ⟨B, sub, by balance [fe_pull_inverse_l] , hb⟩
  have nonfin {a U} (ha : M.mem a H) (row : Fe_pull_d I f a U) : ¬ Finite_d I ω U := by
    intro uf
    obtain ⟨B, _, gb, hb⟩ := cut row
    obtain ⟨F, ff, cover⟩ := fe_pull_orth_l I h hg.1 gb gb ⟨U, uf, fun _ hx _ => hx⟩
    exact ((hit a).mp ha).2 ⟨F, ff, fun x xw xa => by
      have xb := (hb x).mpr ⟨xa, xw⟩
      exact cover x xb xb⟩
  obtainₛ P, hP := ⟪𝒫(ω)⟫
  obtainₛ T, family := ⟪U ∈ P | Fe_pre_family_d(f, H, U)⟫ using I
  obtainₛ v, hv, read := ⟪a ∈ H ↦ U ∈ T | Fe_pull_d(f, a, U)⟫ using I
  case total => exact fun a _ => fe_pull_exists_l I h hf.1.1 a
  case unique => exact fun a _ U V hu hv => h.1.eq_of_same_members U V (fun i => (hu i).trans (hv i).symm)
  case bound => exact fun a U ha hu => (family U).mpr ⟨(hP U).mpr (forward hu), a, ha, hu⟩
  have bv : M.IsSetBijectionFromTo I v H T := by
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · intro a b U av bv
      obtain ⟨ha, ar⟩ := (read a U).mp av
      obtain ⟨hb, br⟩ := (read b U).mp bv
      apply Classical.byContradiction
      intro ne
      have orth := mad.2.1.2 a ((hit a).mp ha).1 b ((hit b).mp hb).1 ne
      obtain ⟨V, vf, hh⟩ := fe_pull_orth_l I h hf.1 ar br orth
      exact nonfin ha ar (ZF.finite_subset_l I h vf (fun x hx => hh x hx hx))
    · intro U hu
      obtain ⟨_, a, ha, hr⟩ := (family U).mp hu
      exact ⟨a, ha, (read a U).mpr ⟨ha, hr⟩⟩
  refine ⟨T, ⟨?_, ⟨?_, ?_⟩, ?_⟩, v, bv⟩
  · rintro ⟨n, hn, g, hg⟩
    exact inf ⟨n, hn, ZF.exists_compositionInjection h I bv.1 hg⟩
  · intro U hu
    obtain ⟨_, a, ha, hr⟩ := (family U).mp hu
    exact ⟨forward hr, nonfin ha hr⟩
  · intro U hu V hv ne
    obtain ⟨_, a, ha, ar⟩ := (family U).mp hu
    obtain ⟨_, b, hb, br⟩ := (family V).mp hv
    have ab : a ≠ b := fun e => ne (h.1.eq_of_same_members U V (fun i => (ar i).trans ((e.symm ▸ br : Fe_pull_d I f a V) i).symm))
    balance [fe_pull_orth_l, mad.2.1.2, ((hit a).mp ha).1, ((hit b).mp hb).1, hf.1]
  · intro Y yw yi
    obtain ⟨Z, hz⟩ := fe_pull_exists_l I h hg.1.1 Y
    have zw : M.MemberSubset Z W := fun x hx => ((hz x).mp hx).elim fun i ⟨_, xi⟩ => hg.1.1.input_mem_of_pairMember xi
    have fy : Fe_pull_d I f Z Y := fe_pull_inverse_l I hg (fun x i => (inv i x).symm) yw hz
    have zi : ¬ Finite_d I ω Z := by
      intro zf
      obtain ⟨E, ef, cover⟩ := fe_pull_orth_l I h hf.1 fy fy ⟨Z, zf, fun _ hx _ => hx⟩
      exact yi (ZF.finite_subset_l I h ef (fun x hx => cover x hx hx))
    obtain ⟨a, ha, no⟩ := mad.2.2 Z (fun x hx => ww x (zw x hx)) zi
    have ah := (hit a).mpr ⟨ha, fun ⟨B, hf, orth⟩ => no ⟨B, hf, fun x hx => orth x (zw x hx)⟩⟩
    obtain ⟨U, ar⟩ := fe_pull_exists_l I h hf.1.1 a
    obtain ⟨B, _, gb, hb⟩ := cut ar
    exact ⟨U, (family U).mpr ⟨(hP U).mpr (forward ar), a, ah, ar⟩, fun orth => by
      obtain ⟨E, ef, cover⟩ := fe_pull_orth_l I h hg.1 hz gb orth
      exact no ⟨E, ef, fun x hx xa => cover x hx ((hb x).mpr ⟨xa, zw x hx⟩)⟩⟩

/-- 小于 a 的命中族必有限，而且其并模有限覆盖 W。 -/
theoremₛ fe_mad_hits_l (h) {ω c A W} (hw mad)
    (lower : Fe_a_lower_d I ω c) (ww wi) :
    ∃ H, Fe_mad_hits_d I ω A W H ∧
      (M.CardinalLessOrEqual I c H ∨ ∃ U, Finite_d I ω H ∧ M.IsUnionOf U H ∧ Fe_subset_d I ω W U) := by
  let K := ZF.modelsKP h
  obtainₛ H, read := ⟪a ∈ A | Fe_hits_at_d(ω, W, a)⟫ using I
  refine ⟨H, read, ?_⟩
  classical
  by_cases fin : Finite_d I ω H
  · obtainₛ U, hu := ⟪⋃H⟫
    obtainₛ D, hd := ⟪z ∈ W | z ∉ U⟫
    refine Or.inr ⟨U, fin, hu, (fe_subset_iff_diff_l I h hd).mpr ?_⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨a, ha, no⟩ := mad.2.2 D (fun x hx => ww x ((hd x).mp hx).1) hn
    have ah := (read a).mpr ⟨ha, fun ⟨F, hf, orth⟩ => no ⟨F, hf, fun x hx => orth x ((hd x).mp hx).1⟩⟩
    obtainₛ O, hO := ⟪∅[M]⟫
    exact no ⟨O, ZF.finite_empty_l I h hw hO, fun x hx xa => (((hd x).mp hx).2 ((hu x).mpr ⟨a, ah, xa⟩)).elim⟩
  · obtain ⟨T, mt, eq⟩ := fe_mad_restrict_l I h hw mad ww wi read fin
    obtain ⟨f, hf⟩ := lower T mt
    obtain ⟨g, hg⟩ := eq.symm h I
    exact Or.inl (ZF.exists_compositionInjection h I hf hg.1)

end YesMetaZFC.SetTheory.Combinatorics
