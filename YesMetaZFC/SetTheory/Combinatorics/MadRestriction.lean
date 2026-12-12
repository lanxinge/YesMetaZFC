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
theorem fe_mad_restrict_l (h : M.Models ZF) {ω A W H} (hw : M.IsOmega ω) (mad : Fe_mad_d I ω A)
    (ww : M.MemberSubset W ω) (wi : ¬ Finite_d I ω W) (hit : Fe_mad_hits_d I ω A W H)
    (inf : ¬ Finite_d I ω H) : ∃ T, Fe_mad_d I ω T ∧ M.Equinumerous I H T := by
  let K := ZF.modelsKP h
  obtain ⟨f, hf⟩ := sp_infinite_omega_l I h hw ww wi
  obtain ⟨g, hg, swap⟩ := ZF.exists_inverseBijectionWithPairs h I hf
  have inv i x : M.PairMember I x i g ↔ M.PairMember I i x f := swap x i
  have forward {a U} (row : Fe_pull_d I f a U) : M.MemberSubset U ω := fun i hi =>
    ((row i).mp hi).elim fun x ⟨_, ix⟩ => hf.1.1.input_mem_of_pairMember ix
  have cut {a U} (row : Fe_pull_d I f a U) : ∃ B, M.MemberSubset B W ∧ Fe_pull_d I g U B ∧
      ∀ x, M.mem x B ↔ M.mem x a ∧ M.mem x W := by
    obtain ⟨B, hb⟩ := KP.intersection_exists_d K a W
    have sub : M.MemberSubset B W := fun x hx => ((hb x).mp hx).2
    have bu : Fe_pull_d I f B U := fun i => (row i).trans ⟨fun ⟨x, hx, ix⟩ =>
      ⟨x, (hb x).mpr ⟨hx, hf.1.1.output_mem_of_pairMember ix⟩, ix⟩,
      fun ⟨x, hx, ix⟩ => ⟨x, ((hb x).mp hx).1, ix⟩⟩
    exact ⟨B, sub, fe_pull_inverse_l I hf inv sub bu, hb⟩
  have nonfin {a U} (ha : M.mem a H) (row : Fe_pull_d I f a U) : ¬ Finite_d I ω U := by
    intro uf
    obtain ⟨B, _, gb, hb⟩ := cut row
    obtain ⟨F, ff, cover⟩ := fe_pull_orth_l I h hg.1 gb gb ⟨U, uf, fun _ hx _ => hx⟩
    exact ((hit a).mp ha).2 ⟨F, ff, fun x xw xa => by
      have xb := (hb x).mpr ⟨xa, xw⟩
      exact cover x xb xb⟩
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 2 := {code := closedₛ (fe_pre_family_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  obtain ⟨T, hT⟩ := ZF.separation_exists_d h φ (ρ.push H) P
  have family U : M.mem U T ↔ M.mem U P ∧ Fe_pre_family_d I f H U :=
    (hT U).trans (and_congr_right fun _ => by exact readₛ fe_pre_family_sat_l I ..)
  let ψ : BinarySchema 1 := {code := closedₛ (fe_pull_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  have sat a U : ψ.denote ρ a U ↔ Fe_pull_d I f a U := readₛ fe_pull_sat_l I ..
  obtain ⟨v, hv, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ ρ (source := H) (target := T)
    (fun a _ => (fe_pull_exists_l I h hf.1.1 a).imp fun U hU => (sat a U).mpr hU)
    (fun a _ U V hu hv => h.1.eq_of_same_members U V (fun i => ((sat a U).mp hu i).trans ((sat a V).mp hv i).symm))
    (fun a U ha hu => (family U).mpr ⟨(hP U).mpr (forward ((sat a U).mp hu)), a, ha, (sat a U).mp hu⟩)
  have bv : M.IsSetBijectionFromTo I v H T := by
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · intro a b U av bv
      obtain ⟨ha, ar⟩ := (read a U).mp av
      obtain ⟨hb, br⟩ := (read b U).mp bv
      apply Classical.byContradiction
      intro ne
      have orth := mad.2.1.2 a ((hit a).mp ha).1 b ((hit b).mp hb).1 ne
      obtain ⟨V, vf, hh⟩ := fe_pull_orth_l I h hf.1 ((sat a U).mp ar) ((sat b U).mp br) orth
      exact nonfin ha ((sat a U).mp ar) (ZF.finite_subset_l I h vf (fun x hx => hh x hx hx))
    · intro U hu
      obtain ⟨_, a, ha, hr⟩ := (family U).mp hu
      exact ⟨a, ha, (read a U).mpr ⟨ha, (sat a U).mpr hr⟩⟩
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
theorem fe_mad_hits_l (h : M.Models ZF) {ω c A W} (hw : M.IsOmega ω) (mad : Fe_mad_d I ω A)
    (lower : Fe_a_lower_d I ω c) (ww : M.MemberSubset W ω) (wi : ¬ Finite_d I ω W) :
    ∃ H, Fe_mad_hits_d I ω A W H ∧
      (M.CardinalLessOrEqual I c H ∨ ∃ U, Finite_d I ω H ∧ M.IsUnionOf U H ∧ Fe_subset_d I ω W U) := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ (fe_hits_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push W
  obtain ⟨H, hH⟩ := ZF.separation_exists_d h φ ρ A
  have read : Fe_mad_hits_d I ω A W H := fun a => (hH a).trans (and_congr_right fun _ => by exact readₛ fe_hits_at_sat_l I h.1 ..)
  refine ⟨H, read, ?_⟩
  classical
  by_cases fin : Finite_d I ω H
  · obtain ⟨U, hu⟩ := KP.exists_union K H
    obtain ⟨D, hd⟩ := KP.difference_exists_d K U W
    refine Or.inr ⟨U, fin, hu, (fe_subset_iff_diff_l I h hd).mpr ?_⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨a, ha, no⟩ := mad.2.2 D (fun x hx => ww x ((hd x).mp hx).1) hn
    have ah := (read a).mpr ⟨ha, fun ⟨F, hf, orth⟩ => no ⟨F, hf, fun x hx => orth x ((hd x).mp hx).1⟩⟩
    obtain ⟨O, hO⟩ := KP.exists_empty K
    exact no ⟨O, ZF.finite_empty_l I h hw hO, fun x hx xa => (((hd x).mp hx).2 ((hu x).mpr ⟨a, ah, xa⟩)).elim⟩
  · obtain ⟨T, mt, eq⟩ := fe_mad_restrict_l I h hw mad ww wi read fin
    obtain ⟨f, hf⟩ := lower T mt
    obtain ⟨g, hg⟩ := eq.symm h I
    exact Or.inl (ZF.exists_compositionInjection h I hf hg.1)

end YesMetaZFC.SetTheory.Combinatorics
