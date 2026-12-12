import YesMetaZFC.SetTheory.Combinatorics.BlockSequence
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! # 在共同无限指标集上决定有限块的迹 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_fin_trace_d / bl_fin_trace_m (ω C D a) in M using I :=
  ⟪∃ F, finite_sat_l(ω, F) ∧ ∀ i ∈ D, Bl_trace_d(C, a, i) → i ∈ F⟫

set_predicate Bl_cof_trace_d / bl_cof_trace_m (ω C D a) in M using I :=
  ⟪∃ F, finite_sat_l(ω, F) ∧ ∀ i ∈ D, i ∉ F → Bl_trace_d(C, a, i)⟫

private set_predicate Bl_index_trace_d / bl_index_trace_m (ω C a T) in M using I :=
  ⟪∀ i, i ∈ T ↔ i ∈ ω ∧ Bl_trace_d(C, a, i)⟫

private set_predicate Bl_trace_family_d / bl_trace_family_m (ω C L T) in M using I :=
  ⟪∃ a ∈ L, Bl_index_trace_d(ω, C, a, T)⟫

/-- 少于分裂数的迹族在给定无限指标集上同时变成有限或共有限。 -/
theorem bl_trace_decide_l (Z : M.Models ZF) {ω P κ C L π a} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hk : M.IsOrdinal κ) (split : Sp_s_d I ω P κ)
    (ha : M.mem a κ) (small : M.CardinalLessOrEqual I L a)
    (hp : M.MemberSubset π ω) (inf : ¬ Finite_d I ω π) :
    ∃ D, M.MemberSubset D π ∧ ¬ Finite_d I ω D ∧
      ∀ b, M.mem b L → Bl_fin_trace_d I ω C D b ∨ Bl_cof_trace_d I ω C D b := by
  let φ : UnarySchema 3 := {code := closedₛ (bl_trace_family_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  obtain ⟨G, hG⟩ := ZF.separation_exists_d Z φ (ρ.push L) P
  have read T : M.mem T G ↔ M.mem T P ∧ Bl_trace_family_d I ω C L T :=
    (hG T).trans (and_congr_right fun _ => by exact readₛ bl_trace_family_sat_l I ..)
  let ψ : BinarySchema 2 := {code := closedₛ (bl_index_trace_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat b T : ψ.denote ρ b T ↔ Bl_index_trace_d I ω C b T := readₛ bl_index_trace_sat_l I ..
  obtain ⟨f, hf, fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := L) (target := G)
    (fun b _ => (bl_trace_exists_l I Z ω C b).imp fun _ ht => (sat b _).mpr ht)
    (fun b _ T R ht hr => Z.1.eq_of_same_members T R (fun i =>
      ((sat b T).mp ht i).trans ((sat b R).mp hr i).symm))
    (fun b T hb ht => by
      have ht := (sat b T).mp ht
      exact (read T).mpr ⟨(hP T).mpr (fun i hi => ((ht i).mp hi).1), b, hb, ht⟩)
  have onto : M.IsSetSurjectiveOnto I f L G := fun T ht => by
    obtain ⟨_, b, hb, hT⟩ := (read T).mp ht
    exact ⟨b, hb, (fr b T).mpr ⟨hb, (sat b T).mpr hT⟩⟩
  obtain ⟨D, hd, di, dec⟩ := sp_small_unsplit_on_l I Z hω hP hk split ha
    (ZF.ordinal_image_bound_l I Z (hk.mem ha) small hf onto) hp inf
  refine ⟨D, hd, di, fun b hb => ?_⟩
  obtain ⟨T, ht, hbT⟩ := hf.2.2 b hb
  have eq := (sat b T).mp ((fr b T).mp hbT).2
  classical
  by_cases fin : Fe_orth_d I ω D T
  · obtain ⟨F, hf, sub⟩ := fin
    exact Or.inl ⟨F, hf, fun i hi hit => sub i hi ((eq i).mpr ⟨hp i (hd i hi), hit⟩)⟩
  · have cof : Fe_subset_d I ω D T := Classical.byContradiction (fun hn => dec T ht ⟨fin, hn⟩)
    obtain ⟨F, hf, sub⟩ := cof
    exact Or.inr ⟨F, hf, fun i hi hn => ((eq i).mp ((sub i hi).resolve_right hn)).2⟩

end YesMetaZFC.SetTheory.Combinatorics
