import YesMetaZFC.SetTheory.Filter.Internal
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! # 有限交生成的内部小滤基 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fi_meet_d / fi_meet_m (D H U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ D ∧ ∀ T ∈ H, x ∈ T⟫

set_predicate Fi_finite_base_d / fi_finite_base_m (ω D S U) in M using I :=
  ⟪∃ H, H ⊆ S ∧ finite_sat_l(ω, H) ∧ Fi_meet_d(D, H, U)⟫

set_predicate Fi_free_centered_d / fi_free_centered_m (ω D S) in M using I :=
  ⟪∀ U, Fi_finite_base_d(ω, D, S, U) → ¬ finite_sat_l(ω, U)⟫

private set_predicate Fi_meet_at_d / fi_meet_at_m (H x) in M :=
  ⟪∀ T ∈ H, x ∈ T⟫

theorem fi_meet_l (h : M.Models ZF) (D H : M.Domain) : ∃ U, Fi_meet_d D H U := by
  let φ : UnarySchema 1 := {code := closedₛ (fi_meet_at_m (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  obtain ⟨U, hU⟩ := ZF.separation_exists_d h φ ρ D
  exact ⟨U, fun x => (hU x).trans (and_congr_right fun _ => by exact readₛ fi_meet_at_sat_l ..)⟩

/-- 两个有限交基元的交仍由实际有限子族给出。 -/
theorem fi_finite_base_inter_l (h : M.Models ZF) {ω D S A B U} (hw : M.IsOmega ω)
    (aa : Fi_finite_base_d I ω D S A) (bb : Fi_finite_base_d I ω D S B)
    (uu : ∀ x, M.mem x U ↔ M.mem x A ∧ M.mem x B) : Fi_finite_base_d I ω D S U := by
  obtain ⟨E, es, ef, ae⟩ := aa
  obtain ⟨F, fs, ff, bf⟩ := bb
  obtain ⟨H, hh⟩ := KP.exists_unionOfTwo (ZF.modelsKP h) E F
  exact ⟨H, fun T ht => ((hh T).mp ht).elim (es T) (fs T), ZF.finite_union_l I h hw ef ff hh,
    fun x => (uu x).trans ⟨fun ⟨xa, xb⟩ => ⟨((ae x).mp xa).1, fun T ht =>
      ((hh T).mp ht).elim (((ae x).mp xa).2 T) (((bf x).mp xb).2 T)⟩,
      fun ⟨xd, in'⟩ => ⟨(ae x).mpr ⟨xd, fun T te => in' T ((hh T).mpr (Or.inl te))⟩,
        (bf x).mpr ⟨xd, fun T tf => in' T ((hh T).mpr (Or.inr tf))⟩⟩⟩⟩

private set_predicate Fi_meet_mem_d / fi_meet_mem_m (D p H) in M :=
  ⟪H ⊆ p → ∀ U, Fi_meet_d(D, H, U) → U ∈ p⟫

/-- 模型内任意有限滤子成员的实际交仍在滤子中。 -/
theorem fi_filter_finite_meet_l (h : M.Models ZF) {ω D p H} (hw : M.IsOmega ω) (hp : IsFilter_d D p)
    (fin : Finite_d I ω H) (sub : M.MemberSubset H p) {T} (meet : Fi_meet_d D H T) : M.mem T p := by
  let φ : UnarySchema 2 := {code := closedₛ (fi_meet_mem_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push p
  have sat H : φ.denote ρ H ↔ Fi_meet_mem_d D p H := readₛ fi_meet_mem_sat_l ..
  apply (sat H).mp (ZF.finite_ind_l I h hw φ ρ ?_ ?_ H fin) sub T meet
  · intro O hO
    refine (sat O).mpr (fun _ U hu => ?_)
    have e := h.1.eq_of_same_members U D (fun x => (hu x).trans ⟨And.left,
      fun hx => ⟨hx, fun a ha => (hO a ha).elim⟩⟩)
    exact e.symm ▸ hp.2.1
  · intro J a H _ ih add
    refine (sat H).mpr (fun hs U hu => ?_)
    obtain ⟨V, hv⟩ := fi_meet_l h D J
    have vp := (sat J).mp ih (fun t ht => hs t ((add t).mpr (Or.inl ht))) V hv
    have ap := hs a ((add a).mpr (Or.inr rfl))
    exact inter_mem_d hp vp ap (fun x => (hu x).trans ⟨fun hx =>
      ⟨(hv x).mpr ⟨hx.1, fun t ht => hx.2 t ((add t).mpr (Or.inl ht))⟩, hx.2 a ((add a).mpr (Or.inr rfl))⟩,
      fun ⟨hx, ha⟩ => ⟨((hv x).mp hx).1, fun t ht => ((add t).mp ht).elim (((hv x).mp hx).2 t) (fun e => e.symm ▸ ha)⟩⟩)

/-- 有限交由有限子集确定，取交闭包保持无限基数界。 -/
theorem fi_finite_base_l (h : M.Models ZF) {ω D μ S} (hw : M.IsOmega ω)
    (μi : M.IsInfiniteCardinal I ω μ) (size : M.CardinalLessOrEqual I S μ) :
    ∃ B, (∀ U, M.mem U B ↔ Fi_finite_base_d I ω D S U) ∧ M.CardinalLessOrEqual I B μ := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h D
  let φ : UnarySchema 3 := {code := closedₛ (fi_finite_base_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push D |>.push S
  obtain ⟨B, hB⟩ := ZF.separation_exists_d h φ ρ P
  have base U : M.mem U B ↔ Fi_finite_base_d I ω D S U := by
    have sat : φ.denote ρ U ↔ Fi_finite_base_d I ω D S U := readₛ fi_finite_base_sat_l I h.1 ..
    exact (hB U).trans ((and_congr (hP U) sat).trans ⟨And.right, fun hu =>
      ⟨fun x hx => (hu.elim fun H h => ((h.2.2 x).mp hx).1), hu⟩⟩)
  obtain ⟨W, hW, ws⟩ := ZF.finite_family_space_l I h hw μi size
  let ψ : BinarySchema 1 := {code := closedₛ (fi_meet_m (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  have sat H U : ψ.denote η H U ↔ Fi_meet_d D H U := readₛ fi_meet_sat_l ..
  obtain ⟨g, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := W) (target := B)
    (fun H _ => (fi_meet_l h D H).imp fun U hu => (sat H U).mpr hu)
    (fun H _ U V hu hv => h.1.eq_of_same_members U V (fun x => ((sat H U).mp hu x).trans ((sat H V).mp hv x).symm))
    (fun H U hh hu => (base U).mpr ⟨H, (hW H).mp hh |>.1, (hW H).mp hh |>.2, (sat H U).mp hu⟩)
  have onto : M.IsSetSurjectiveOnto I g W B := by
    intro U hu
    obtain ⟨H, hs, fin, meet⟩ := (base U).mp hu
    have hw := (hW H).mpr ⟨hs, fin⟩
    exact ⟨H, hw, (read H U).mpr ⟨hw, (sat H U).mpr meet⟩⟩
  exact ⟨B, base, ZF.ordinal_image_bound_l I h μi.1.1 ws hg onto⟩

/-- 有限交闭包生成真滤子，其每个成员都包含一个内部无限基元。 -/
theorem fi_centered_filter_l (h : M.Models ZF) {ω D S B} (hw : M.IsOmega ω)
    (sd : ∀ T, M.mem T S → M.MemberSubset T D) (center : Fi_free_centered_d I ω D S)
    (base : ∀ U, M.mem U B ↔ Fi_finite_base_d I ω D S U) :
    ∃ p, IsFilter_d D p ∧ Proper_d p ∧ M.MemberSubset S p ∧ (∀ U, Finite_d I ω U → ¬ M.mem U p) ∧
      ∀ U, M.mem U p ↔ M.MemberSubset U D ∧ ∃ T, M.mem T B ∧ M.MemberSubset T U := by
  let K := ZF.modelsKP h
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h D
  let φ : UnarySchema 1 := {code := closedₛ (Formula.existsMem (.bound 1) (Formula.subset .newest (.bound 1)))}
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  obtain ⟨p, hp⟩ := ZF.separation_exists_d h φ ρ P
  have read U : M.mem U p ↔ M.MemberSubset U D ∧ ∃ T, M.mem T B ∧ M.MemberSubset T U := by
    refine (hp U).trans (and_congr (hP U) ?_)
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_subset_iff]
    rfl
  obtain ⟨O, hO⟩ := KP.exists_empty K
  have ob := ZF.finite_empty_l I h hw hO
  have empty : M.mem D B := (base D).mpr ⟨O, fun x hx => (hO x hx).elim, ob,
    fun x => ⟨fun hx => ⟨hx, fun T ht => (hO T ht).elim⟩, And.left⟩⟩
  have free U (uf : Finite_d I ω U) (up : M.mem U p) : False := by
    obtain ⟨_, T, tb, tu⟩ := (read U).mp up
    exact center T ((base T).mp tb) (ZF.finite_subset_l I h uf tu)
  refine ⟨p, ⟨fun U hu => ((read U).mp hu).1,
    (read D).mpr ⟨fun _ h => h, D, empty, fun _ h => h⟩, ?_, ?_⟩, ?_, ?_, free, read⟩
  · intro U V hu uv vd
    obtain ⟨_, T, ht, tu⟩ := (read U).mp hu
    exact (read V).mpr ⟨vd, T, ht, fun x hx => uv x (tu x hx)⟩
  · intro U V hu hv
    obtain ⟨_, A, ha, au⟩ := (read U).mp hu
    obtain ⟨_, C, hc, cv⟩ := (read V).mp hv
    obtain ⟨H, hs, hf, meet⟩ := (base A).mp ha
    obtain ⟨J, js, jf, meet'⟩ := (base C).mp hc
    obtain ⟨L, hL⟩ := KP.exists_unionOfTwo K H J
    obtain ⟨T, ht⟩ := fi_meet_l h D L
    have tb := (base T).mpr ⟨L, fun x hx => ((hL x).mp hx).elim (hs x) (js x), ZF.finite_union_l I h hw hf jf hL, ht⟩
    have td x (hx : M.mem x T) := ((ht x).mp hx).1
    refine ⟨T, (read T).mpr ⟨td, T, tb, fun _ h => h⟩,
      fun x hx => au x ((meet x).mpr ⟨td x hx, fun t h => ((ht x).mp hx).2 t ((hL t).mpr (Or.inl h))⟩),
      fun x hx => cv x ((meet' x).mpr ⟨td x hx, fun t h => ((ht x).mp hx).2 t ((hL t).mpr (Or.inr h))⟩)⟩
  · intro U up
    apply Classical.byContradiction
    intro no
    exact free U (ZF.finite_empty_l I h hw (fun x hx => no ⟨x, hx⟩)) up
  · intro T ts
    obtain ⟨J, hj⟩ := KP.exists_singleton K T
    have jf := ZF.finite_insert_l I h hw ob (fun x => (hj x).trans ⟨Or.inr, fun h => h.elim (fun h => (hO x h).elim) id⟩)
    have baseT : Fi_meet_d D J T := fun x => ⟨fun hx => ⟨sd T ts x hx, fun j hj' => ((hj j).mp hj').symm ▸ hx⟩,
      fun hx => hx.2 T ((hj T).mpr rfl)⟩
    exact (read T).mpr ⟨sd T ts, T, (base T).mpr ⟨J, fun x hx => ((hj x).mp hx).symm ▸ ts, jf, baseT⟩, fun _ h => h⟩

end YesMetaZFC.SetTheory.FilterZF
