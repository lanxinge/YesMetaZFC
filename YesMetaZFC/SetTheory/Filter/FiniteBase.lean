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

theoremₛ fi_meet_l (h : M.Models ZF) (D H : M.Domain) : ∃ U, Fi_meet_d D H U := by
  obtainₛ U, hU := ⟪x ∈ D | Fi_meet_at_d(H, x)⟫
  exact ⟨U, hU⟩

/-- 两个有限交基元的交仍由实际有限子族给出。 -/
theoremₛ fi_finite_base_inter_l (h) {ω D S A B U} (hw : M.IsOmega ω)
    (aa : Fi_finite_base_d I ω D S A) (bb : Fi_finite_base_d I ω D S B)
    (uu : ∀ x, M.mem x U ↔ M.mem x A ∧ M.mem x B) : Fi_finite_base_d I ω D S U := by
  obtain ⟨E, es, ef, ae⟩ := aa
  obtain ⟨F, fs, ff, bf⟩ := bb
  obtainₛ H, hh := ⟪E ∪ F⟫
  exact ⟨H, fun T ht => ((hh T).mp ht).elim (es T) (fs T), by balance [ZF.finite_union_l] ,
    fun x => (uu x).trans ⟨fun ⟨xa, xb⟩ => ⟨((ae x).mp xa).1, fun T ht =>
      ((hh T).mp ht).elim (((ae x).mp xa).2 T) (((bf x).mp xb).2 T)⟩,
      fun ⟨xd, in'⟩ => ⟨(ae x).mpr ⟨xd, fun T te => in' T ((hh T).mpr (Or.inl te))⟩,
        (bf x).mpr ⟨xd, fun T tf => in' T ((hh T).mpr (Or.inr tf))⟩⟩⟩⟩

private set_predicate Fi_meet_mem_d / fi_meet_mem_m (D p H) in M :=
  ⟪H ⊆ p → ∀ U, Fi_meet_d(D, H, U) → U ∈ p⟫

/-- 模型内任意有限滤子成员的实际交仍在滤子中。 -/
theoremₛ fi_filter_finite_meet_l (h) {ω D p H} (hw) (hp : IsFilter_d D p)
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
theoremₛ fi_finite_base_l (h) {ω D μ S} (hw)
    (μi : M.IsInfiniteCardinal I ω μ) (size : M.CardinalLessOrEqual I S μ) :
    ∃ B, (∀ U, M.mem U B ↔ Fi_finite_base_d I ω D S U) ∧ M.CardinalLessOrEqual I B μ := by
  obtainₛ P, hP := ⟪𝒫(D)⟫
  obtainₛ B, hB := ⟪U ∈ P | Fi_finite_base_d(ω, D, S, U)⟫ using I
  have base U : M.mem U B ↔ Fi_finite_base_d I ω D S U := by
    exact (hB U).trans ((and_congr (hP U) Iff.rfl).trans ⟨And.right, fun hu =>
      ⟨fun x hx => (hu.elim fun H h => ((h.2.2 x).mp hx).1), hu⟩⟩)
  obtain ⟨W, hW, ws⟩ := ZF.finite_family_space_l I h hw μi size
  obtainₛ g, hg, read := ⟪H ∈ W ↦ U ∈ B | Fi_meet_d(D, H, U)⟫ using I
  case total => exact fun H _ => fi_meet_l h D H
  case unique => exact fun H _ U V hu hv => h.1.eq_of_same_members U V (fun x => (hu x).trans (hv x).symm)
  case bound => exact fun H U hh hu => (base U).mpr ⟨H, (hW H).mp hh |>.1, (hW H).mp hh |>.2, hu⟩
  have onto : M.IsSetSurjectiveOnto I g W B := by
    intro U hu
    obtain ⟨H, hs, fin, meet⟩ := (base U).mp hu
    have hw := (hW H).mpr ⟨hs, fin⟩
    exact ⟨H, hw, (read H U).mpr ⟨hw, meet⟩⟩
  exact ⟨B, base, by balance [ZF.ordinal_image_bound_l, μi.1.1]⟩

/-- 有限交闭包生成真滤子，其每个成员都包含一个内部无限基元。 -/
theoremₛ fi_centered_filter_l (h) {ω D S B} (hw)
    (sd : ∀ T, M.mem T S → M.MemberSubset T D) (center : Fi_free_centered_d I ω D S)
    (base : ∀ U, M.mem U B ↔ Fi_finite_base_d I ω D S U) :
    ∃ p, IsFilter_d D p ∧ Proper_d p ∧ M.MemberSubset S p ∧ (∀ U, Finite_d I ω U → ¬ M.mem U p) ∧
      ∀ U, M.mem U p ↔ M.MemberSubset U D ∧ ∃ T, M.mem T B ∧ M.MemberSubset T U := by
  let K := ZF.modelsKP h
  obtainₛ p, read := ⟪U ∈ 𝒫(D) | ∃ T ∈ B, T ⊆ U⟫
  obtainₛ O, hO := ⟪∅[M]⟫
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
    obtainₛ L, hL := ⟪H ∪ J⟫
    obtain ⟨T, ht⟩ := fi_meet_l h D L
    have tb := (base T).mpr ⟨L, fun x hx => ((hL x).mp hx).elim (hs x) (js x), by balance [ZF.finite_union_l] , ht⟩
    have td x (hx : M.mem x T) := ((ht x).mp hx).1
    refine ⟨T, (read T).mpr ⟨td, T, tb, fun _ h => h⟩,
      fun x hx => au x ((meet x).mpr ⟨td x hx, fun t h => ((ht x).mp hx).2 t ((hL t).mpr (Or.inl h))⟩),
      fun x hx => cv x ((meet' x).mpr ⟨td x hx, fun t h => ((ht x).mp hx).2 t ((hL t).mpr (Or.inr h))⟩)⟩
  · intro U up
    apply Classical.byContradiction
    intro no
    exact free U (ZF.finite_empty_l I h hw (fun x hx => no ⟨x, hx⟩)) up
  · intro T ts
    obtainₛ J, hj := ⟪{T}⟫
    have jf := ZF.finite_insert_l I h hw ob (fun x => (hj x).trans ⟨Or.inr, fun h => h.elim (fun h => (hO x h).elim) id⟩)
    have baseT : Fi_meet_d D J T := fun x => ⟨fun hx => ⟨sd T ts x hx, fun j hj' => ((hj j).mp hj').symm ▸ hx⟩,
      fun hx => hx.2 T ((hj T).mpr rfl)⟩
    exact (read T).mpr ⟨sd T ts, T, (base T).mpr ⟨J, fun x hx => ((hj x).mp hx).symm ▸ ts, jf, baseT⟩, fun _ h => h⟩

end YesMetaZFC.SetTheory.FilterZF
