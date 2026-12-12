import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Ideal.FiniteSupport

/-! # 内部有限误差

有限误差是模型内由有限序数界住的集合。对自然数子集，
有限误差也可用单个截断点表达，以便与最终支配共用同一套尾部区间。
-/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fe_subset_d / fe_subset_m (ω X Y) in M using I :=
  ⟪∃ F, finite_sat_l(ω, F) ∧ ∀ x ∈ X, x ∈ Y ∨ x ∈ F⟫

set_predicate Fe_orth_d / fe_orth_m (ω X Y) in M using I :=
  ⟪∃ F, finite_sat_l(ω, F) ∧ ∀ x ∈ X, x ∈ Y → x ∈ F⟫

set_predicate Fe_ad_d / fe_ad_m (ω E) in M using I :=
  ⟪(∀ A ∈ E, A ⊆ ω ∧ ¬ finite_sat_l(ω, A)) ∧
    ∀ A ∈ E, ∀ B ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(A, B) → Fe_orth_d(ω, A, B)⟫

set_predicate Fe_mad_d / fe_mad_m (ω E) in M using I :=
  ⟪¬ finite_sat_l(ω, E) ∧ Fe_ad_d(ω, E) ∧
    ∀ X, X ⊆ ω → ¬ finite_sat_l(ω, X) → ∃ A ∈ E, ¬ Fe_orth_d(ω, X, A)⟫

theorem fe_orth_symm_l {ω X Y} (h : Fe_orth_d I ω X Y) : Fe_orth_d I ω Y X := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, fun x hx hy => h x hy hx⟩

/-- 无限 AD 族的极大性等价于每个无限自然数子集都遇到一个非正交成员。 -/
theorem fe_mad_iff_max_l (Z : M.Models ZF) {ω E} : Fe_mad_d I ω E ↔
    ¬ Finite_d I ω E ∧ Fe_ad_d I ω E ∧
      ∀ F, Fe_ad_d I ω F → M.MemberSubset E F → M.MemberSubset F E := by
  classical
  let K := ZF.modelsKP Z
  refine and_congr_right fun _ => and_congr_right fun hE => ⟨?_, ?_⟩
  · intro h F hf he X hx
    obtain ⟨A, ha, hh⟩ := h X (hf.1 X hx).1 (hf.1 X hx).2
    by_cases e : X = A
    · exact e.symm ▸ ha
    · exact (hh (hf.2 X hx A (he A ha) e)).elim
  · intro h X hx hn
    apply Classical.byContradiction
    intro hh
    have ho A (ha : M.mem A E) : Fe_orth_d I ω X A :=
      Classical.byContradiction (fun hn => hh ⟨A, ha, hn⟩)
    obtain ⟨S, hs⟩ := KP.exists_singleton K X
    obtain ⟨F, hf⟩ := KP.exists_unionOfTwo K E S
    have add A : M.mem A F ↔ M.mem A E ∨ A = X := (hf A).trans (or_congr Iff.rfl (hs A))
    have hF : Fe_ad_d I ω F := by
      refine ⟨fun A ha => ((add A).mp ha).elim (hE.1 A) (fun e => e.symm ▸ And.intro hx hn), ?_⟩
      intro A ha B hb ne
      rcases (add A).mp ha with ha | rfl <;> rcases (add B).mp hb with hb | rfl
      · balance [hE.2]
      · exact fe_orth_symm_l I (ho A ha)
      · exact ho B hb
      · exact (ne rfl).elim
    have he := h F hF (fun A ha => (add A).mpr (Or.inl ha)) X ((add X).mpr (Or.inr rfl))
    obtain ⟨U, hU, hu⟩ := ho X he
    exact hn (ZF.finite_subset_l I Z hU (fun x hx => hu x hx hx))

/-- 有限自然数集有严格上界，反之每个有界子集有限。 -/
theorem fe_fin_iff_bound_l (Z : M.Models ZF) {ω X} (hω : M.IsOmega ω)
    (hX : M.MemberSubset X ω) : Finite_d I ω X ↔ ∃ n, M.mem n ω ∧ M.MemberSubset X n := by
  constructor
  · intro hf
    classical
    by_cases h : ∃ x, M.mem x X
    · obtain ⟨m, hm, hmax⟩ := ZF.finite_max_l I Z hω (hω.isOrdinal (ZF.modelsKP Z)) hf hX h
      obtain ⟨n, hn, hnω⟩ := hω.1.2 m (hX m hm)
      exact ⟨n, hnω, fun x hx => (hn x).mpr ((hmax x hx).elim Or.inl
        (fun h => Or.inr (fun a => h ▸ Iff.rfl)))⟩
    · obtain ⟨e, _, heω⟩ := hω.1.1
      exact ⟨e, heω, fun x hx => (h ⟨x, hx⟩).elim⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, ZF.exists_inclusionInjection Z I h⟩

/-- 以差集为见证读出模有限包含。 -/
theorem fe_subset_iff_diff_l (Z : M.Models ZF) {ω X Y D}
    (hD : ∀ x, M.mem x D ↔ M.mem x X ∧ ¬ M.mem x Y) :
    Fe_subset_d I ω X Y ↔ Finite_d I ω D := by
  classical
  constructor
  · rintro ⟨F, hf, h⟩
    exact ZF.finite_subset_l I Z hf fun x hx => (h x ((hD x).mp hx).1).resolve_left ((hD x).mp hx).2
  · intro hf
    exact ⟨D, hf, fun x hx => (Classical.em (M.mem x Y)).elim Or.inl
      (fun hy => Or.inr ((hD x).mpr ⟨hx, hy⟩))⟩

/-- 以交集为见证读出有限正交。 -/
theorem fe_orth_iff_inter_l (Z : M.Models ZF) {ω X Y D}
    (hD : ∀ x, M.mem x D ↔ M.mem x X ∧ M.mem x Y) :
    Fe_orth_d I ω X Y ↔ Finite_d I ω D :=
  ⟨fun ⟨_, hF, h⟩ => ZF.finite_subset_l I Z hF (fun x hx => h x ((hD x).mp hx).1 ((hD x).mp hx).2),
    fun hf => ⟨D, hf, fun x hx hy => (hD x).mpr ⟨hx, hy⟩⟩⟩

theorem fe_subset_tail_l (Z : M.Models ZF) {ω X Y} (hω : M.IsOmega ω)
    (hX : M.MemberSubset X ω) : Fe_subset_d I ω X Y ↔
      ∃ n, M.mem n ω ∧ ∀ x, M.mem x X → ¬ M.mem x n → M.mem x Y := by
  classical
  obtain ⟨D, hD⟩ := KP.difference_exists_d (ZF.modelsKP Z) Y X
  rw [fe_subset_iff_diff_l I Z hD, fe_fin_iff_bound_l I Z hω (fun x hx => hX x ((hD x).mp hx).1)]
  exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, fun x hx hxn => Classical.byContradiction
    (fun hy => hxn (h x ((hD x).mpr ⟨hx, hy⟩)))⟩,
    fun ⟨n, hn, h⟩ => ⟨n, hn, fun x hx => Classical.byContradiction
      (fun hxn => ((hD x).mp hx).2 (h x ((hD x).mp hx).1 hxn))⟩⟩

theorem fe_subset_trans_l (Z : M.Models ZF) {ω X Y T} (hω : M.IsOmega ω)
    (h : Fe_subset_d I ω X Y) (k : Fe_subset_d I ω Y T) : Fe_subset_d I ω X T := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  obtain ⟨U, hU⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) F G
  exact ⟨U, ZF.finite_union_l I Z hω hF hG hU, fun x hx => (hf x hx).elim
    (fun hy => (hg x hy).imp_right (fun h => (hU x).mpr (Or.inr h)))
    (fun h => Or.inr ((hU x).mpr (Or.inl h)))⟩

theorem fe_fin_ideal_l (Z : M.Models ZF) {ω} (hω : M.IsOmega ω) (D : M.Domain) :
    ∃ J, Id_base_d D J ∧ ∀ X, M.mem X J ↔ M.MemberSubset X D ∧ Finite_d I ω X := by
  let K := ZF.modelsKP Z
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z D
  let φ : UnarySchema 1 := {code := closedₛ finite_m 𝒞 (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain ⟨J, hJ⟩ := ZF.separation_exists_d Z φ ρ P
  have read X : M.mem X J ↔ M.MemberSubset X D ∧ Finite_d I ω X :=
    (hJ X).trans (and_congr (hP X) (by exact readₛ finite_sat_l I Z.1 _ _ _))
  refine ⟨J, ⟨fun X hx => ((read X).mp hx).1, ?_, ?_, ?_⟩, read⟩
  · obtain ⟨O, hO⟩ := KP.exists_empty K
    exact ⟨O, hO, (read O).mpr ⟨fun x hx => (hO x hx).elim, ZF.finite_empty_l I Z hω hO⟩⟩
  · intro X Y hx hy
    obtain ⟨hxd, hf⟩ := (read X).mp hx
    exact (read Y).mpr ⟨fun x hx => hxd x (hy x hx), ZF.finite_subset_l I Z hf hy⟩
  · intro A B ha hb
    obtain ⟨ha, hf⟩ := (read A).mp ha
    obtain ⟨hb, hg⟩ := (read B).mp hb
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K A B
    exact ⟨U, (read U).mpr ⟨fun x hx => ((hU x).mp hx).elim (ha x) (hb x),
      ZF.finite_union_l I Z hω hf hg hU⟩, hU⟩

/-- 真正的有限正交在任意包含载体有限子集的理想中给出小迹。 -/
theorem fe_orth_trace_l (Z : M.Models ZF) {ω D J X Y}
    (hJ : ∀ U, M.MemberSubset U D → Finite_d I ω U → M.mem U J) (h : Fe_orth_d I ω X Y) :
    ∃ U, M.mem U J ∧ ∀ x, M.mem x D → M.mem x X → M.mem x Y → M.mem x U := by
  let K := ZF.modelsKP Z
  obtain ⟨A, hA⟩ := KP.intersection_exists_d K X Y
  obtain ⟨U, hU⟩ := KP.intersection_exists_d K D A
  exact ⟨U, hJ U (fun x hx => ((hU x).mp hx).1)
    (ZF.finite_subset_l I Z ((fe_orth_iff_inter_l I Z hA).mp h) (fun x hx => ((hU x).mp hx).2)),
    fun x hd hx hy => (hU x).mpr ⟨hd, (hA x).mpr ⟨hx, hy⟩⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
