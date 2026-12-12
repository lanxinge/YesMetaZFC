import YesMetaZFC.SetTheory.Topology.Basic
import YesMetaZFC.SetTheory.Combinatorics.FiniteError

/-! # 几乎不交族的 Isbell–Mrówka 空间

载体为内部自然数集与几乎不交族的并。族的成员内部无限，因而不与自然数点混淆。
族点的开邻域包含其自然数成员的一个余有限尾部。
-/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Psi_open_d / psi_open_m (ω A X U) in M using I :=
  ⟪U ⊆ X ∧ ∀ a ∈ A, a ∈ U → Fe_subset_d(ω, a, U)⟫

set_predicate Psi_space_d / psi_space_m (ω A X τ) in M using I :=
  ⟪(∀ x, x ∈ X ↔ x ∈ ω ∨ x ∈ A) ∧ ∀ U, U ∈ τ ↔ Psi_open_d(ω, A, X, U)⟫

theorem psi_ad_not_nat_l (Z : M.Models ZF) {ω A a} (hA : Fe_ad_d I ω A)
    (ha : M.mem a A) : ¬ M.mem a ω := fun h => (hA.1 a ha).2
  ⟨a, h, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩

/-- 由余有限邻域条件分离出 Ψ 的全部开集并核验拓扑公理。 -/
theorem psi_space_l (Z : M.Models ZF) {ω A} (hω : M.IsOmega ω) (hA : Fe_ad_d I ω A) :
    ∃ X τ, Psi_space_d I ω A X τ ∧ Top_d X τ := by
  let K := ZF.modelsKP Z
  obtain ⟨X, hX⟩ := KP.exists_unionOfTwo K ω A
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z X
  let φ : UnarySchema 3 := {code := closedₛ (psi_open_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push X
  obtain ⟨τ, hτ⟩ := ZF.separation_exists_d Z φ ρ P
  have read U : M.mem U τ ↔ Psi_open_d I ω A X U := by
    have r : φ.denote ρ U ↔ Psi_open_d I ω A X U := readₛ psi_open_sat_l I Z.1 _ _ _ _ _
    exact (hτ U).trans ⟨fun h => r.mp h.2, fun h => ⟨(hP U).mpr h.1, r.mpr h⟩⟩
  obtain ⟨o, ho⟩ := KP.exists_empty K
  have hf := ZF.finite_empty_l I Z hω ho
  refine ⟨X, τ, ⟨hX, read⟩, ⟨fun U h => ((read U).mp h).1, (read X).mpr ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨fun _ h => h, fun a ha _ => ⟨o, hf, fun x hx => Or.inl ((hX x).mpr (Or.inl ((hA.1 a ha).1 x hx)))⟩⟩
  · exact ⟨o, ho, (read o).mpr ⟨fun x hx => (ho x hx).elim, fun a _ h => (ho a h).elim⟩⟩
  · intro U V hu hv
    obtain ⟨W, hW⟩ := KP.intersection_exists_d K U V
    obtain ⟨u, hu⟩ := (read U).mp hu
    obtain ⟨_, hv⟩ := (read V).mp hv
    refine ⟨W, hW, (read W).mpr ⟨fun x hx => u x ((hW x).mp hx).1, fun a ha h => ?_⟩⟩
    obtain ⟨F, hF, hf⟩ := hu a ha ((hW a).mp h).1
    obtain ⟨G, hG, hg⟩ := hv a ha ((hW a).mp h).2
    obtain ⟨D, hD⟩ := KP.exists_unionOfTwo K F G
    refine ⟨D, ZF.finite_union_l I Z hω hF hG hD, fun x hx => ?_⟩
    rcases hf x hx with h₁ | h₁ <;> rcases hg x hx with h₂ | h₂
    · exact Or.inl ((hW x).mpr ⟨h₁, h₂⟩)
    · exact Or.inr ((hD x).mpr (Or.inr h₂))
    · exact Or.inr ((hD x).mpr (Or.inl h₁))
    · exact Or.inr ((hD x).mpr (Or.inl h₁))
  · intro V hV
    obtain ⟨U, hU⟩ := KP.exists_union K V
    refine ⟨U, hU, (read U).mpr ⟨fun x hx => ((hU x).mp hx).elim (fun W h => ((read W).mp (hV W h.1)).1 x h.2),
      fun a ha h => ?_⟩⟩
    obtain ⟨W, hw, haW⟩ := (hU a).mp h
    obtain ⟨F, hF, hf⟩ := ((read W).mp (hV W hw)).2 a ha haW
    exact ⟨F, hF, fun x hx => (hf x hx).imp_left (fun h => (hU x).mpr ⟨W, hw, h⟩)⟩

/-- 族点子集与几乎包含其所有自然数成员的集合之并是开集。 -/
theorem psi_mix_open_l (Z : M.Models ZF) {ω A X τ L Y U} (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hL : M.MemberSubset L A) (hY : M.MemberSubset Y ω)
    (hu : M.IsUnionOfTwo U L Y) (h : ∀ a, M.mem a L → Fe_subset_d I ω a Y) : M.mem U τ := by
  refine (hΨ.2 U).mpr ⟨fun x hx => ((hu x).mp hx).elim
    (fun h => (hΨ.1 x).mpr (Or.inr (hL x h))) (fun h => (hΨ.1 x).mpr (Or.inl (hY x h))), ?_⟩
  intro a ha haU
  have haL := ((hu a).mp haU).resolve_right (fun haY => psi_ad_not_nat_l I Z hA ha (hY a haY))
  obtain ⟨F, hF, hf⟩ := h a haL
  exact ⟨F, hF, fun x hx => (hf x hx).imp_left (fun h => (hu x).mpr (Or.inr h))⟩

/-- 族点的任意子集是闭集。 -/
theorem psi_closed_ad_l (Z : M.Models ZF) {ω A X τ L} (hω : M.IsOmega ω) (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hL : M.MemberSubset L A) : Tp_closed_d X τ L := by
  let K := ZF.modelsKP Z
  obtain ⟨U, hU⟩ := KP.difference_exists_d K L X
  obtain ⟨o, ho⟩ := KP.exists_empty K
  refine ⟨fun x hx => (hΨ.1 x).mpr (Or.inr (hL x hx)), U, (hΨ.2 U).mpr ⟨fun x hx => ((hU x).mp hx).1,
    fun a ha _ => ⟨o, ZF.finite_empty_l I Z hω ho, fun x hx => ?_⟩⟩, hU⟩
  have hn := (hA.1 a ha).1 x hx
  exact Or.inl ((hU x).mpr ⟨(hΨ.1 x).mpr (Or.inl hn), fun h => psi_ad_not_nat_l I Z hA (hL x h) hn⟩)

/-- 有限自然数点集是闭集。 -/
theorem psi_closed_finite_l (Z : M.Models ZF) {ω A X τ F} (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hF : M.MemberSubset F ω) (hf : Finite_d I ω F) : Tp_closed_d X τ F := by
  obtain ⟨U, hU⟩ := KP.difference_exists_d (ZF.modelsKP Z) F X
  refine ⟨fun x hx => (hΨ.1 x).mpr (Or.inl (hF x hx)), U, (hΨ.2 U).mpr ⟨fun x hx => ((hU x).mp hx).1,
    fun a ha _ => ⟨F, hf, fun x hx => ?_⟩⟩, hU⟩
  classical
  exact (Classical.em (M.mem x F)).elim Or.inr (fun h => Or.inl ((hU x).mpr
    ⟨(hΨ.1 x).mpr (Or.inl ((hA.1 a ha).1 x hx)), h⟩))

/-- Ψ 中的自然数点孤立。 -/
theorem psi_isolated_l (K : M.Models KP) {ω A X τ n} (hΨ : Psi_space_d I ω A X τ)
    (h : ¬ M.mem n A) (hn : M.mem n ω) : ∃ U, M.mem U τ ∧ ∀ x, M.mem x U ↔ x = n := by
  obtain ⟨U, hU⟩ := KP.exists_singleton K n
  exact ⟨U, (hΨ.2 U).mpr ⟨fun x hx => ((hU x).mp hx).symm ▸ (hΨ.1 n).mpr (Or.inl hn),
    fun a ha haU => (h (((hU a).mp haU) ▸ ha)).elim⟩, hU⟩

/-- Ψ 的每个非空开集都含有自然数点。 -/
theorem psi_dense_nat_l (Z : M.Models ZF) {ω A X τ U} (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hU : M.mem U τ) (hne : ∃ x, M.mem x U) :
    ∃ x, M.mem x ω ∧ M.mem x U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨sub, h⟩ := (hΨ.2 U).mp hU
  rcases (hΨ.1 x).mp (sub x hx) with hn | ha
  · exact ⟨x, hn, hx⟩
  · obtain ⟨F, hF, hf⟩ := h x ha hx
    exact Classical.byContradiction fun he => (hA.1 x ha).2 (ZF.finite_subset_l I Z hF
      (fun y hy => (hf y hy).resolve_left (fun h => he ⟨y, (hA.1 x ha).1 y hy, h⟩)))

/-- 自身与全部自然数成员组成族点的闭开邻域。 -/
theorem psi_ad_clopen_l (Z : M.Models ZF) {ω A X τ a} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (ha : M.mem a A) :
    ∃ V, M.mem V τ ∧ Tp_closed_d X τ V ∧ ∀ x, M.mem x V ↔ x = a ∨ M.mem x a := by
  let K := ZF.modelsKP Z
  obtain ⟨S, hS⟩ := KP.exists_singleton K a
  obtain ⟨V, hV⟩ := KP.exists_unionOfTwo K S a
  have read x : M.mem x V ↔ x = a ∨ M.mem x a := (hV x).trans (or_congr (hS x) Iff.rfl)
  obtain ⟨o, ho⟩ := KP.exists_empty K
  have hv := psi_mix_open_l I Z hA hΨ (fun x hx => ((hS x).mp hx).symm ▸ ha) (hA.1 a ha).1 hV
    (fun b hb => ⟨o, ZF.finite_empty_l I Z hω ho, fun x hx => Or.inl (((hS b).mp hb) ▸ hx)⟩)
  obtain ⟨U, hU⟩ := KP.difference_exists_d K V X
  refine ⟨V, hv, ⟨((hΨ.2 V).mp hv).1, U, (hΨ.2 U).mpr ⟨fun x hx => ((hU x).mp hx).1,
    fun b hb hbU => ?_⟩, hU⟩, read⟩
  have hba : b ≠ a := fun e => ((hU b).mp hbU).2 ((read b).mpr (Or.inl e))
  obtain ⟨F, hF, hf⟩ := hA.2 b hb a ha hba
  refine ⟨F, hF, fun x hx => ?_⟩
  have hxn := (hA.1 b hb).1 x hx
  classical
  by_cases h : M.mem x a
  · exact Or.inr (hf x hx h)
  · exact Or.inl ((hU x).mpr ⟨(hΨ.1 x).mpr (Or.inl hxn), fun hv => ((read x).mp hv).elim
      (fun e => psi_ad_not_nat_l I Z hA ha (e ▸ hxn)) h⟩)

end YesMetaZFC.SetTheory.Topology
