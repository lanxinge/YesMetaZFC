import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Ord.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 集合理想的内部语法与基础性质

定义载体上的真理想、非主性、有界性、κ-完备性、正集族与正规性，
并给出纯 ZF 下的完整对角并引理及总函数刻画，不消费选择公理。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Id_base_d (D J : M.Domain) : Prop :=
  (∀ A, M.mem A J → M.MemberSubset A D) ∧
  (∃ o, (∀ x, ¬ M.mem x o) ∧ M.mem o J) ∧
  (∀ A B, M.mem A J → M.MemberSubset B A → M.mem B J) ∧
  (∀ A B, M.mem A J → M.mem B J → ∃ C, M.mem C J ∧ ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B)

set_predicate existing Id_base_d / id_base_m (D J) in M :=
  ⟪(∀ A ∈ J, A ⊆ D) ∧ (∃ o, (∀ x, ¬ x ∈ o) ∧ o ∈ J) ∧
    (∀ A B, A ∈ J → B ⊆ A → B ∈ J) ∧
    (∀ A B, A ∈ J → B ∈ J → ∃ C ∈ J, ∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B)⟫

set_predicate Id_proper_d / id_proper_m (D J) in M :=
  ⟪¬ D ∈ J⟫

theoremₛ id_proper_delta_l {n} (D J : Term n) : Formula.IsDelta0 (id_proper_m D J) := .neg (.mem _ _)

set_predicate Id_ideal_d / id_ideal_m (D J) in M :=
  ⟪Id_base_d(D, J) ∧ Id_proper_d(D, J)⟫

set_predicate Id_nonprincipal_d / id_nonprincipal_m (D J) in M :=
  ⟪∀ x ∈ D,  ∃ s ∈ J,  ∀ y, y ∈ s ↔ Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

set_predicate Id_bounded_d / id_bounded_m (κ J) in M :=
  ⟪∀ α ∈ κ, α ∈ J⟫

theoremₛ id_bounded_delta_l {n} (κ J : Term n) : Formula.IsDelta0 (id_bounded_m κ J) := .forallMem _ (.mem _ _)

noncomputable def Id_complete_d (κ D J : M.Domain) : Prop :=
  ∀ δ F, M.mem δ κ → Fn0_d δ J F →
    ∃ B, M.mem B J ∧ ∀ x, M.mem x B ↔ M.mem x D ∧ ∃ i A, M.mem i δ ∧ Rd_entry_d i A F ∧ M.mem x A

set_predicate existing Id_complete_d / id_complete_m (κ D J) in M :=
  ⟪∀ δ F, δ ∈ κ → fn0_sat_l(δ, J, F) →
    ∃ B ∈ J, ∀ x, x ∈ B ↔ x ∈ D ∧ ∃ i A, i ∈ δ ∧ rd_entry0_sat_l(i, A, F) ∧ x ∈ A⟫

set_predicate Id_pos_d / id_pos_m (D J A) in M :=
  ⟪A ⊆ D ∧ ¬ A ∈ J⟫

theoremₛ id_pos_delta_l {n} (D J A : Term n) : Formula.IsDelta0 (id_pos_m D J A) :=
  .conj (.atom _ _ _) (.neg (.mem _ _))

set_predicate Id_pos_carrier_d / id_pos_carrier_m (D J Q) in M :=
  ⟪∀ A, A ∈ Q ↔ Id_pos_d(D, J, A)⟫

noncomputable def Id_normal_d (κ J : M.Domain) : Prop :=
  ∀ S f, Id_pos_d κ J S → Fn0_d S κ f →
    (∀ ξ η, M.mem ξ S → Rd_entry_d ξ η f → M.mem η ξ) →
    ∃ β T, M.mem β κ ∧ Id_pos_d κ J T ∧ ∀ ξ, M.mem ξ T ↔ M.mem ξ S ∧ Rd_entry_d ξ β f

set_predicate existing Id_normal_d / id_normal_m (κ J) in M :=
  ⟪∀ S f, Id_pos_d(κ, J, S) → fn0_sat_l(S, κ, f) →
    (∀ ξ η, ξ ∈ S → rd_entry0_sat_l(ξ, η, f) → η ∈ ξ) →
    ∃ β T, β ∈ κ ∧ Id_pos_d(κ, J, T) ∧ ∀ ξ, ξ ∈ T ↔ ξ ∈ S ∧ rd_entry0_sat_l(ξ, β, f)⟫

noncomputable def Id_normal_total_d (κ J : M.Domain) : Prop :=
  ∀ S f, Id_pos_d κ J S → Fn0_d κ κ f →
    (∀ ξ η, M.mem ξ S → Rd_entry_d ξ η f → M.mem η ξ) →
    ∃ β T, M.mem β κ ∧ Id_pos_d κ J T ∧ ∀ ξ, M.mem ξ T ↔ M.mem ξ S ∧ Rd_entry_d ξ β f

noncomputable def Id_diag_union_d (κ F D : M.Domain) : Prop :=
  ∀ ξ, M.mem ξ D ↔ M.mem ξ κ ∧ ∃ α A, M.mem α ξ ∧ Rd_entry_d α A F ∧ M.mem ξ A

set_predicate existing Id_diag_union_d / id_diag_union_m (κ F D) in M :=
  ⟪∀ ξ, ξ ∈ D ↔ ξ ∈ κ ∧ ∃ α A, α ∈ ξ ∧ rd_entry0_sat_l(α, A, F) ∧ ξ ∈ A⟫

section
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K

/-- 在 ZF 中从载体幂集分离正集族。 -/
theoremₛ id_pos_carrier_exists_l (hZF : M.Models ZF) (D J : M.Domain) :
    ∃ Q, Id_pos_carrier_d D J Q := by
  letₛ Q := ⟪A ∈ 𝒫(D) | A ∉ J⟫
  exact ⟨Q, hQ⟩

/-- κ-完备且非主的理想包含所有较小序数。 -/
theoremₛ id_bounded_of_complete_l (hZF) {κ J}
    (hκ : M.IsOrdinal κ) (hb : Id_base_d κ J) (hc : Id_complete_d κ κ J)
    (hn : Id_nonprincipal_d κ J) : Id_bounded_d κ J := by
  intro α hα
  letₛ (point) F := ⟪ξ ∈ α ↦ s ∈ J | ∀ y, y ∈ s ↔ y = ξ⟫ using I with hF, read
  case value =>
    intro ξ hξ
    obtain_dep ⟨s, hs, sing⟩ := hn ξ (hκ.transitive α hα ξ hξ)
    exact ⟨s, hs, sing, fun s' hs' => hZF.1.eq_of_same_members s s' fun y => (sing y).trans (hs' y).symm⟩
  obtain_dep ⟨B, hBJ, hB⟩ := hc α F hα (fn0_of_function_l K hF)
  apply hb.2.2.1 B α hBJ
  intro ξ hξ
  obtain_dep ⟨s, _, hξs⟩ := hF.2.2 ξ hξ
  have sing := ((read ξ s).mp hξs).2
  exact (hB ξ).mpr ⟨hκ.transitive α hα ξ hξ, ξ, s, hξ, hξs, (sing ξ).mpr rfl⟩

/-- 只限正集上的退化正规性与全域函数版在 ZF 中等价。 -/
theoremₛ id_normal_total_iff_l (hZF) {κ J : M.Domain} :
    Id_normal_d κ J ↔ Id_normal_total_d κ J := by
  constructor
  · intro hn S f hS hf reg
    obtain_dep ⟨R, hR⟩ := res0_exists_l K f S κ
    have lift {a b} (h : Rd_entry_d a b R) : Rd_entry_d a b f := ⟨h.choose, h.choose_spec.1, hR.1 _ h.choose_spec.2⟩
    have hRS : Fn0_d S κ R := ⟨hR.2.1,
      fun a ha => (hf.2.1 a (hS.1 a ha)).imp fun b hb => ⟨hb.1, (hR.2.2 a ha b hb.1).mpr hb.2⟩,
      fun a ha b _ c _ hab hac => hf.2.2 a (hS.1 a ha) b (hf.bound_l (lift hab)).2 c (hf.bound_l (lift hac)).2
        (lift hab) (lift hac)⟩
    obtain_dep ⟨β, T, hβ, hT, fiber⟩ := hn S R hS hRS (fun ξ η hξ hξη => reg ξ η hξ (lift hξη))
    exact ⟨β, T, hβ, hT, fun ξ => (fiber ξ).trans (and_congr_right fun hξ =>
      ⟨fun h => lift h, fun h => (hR.2.2 ξ hξ β hβ).mpr h⟩)⟩
  · intro hn S f hS hf reg
    letₛ (point) g := ⟪ξ ∈ κ ↦ η ∈ κ | (ξ ∈ S ∧ Rd_entry_d(ξ, η, f)) ∨ (ξ ∉ S ∧ ξ = η)⟫ using I with hg, read
    case value =>
      intro ξ hξ
      by_cases hξS : M.mem ξ S
      · obtain_dep ⟨η, hη, hξη⟩ := hf.2.1 ξ hξS
        refine ⟨η, hη, .inl ⟨hξS, hξη⟩, fun ζ hζ => ?_⟩
        rcases hζ with hζ | hζ
        · exact hf.2.2 ξ hξS η hη ζ (hf.bound_l hζ.2).2 hξη hζ.2
        · exact (hζ.1 hξS).elim
      · refine ⟨ξ, hξ, .inr ⟨hξS, rfl⟩, fun ζ hζ => ?_⟩
        rcases hζ with hζ | hζ
        · exact (hξS hζ.1).elim
        · exact hζ.2
    have hgf {ξ η} (hξ : M.mem ξ S) : Rd_entry_d ξ η g ↔ Rd_entry_d ξ η f := by
      refine ⟨fun h => ?_, fun h => (read ξ η).mpr ⟨hS.1 ξ hξ, (.inl ⟨hξ, h⟩)⟩⟩
      rcases ((read ξ η).mp h).2 with h' | h'
      · exact h'.2
      · exact (h'.1 hξ).elim
    obtain_dep ⟨β, T, hβ, hT, fiber⟩ := hn S g hS (fn0_of_function_l K hg)
      (fun ξ η hξ hξη => reg ξ η hξ ((hgf hξ).mp hξη))
    exact ⟨β, T, hβ, hT, fun ξ => (fiber ξ).trans (and_congr_right fun hξ => hgf hξ)⟩

/-- ZF 中对任意序数长集族存在对角并。 -/
theoremₛ id_diag_union_exists_l (hZF) (κ F : M.Domain) :
    ∃ D, Id_diag_union_d κ F D := by
  letₛ D := ⟪ξ ∈ κ | ∃ α A, α ∈ ξ ∧ rd_entry0_sat_l(α, A, F) ∧ ξ ∈ A⟫
  exact ⟨D, hD⟩

/-- ZF 中正规理想对全部 κ 长集族的对角并封闭；不消费选择公理。 -/
theoremₛ id_diagonal_union_l (hZF) {κ J F}
    (hκ hb) (hn : Id_normal_d κ J) (hF : Fn0_d κ J F) :
    ∃ D, Id_diag_union_d κ F D ∧ M.mem D J := by
  classical
  obtain_dep ⟨D, hD⟩ := id_diag_union_exists_l hZF κ F
  refine ⟨D, hD, Classical.byContradiction fun hDJ => ?_⟩
  have hDpos : Id_pos_d κ J D := ⟨fun ξ hξ => ((hD ξ).mp hξ).1, hDJ⟩
  letₛ f := ⟪ξ ∈ D ↦ α ∈ κ |
    (α ∈ ξ ∧ ∃ A, rd_entry0_sat_l(α, A, F) ∧ ξ ∈ A) ∧
    ∀ γ ∈ α, ¬ (γ ∈ ξ ∧ ∃ A, rd_entry0_sat_l(γ, A, F) ∧ ξ ∈ A)⟫ using I with hf, read
  case total =>
    intro ξ hξ
    letₛ S := ⟪α ∈ ξ | ∃ A, rd_entry0_sat_l(α, A, F) ∧ ξ ∈ A⟫
    obtain_dep ⟨_, α, A, hαξ, haF, hξA⟩ := (hD ξ).mp hξ
    obtain_dep ⟨γ, hγS, hmin⟩ := KP.mem_minimal_exists_d K ⟨α, (hS α).mpr ⟨hαξ, A, haF, hξA⟩⟩
    exact ⟨γ, (hS γ).mp hγS, fun δ hδ hbad => hmin δ ((hS δ).mpr hbad) hδ⟩
  case unique =>
    intro ξ hξ α β hα hβ
    have hξκ := ((hD ξ).mp hξ).1
    rcases hκ.wellOrder.linear.compare α (hκ.transitive ξ hξκ α hα.1.1) β (hκ.transitive ξ hξκ β hβ.1.1)
        with eq | lt | gt
    · exact hZF.1.eq_of_same_members α β eq
    · exact (hβ.2 α lt hα.1).elim
    · exact (hα.2 β gt hβ.1).elim
  case bound =>
    exact fun ξ α hξ h => hκ.transitive ξ ((hD ξ).mp hξ).1 α h.1.1
  obtain_dep ⟨β, T, hβκ, hT, fiber⟩ := hn D f hDpos (fn0_of_function_l K hf)
    (fun ξ η hξ hξη => ((read ξ η).mp hξη).2.1.1)
  obtain_dep ⟨A, hAJ, hβA⟩ := hF.2.1 β hβκ
  apply hT.2
  apply hb.2.2.1 A T hAJ
  intro ξ hξT
  obtain ⟨_, hξβ⟩ := (fiber ξ).mp hξT
  obtain_dep ⟨A', hβA', hξA'⟩ := ((read ξ β).mp hξβ).2.1.2
  have eq := hF.2.2 β hβκ A' (hF.bound_l hβA').2 A hAJ hβA' hβA
  exact eq ▸ hξA'

end

end YesMetaZFC.SetTheory.Ideal
