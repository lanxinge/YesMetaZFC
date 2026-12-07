import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Ord.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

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

set_predicate id_base_native_d / id_base_m (D J) in M satisfies id_base_native_sat_l :=
  ⟪(∀ x2 ∈ J, x2 ⊆ D) ∧ (∃ x3, (∀ x4 ∈ x3, ⊥) ∧ x3 ∈ J) ∧ (∀ x5 ∈ J,  ∀ x6, x6 ⊆ x5 → x6 ∈ J) ∧ ∀ x7 ∈ J, 
    ∀ x8 ∈ J,  ∃ x9 ∈ J,  ∀ x10, x10 ∈ x9 ↔ x10 ∈ x7 ∨ x10 ∈ x8⟫

theorem id_base_sat_l {n} (ρ : Env M n) (D J : Term n) :
    Formula.satisfies ρ (id_base_m D J) ↔ Id_base_d (D.eval ρ) (J.eval ρ) := by
  simp only [id_base_m, Id_base_d, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_disj_iff, Formula.satisfies_mem_iff, Formula.satisfies_falsum_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun A B hA => h₃ A hA B, fun A B hA => h₄ A hA B⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun A hA B => h₃ A B hA, fun A hA B => h₄ A B hA⟩⟩

set_predicate Id_proper_d / id_proper_m (D J) in M :=
  ⟪¬ D ∈ J⟫

theorem id_proper_delta_l {n} (D J : Term n) : Formula.IsDelta0 (id_proper_m D J) := .neg (.mem _ _)

set_predicate Id_ideal_d / id_ideal_m (D J) in M :=
  ⟪id_base_sat_l(D, J) ∧ Id_proper_d(D, J)⟫

set_predicate Id_nonprincipal_d / id_nonprincipal_m (D J) in M :=
  ⟪∀ x ∈ D,  ∃ s ∈ J,  ∀ y, y ∈ s ↔ Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

set_predicate Id_bounded_d / id_bounded_m (κ J) in M :=
  ⟪∀ α ∈ κ, α ∈ J⟫

theorem id_bounded_delta_l {n} (κ J : Term n) : Formula.IsDelta0 (id_bounded_m κ J) := .forallMem _ (.mem _ _)

noncomputable def Id_complete_d (κ D J : M.Domain) : Prop :=
  ∀ δ F, M.mem δ κ → Fn0_d δ J F →
    ∃ B, M.mem B J ∧ ∀ x, M.mem x B ↔ M.mem x D ∧ ∃ i A, M.mem i δ ∧ Rd_entry_d i A F ∧ M.mem x A

set_predicate id_complete_native_d / id_complete_m (κ D J) in M satisfies id_complete_native_sat_l :=
  ⟪∀ x3 ∈ κ,  ∀ x4, fn0_sat_l(x3, J, x4) → ∃ x5 ∈ J,  ∀ x6, x6 ∈ x5 ↔ x6 ∈ D ∧ ∃ x7 ∈ x3, 
    ∃ x8, rd_entry0_sat_l(x7, x8, x4) ∧ x6 ∈ x8⟫

theorem id_complete_sat_l (hE : Extensional M) {n} (ρ : Env M n) (κ D J : Term n) :
    Formula.satisfies ρ (id_complete_m κ D J) ↔ Id_complete_d (κ.eval ρ) (D.eval ρ) (J.eval ρ) := by
  simp only [id_complete_m, Id_complete_d, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, fn0_sat_l hE, Formula.satisfies_existsMem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
    rd_entry0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine forall_congr' fun δ => ?_
  constructor
  · intro h F hδ hF
    obtain_dep ⟨B, hBJ, hB⟩ := h hδ F hF
    refine ⟨B, hBJ, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
    exact ⟨fun ⟨i, hi, A, hA⟩ => ⟨i, A, hi, hA⟩, fun ⟨i, A, hi, hA⟩ => ⟨i, hi, A, hA⟩⟩
  · intro h hδ F hF
    obtain_dep ⟨B, hBJ, hB⟩ := h F hδ hF
    refine ⟨B, hBJ, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
    exact ⟨fun ⟨i, A, hi, hA⟩ => ⟨i, hi, A, hA⟩, fun ⟨i, hi, A, hA⟩ => ⟨i, A, hi, hA⟩⟩

set_predicate Id_pos_d / id_pos_m (D J A) in M :=
  ⟪A ⊆ D ∧ ¬ A ∈ J⟫

theorem id_pos_delta_l {n} (D J A : Term n) : Formula.IsDelta0 (id_pos_m D J A) :=
  .conj (.atom _ _ _) (.neg (.mem _ _))

set_predicate Id_pos_carrier_d / id_pos_carrier_m (D J Q) in M :=
  ⟪∀ A, A ∈ Q ↔ Id_pos_d(D, J, A)⟫

noncomputable def Id_normal_d (κ J : M.Domain) : Prop :=
  ∀ S f, Id_pos_d κ J S → Fn0_d S κ f →
    (∀ ξ η, M.mem ξ S → Rd_entry_d ξ η f → M.mem η ξ) →
    ∃ β T, M.mem β κ ∧ Id_pos_d κ J T ∧ ∀ ξ, M.mem ξ T ↔ M.mem ξ S ∧ Rd_entry_d ξ β f

set_predicate id_normal_native_d / id_normal_m (κ J) in M satisfies id_normal_native_sat_l :=
  ⟪∀ x2 x3, Id_pos_d(κ, J, x2) → fn0_sat_l(x2, κ, x3) → (∀ x4 ∈ x2,  ∀ x5, rd_entry0_sat_l(x4, x5, x3) →
    x5 ∈ x4) → ∃ x6 ∈ κ,  ∃ x7, Id_pos_d(κ, J, x7) ∧ ∀ x8, x8 ∈ x7 ↔ x8 ∈ x2 ∧ rd_entry0_sat_l(x8, x6, x3)⟫

theorem id_normal_sat_l (hE : Extensional M) {n} (ρ : Env M n) (κ J : Term n) :
    Formula.satisfies ρ (id_normal_m κ J) ↔ Id_normal_d (κ.eval ρ) (J.eval ρ) := by
  simp only [id_normal_m, Id_normal_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    id_pos_sat_l, fn0_sat_l hE, Formula.satisfies_forallMem_iff, rd_entry0_sat_l hE,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_iff_iff, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  exact forall₂_congr fun _ _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr ⟨fun h ξ η hξ => h ξ hξ η, fun h ξ hξ η => h ξ η hξ⟩
      (exists_congr fun _ => ⟨fun ⟨hβ, T, hT⟩ => ⟨T, hβ, hT⟩, fun ⟨T, hβ, hT⟩ => ⟨hβ, T, hT⟩⟩)

noncomputable def Id_normal_total_d (κ J : M.Domain) : Prop :=
  ∀ S f, Id_pos_d κ J S → Fn0_d κ κ f →
    (∀ ξ η, M.mem ξ S → Rd_entry_d ξ η f → M.mem η ξ) →
    ∃ β T, M.mem β κ ∧ Id_pos_d κ J T ∧ ∀ ξ, M.mem ξ T ↔ M.mem ξ S ∧ Rd_entry_d ξ β f

noncomputable def Id_diag_union_d (κ F D : M.Domain) : Prop :=
  ∀ ξ, M.mem ξ D ↔ M.mem ξ κ ∧ ∃ α A, M.mem α ξ ∧ Rd_entry_d α A F ∧ M.mem ξ A

set_predicate id_diag_union_native_d / id_diag_union_m (κ F D) in M satisfies id_diag_union_native_sat_l :=
  ⟪∀ x3, x3 ∈ D ↔ x3 ∈ κ ∧ ∃ x4 ∈ x3,  ∃ x5, rd_entry0_sat_l(x4, x5, F) ∧ x3 ∈ x5⟫

theorem id_diag_union_sat_l (hE : Extensional M) {n} (ρ : Env M n) (κ F D : Term n) :
    Formula.satisfies ρ (id_diag_union_m κ F D) ↔ Id_diag_union_d (κ.eval ρ) (F.eval ρ) (D.eval ρ) := by
  simp only [id_diag_union_m, Id_diag_union_d, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff, rd_entry0_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  refine forall_congr' fun _ => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨α, hα, A, hA⟩ => ⟨α, A, hα, hA⟩, fun ⟨α, A, hα, hA⟩ => ⟨α, hα, A, hA⟩⟩

private set_predicate id_diag_bad_native_d / id_diag_bad_m (F ξ α) in M satisfies id_diag_bad_native_sat_l :=
  ⟪α ∈ ξ ∧ ∃ x3, rd_entry0_sat_l(α, x3, F) ∧ ξ ∈ x3⟫

private theorem id_diag_bad_sat_l (hE : Extensional M) {d} (ρ : Env M d) (F ξ α : Term d) :
    Formula.satisfies ρ (id_diag_bad_m F ξ α) ↔
      M.mem (α.eval ρ) (ξ.eval ρ) ∧ ∃ A, Rd_entry_d (α.eval ρ) A (F.eval ρ) ∧ M.mem (ξ.eval ρ) A := by
  simp only [id_diag_bad_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff, rd_entry0_sat_l hE, Definitional.Term.eval_weaken]
  rfl

/-- 在 ZF 中从载体幂集分离正集族。 -/
theorem id_pos_carrier_exists_l (hZF : M.Models ZF) (D J : M.Domain) :
    ∃ Q, Id_pos_carrier_d D J Q := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF D
  let φ : Delta0UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)), delta0 := deltaₛ .neg (.mem _ _) }
  obtain_dep ⟨Q, hQ⟩ := KP.separation_exists_d (ZF.modelsKP hZF) φ ⟨fun _ => J, fun _ => J⟩ P
  refine ⟨Q, fun A => (hQ A).trans (and_congr (hP A) ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
  rfl

/-- κ-完备且非主的理想包含所有较小序数。 -/
theorem id_bounded_of_complete_l (hZF : M.Models ZF) {κ J : M.Domain}
    (hκ : M.IsOrdinal κ) (hb : Id_base_d κ J) (hc : Id_complete_d κ κ J)
    (hn : Id_nonprincipal_d κ J) : Id_bounded_d κ J := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 0 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (Formula.extensionalEq .newest (.bound 2))) }
  have hφ ξ s : φ.denote ⟨Fin.elim0, fun _ => κ⟩ ξ s ↔ ∀ y, M.mem y s ↔ y = ξ := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  intro α hα
  obtain_dep ⟨F, hF, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ⟨Fin.elim0, fun _ => κ⟩
    (source := α) (target := J)
    (fun ξ hξ => (hn ξ (hκ.transitive α hα ξ hξ)).imp fun s hs => (hφ ξ s).mpr hs.2)
    (fun _ _ s t hs ht => hZF.1.eq_of_same_members s t fun y =>
      ((hφ _ s).mp hs y).trans ((hφ _ t).mp ht y).symm)
    (fun ξ s hξ hs => by
      obtain_dep ⟨s', hs', sing⟩ := hn ξ (hκ.transitive α hα ξ hξ)
      have eq := hZF.1.eq_of_same_members s s' fun y => ((hφ ξ s).mp hs y).trans (sing y).symm
      exact eq ▸ hs')
  obtain_dep ⟨B, hBJ, hB⟩ := hc α F hα (fn0_of_function_l (ZF.modelsKP hZF) hF)
  apply hb.2.2.1 B α hBJ
  intro ξ hξ
  obtain_dep ⟨s, _, hξs⟩ := hF.2.2 ξ hξ
  have sing := (hφ ξ s).mp ((read ξ s).mp hξs).2
  exact (hB ξ).mpr ⟨hκ.transitive α hα ξ hξ, ξ, s, hξ, hξs, (sing ξ).mpr rfl⟩

/-- 只限正集上的退化正规性与全域函数版在 ZF 中等价。 -/
theorem id_normal_total_iff_l (hZF : M.Models ZF) {κ J : M.Domain} :
    Id_normal_d κ J ↔ Id_normal_total_d κ J := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  constructor
  · intro hn S f hS hf reg
    obtain_dep ⟨R, hR⟩ := res0_exists_l (ZF.modelsKP hZF) f S κ
    have lift {a b} (h : Rd_entry_d a b R) : Rd_entry_d a b f := ⟨h.choose, h.choose_spec.1, hR.1 _ h.choose_spec.2⟩
    have hRS : Fn0_d S κ R := ⟨hR.2.1,
      fun a ha => (hf.2.1 a (hS.1 a ha)).imp fun b hb => ⟨hb.1, (hR.2.2 a ha b hb.1).mpr hb.2⟩,
      fun a ha b _ c _ hab hac => hf.2.2 a (hS.1 a ha) b (hf.bound_l (lift hab)).2 c (hf.bound_l (lift hac)).2
        (lift hab) (lift hac)⟩
    obtain_dep ⟨β, T, hβ, hT, fiber⟩ := hn S R hS hRS (fun ξ η hξ hξη => reg ξ η hξ (lift hξη))
    exact ⟨β, T, hβ, hT, fun ξ => (fiber ξ).trans (and_congr_right fun hξ =>
      ⟨fun h => lift h, fun h => (hR.2.2 ξ hξ β hβ).mpr h⟩)⟩
  · intro hn S f hS hf reg
    let φ : BinarySchema 2 := {
      code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2)))
        (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq (.bound 1) .newest)) }
    let ρ : Env M 2 := ⟨Fin.cases f (fun _ => S), fun _ => κ⟩
    have sat ξ η : φ.denote ρ ξ η ↔
        (M.mem ξ S ∧ Rd_entry_d ξ η f) ∨ (¬ M.mem ξ S ∧ ξ = η) := by
      simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push]
      rfl
    obtain_dep ⟨g, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := κ) (target := κ)
      (fun ξ _ => by
        by_cases hξ : M.mem ξ S
        · obtain_dep ⟨η, _, hξη⟩ := hf.2.1 ξ hξ
          exact ⟨η, (sat ξ η).mpr (.inl ⟨hξ, hξη⟩)⟩
        · exact ⟨ξ, (sat ξ ξ).mpr (.inr ⟨hξ, rfl⟩)⟩)
      (fun ξ _ η ζ hη hζ => by
        rcases (sat ξ η).mp hη with hη | hη <;> rcases (sat ξ ζ).mp hζ with hζ | hζ
        · exact hf.2.2 ξ hη.1 η (hf.bound_l hη.2).2 ζ (hf.bound_l hζ.2).2 hη.2 hζ.2
        · exact (hζ.1 hη.1).elim
        · exact (hη.1 hζ.1).elim
        · exact hη.2.symm.trans hζ.2)
      (fun ξ η hξ h => by
        rcases (sat ξ η).mp h with h | h
        · exact (hf.bound_l h.2).2
        · exact h.2 ▸ hξ)
    have hgf {ξ η} (hξ : M.mem ξ S) : Rd_entry_d ξ η g ↔ Rd_entry_d ξ η f := by
      refine ⟨fun h => ?_, fun h => (read ξ η).mpr ⟨hS.1 ξ hξ, (sat ξ η).mpr (.inl ⟨hξ, h⟩)⟩⟩
      rcases (sat ξ η).mp ((read ξ η).mp h).2 with h' | h'
      · exact h'.2
      · exact (h'.1 hξ).elim
    obtain_dep ⟨β, T, hβ, hT, fiber⟩ := hn S g hS (fn0_of_function_l (ZF.modelsKP hZF) hg)
      (fun ξ η hξ hξη => reg ξ η hξ ((hgf hξ).mp hξη))
    exact ⟨β, T, hβ, hT, fun ξ => (fiber ξ).trans (and_congr_right fun hξ => hgf hξ)⟩

/-- ZF 中对任意序数长集族存在对角并。 -/
theorem id_diag_union_exists_l (hZF : M.Models ZF) (κ F : M.Domain) :
    ∃ D, Id_diag_union_d κ F D := by
  let φ : UnarySchema 1 := {
    code := closedₛ Formula.existsMem .newest (.existsE (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ⟨fun _ => F, fun _ => F⟩ κ
  refine ⟨D, fun ξ => (hD ξ).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Term.eval_bound]
  exact ⟨fun ⟨α, hα, A, hA⟩ => ⟨α, A, hα, hA⟩, fun ⟨α, A, hα, hA⟩ => ⟨α, hα, A, hA⟩⟩

/-- ZF 中正规理想对全部 κ 长集族的对角并封闭；不消费选择公理。 -/
theorem id_diagonal_union_l (hZF : M.Models ZF) {κ J F : M.Domain}
    (hκ : M.IsOrdinal κ) (hb : Id_base_d κ J) (hn : Id_normal_d κ J) (hF : Fn0_d κ J F) :
    ∃ D, Id_diag_union_d κ F D ∧ M.mem D J := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨D, hD⟩ := id_diag_union_exists_l hZF κ F
  refine ⟨D, hD, Classical.byContradiction fun hDJ => ?_⟩
  have hDpos : Id_pos_d κ J D := ⟨fun ξ hξ => ((hD ξ).mp hξ).1, hDJ⟩
  let bad ξ α := M.mem α ξ ∧ ∃ A, Rd_entry_d α A F ∧ M.mem ξ A
  let φ : BinarySchema 1 := {
    code := closedₛ .conj (id_diag_bad_m (.bound 2) (.bound 1) .newest)
      (Formula.forallMem .newest (.neg (id_diag_bad_m (.bound 3) (.bound 2) .newest))) }
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have hφ ξ α : φ.denote ρ ξ α ↔ bad ξ α ∧ ∀ γ, M.mem γ α → ¬ bad ξ γ := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, id_diag_bad_sat_l hZF.1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨f, hf, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := D) (target := κ)
    (fun ξ hξ => by
      let ψ : UnarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
        (.mem (.bound 2) .newest)) }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hZF ψ ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push ξ) ξ
      have hs α : M.mem α S ↔ bad ξ α := by
        refine (hS α).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
        rfl
      obtain_dep ⟨_, α, A, hαξ, haF, hξA⟩ := (hD ξ).mp hξ
      obtain_dep ⟨γ, hγS, hmin⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨α, (hs α).mpr ⟨hαξ, A, haF, hξA⟩⟩
      exact ⟨γ, (hφ ξ γ).mpr ⟨(hs γ).mp hγS, fun δ hδ hbad => hmin δ ((hs δ).mpr hbad) hδ⟩⟩)
    (fun ξ hξ α β hα hβ => by
      obtain_dep ⟨ha, ma⟩ := (hφ ξ α).mp hα
      obtain_dep ⟨hb, mb⟩ := (hφ ξ β).mp hβ
      have hξκ := ((hD ξ).mp hξ).1
      rcases hκ.wellOrder.linear.compare α (hκ.transitive ξ hξκ α ha.1) β (hκ.transitive ξ hξκ β hb.1)
          with eq | lt | gt
      · exact hZF.1.eq_of_same_members α β eq
      · exact (mb α lt ha).elim
      · exact (ma β gt hb).elim)
    (fun ξ α hξ h => hκ.transitive ξ ((hD ξ).mp hξ).1 α ((hφ ξ α).mp h).1.1)
  obtain_dep ⟨β, T, hβκ, hT, fiber⟩ := hn D f hDpos (fn0_of_function_l (ZF.modelsKP hZF) hf)
    (fun ξ η hξ hξη => ((hφ ξ η).mp ((read ξ η).mp hξη).2).1.1)
  obtain_dep ⟨A, hAJ, hβA⟩ := hF.2.1 β hβκ
  apply hT.2
  apply hb.2.2.1 A T hAJ
  intro ξ hξT
  obtain ⟨_, hξβ⟩ := (fiber ξ).mp hξT
  obtain_dep ⟨A', hβA', hξA'⟩ := ((hφ ξ β).mp ((read ξ β).mp hξβ).2).1.2
  have eq := hF.2.2 β hβκ A' (hF.bound_l hβA').2 A hAJ hβA' hβA
  exact eq ▸ hξA'

end YesMetaZFC.SetTheory.Ideal
