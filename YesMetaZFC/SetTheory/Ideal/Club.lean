import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 序数闭无界集与 Δ₀ 绝对性

定义序数累积点、闭无界集与平稳集，提供纯粹的 Δ₀ 语法与沿成员满单射的
跨结构绝对性，并在 KP 强度下给出自我、尾集与后继排斥引理。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u v
variable {M : Structure.{u}}

set_predicate Oc_acc_d / oc_acc_m (C α) in M :=
  ⟪(∃ ξ ∈ α, ξ ∈ C) ∧ ∀ β ∈ α,  ∃ ξ' ∈ α, β ∈ ξ' ∧ ξ' ∈ C⟫

theorem oc_acc_delta_l {n} (C α : Term n) : Formula.IsDelta0 (oc_acc_m C α) :=
  .conj (.existsMem _ (.mem _ _)) (.forallMem _ (.existsMem _ (.conj (.mem _ _) (.mem _ _))))

set_predicate Oc_closed_d / oc_closed_m (κ C) in M :=
  ⟪C ⊆ κ ∧ ∀ α ∈ κ, Oc_acc_d(C, α) → α ∈ C⟫

theorem oc_closed_delta_l {n} (κ C : Term n) : Formula.IsDelta0 (oc_closed_m κ C) :=
  .conj (.atom _ _ _) (.forallMem _ (.imp (oc_acc_delta_l ..) (.mem _ _)))

set_predicate Oc_unbounded_d / oc_unbounded_m (κ C) in M :=
  ⟪∀ β ∈ κ,  ∃ α ∈ C, β ∈ α⟫

theorem oc_unbounded_delta_l {n} (κ C : Term n) : Formula.IsDelta0 (oc_unbounded_m κ C) :=
  .forallMem _ (.existsMem _ (.mem _ _))

set_predicate Oc_club_d / oc_club_m (κ C) in M :=
  ⟪Oc_closed_d(κ, C) ∧ Oc_unbounded_d(κ, C)⟫

theorem oc_club_delta_l {n} (κ C : Term n) : Formula.IsDelta0 (oc_club_m κ C) :=
  .conj (oc_closed_delta_l ..) (oc_unbounded_delta_l ..)

set_predicate Oc_stationary_d / oc_stationary_m (κ S) in M :=
  ⟪S ⊆ κ ∧ ∀ C, Oc_club_d(κ, C) → ∃ α ∈ S, α ∈ C⟫

theorem Oc_acc_d.limit_l {C α : M.Domain} (hα : M.IsOrdinal α) (h : Oc_acc_d C α) :
    M.IsLimitOrdinal α :=
  ⟨hα, h.1.imp fun _ hx => hx.1, fun β hβ => (h.2 β hβ).imp fun _ hξ => ⟨hξ.1, hξ.2.1⟩⟩

theorem Oc_acc_d.not_empty_l {C α : M.Domain} (he : ∀ x, ¬ M.mem x α) : ¬ Oc_acc_d C α :=
  fun h => h.1.elim fun x hx => he x hx.1

theorem Oc_acc_d.not_successor_l (hKP : M.Models KP) {C α γ : M.Domain}
    (hα : M.IsOrdinal α) (hs : M.SuccessorOf α γ) : ¬ Oc_acc_d C α := by
  intro h
  obtain ⟨ξ, hξα, hγξ, _⟩ := h.2 γ hs.predecessor_mem
  rcases (hs ξ).mp hξα with hξγ | hsame
  · exact KP.mem_irrefl_d hKP γ ((hα.mem hs.predecessor_mem).transitive ξ hξγ γ hγξ)
  · exact KP.mem_irrefl_d hKP γ (hKP.1.eq_of_same_members ξ γ hsame ▸ hγξ)

theorem Oc_club_d.mem_of_limit_subset_l {κ C α : M.Domain} (hC : Oc_club_d κ C)
    (hα : M.IsLimitOrdinal α) (hακ : M.mem α κ)
    (h : ∀ β, M.mem β α → ∃ ξ, M.mem ξ α ∧ M.mem β ξ ∧ M.mem ξ C) : M.mem α C := by
  obtain ⟨β, hβ⟩ := hα.2.1
  obtain ⟨ξ, hξα, _, hξC⟩ := h β hβ
  exact hC.1.2 α hακ ⟨⟨ξ, hξα, hξC⟩, h⟩

section Transfer

variable {E : Structure.{v}} (e : M.Domain → E.Domain)
  (hi : Function.Injective e) (he : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include hi he

theorem oc_acc_transfer_l (C α : M.Domain) :
    Oc_acc_d (M := E) (e C) (e α) ↔ Oc_acc_d (M := M) C α := by
  constructor
  · rintro ⟨⟨y, hyα, hyC⟩, h⟩
    obtain ⟨ξ, hξα, rfl⟩ := (he α y).mp hyα
    obtain ⟨ξ', hξ'C, hξeq⟩ := (he C (e ξ)).mp hyC
    refine ⟨⟨ξ, hξα, hi hξeq ▸ hξ'C⟩, fun β hβ => ?_⟩
    obtain ⟨z, hzα, hβz, hzC⟩ := h (e β) ((he α (e β)).mpr ⟨β, hβ, rfl⟩)
    obtain ⟨η, hηα, rfl⟩ := (he α z).mp hzα
    obtain ⟨η', hη'C, hηeq⟩ := (he C (e η)).mp hzC
    obtain ⟨β', hβ'η, hβeq⟩ := (he η (e β)).mp hβz
    exact ⟨η, hηα, hi hβeq ▸ hβ'η, hi hηeq ▸ hη'C⟩
  · rintro ⟨⟨ξ, hξα, hξC⟩, h⟩
    refine ⟨⟨e ξ, (he α (e ξ)).mpr ⟨ξ, hξα, rfl⟩, (he C (e ξ)).mpr ⟨ξ, hξC, rfl⟩⟩, fun y hy => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := (he α y).mp hy
    obtain ⟨ξ, hξα, hβξ, hξC⟩ := h β hβ
    exact ⟨e ξ, (he α (e ξ)).mpr ⟨ξ, hξα, rfl⟩, (he ξ (e β)).mpr ⟨β, hβξ, rfl⟩,
      (he C (e ξ)).mpr ⟨ξ, hξC, rfl⟩⟩

theorem oc_closed_transfer_l (κ C : M.Domain) :
    Oc_closed_d (M := E) (e κ) (e C) ↔ Oc_closed_d (M := M) κ C := by
  constructor
  · rintro ⟨hsub, hcl⟩
    refine ⟨fun x hx => ?_, fun α hα hacc => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := (he κ (e x)).mp (hsub (e x) ((he C (e x)).mpr ⟨x, hx, rfl⟩))
      exact hi hyx ▸ hy
    · obtain ⟨y, hy, hyα⟩ := (he C (e α)).mp
        (hcl (e α) ((he κ (e α)).mpr ⟨α, hα, rfl⟩) ((oc_acc_transfer_l e hi he C α).mpr hacc))
      exact hi hyα ▸ hy
  · rintro ⟨hsub, hcl⟩
    refine ⟨fun y hy => ?_, fun y hy hacc => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (he C y).mp hy
      exact (he κ (e x)).mpr ⟨x, hsub x hx, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := (he κ y).mp hy
      exact (he C (e α)).mpr ⟨α, hcl α hα ((oc_acc_transfer_l e hi he C α).mp hacc), rfl⟩

theorem oc_unbounded_transfer_l (κ C : M.Domain) :
    Oc_unbounded_d (M := E) (e κ) (e C) ↔ Oc_unbounded_d (M := M) κ C := by
  constructor
  · intro hunb β hβ
    obtain ⟨y, hyC, hβy⟩ := hunb (e β) ((he κ (e β)).mpr ⟨β, hβ, rfl⟩)
    obtain ⟨α, hαC, rfl⟩ := (he C y).mp hyC
    obtain ⟨β', hβ'α, hβeq⟩ := (he α (e β)).mp hβy
    exact ⟨α, hαC, hi hβeq ▸ hβ'α⟩
  · intro hunb y hy
    obtain ⟨β, hβ, rfl⟩ := (he κ y).mp hy
    obtain ⟨α, hαC, hβα⟩ := hunb β hβ
    exact ⟨e α, (he C (e α)).mpr ⟨α, hαC, rfl⟩, (he α (e β)).mpr ⟨β, hβα, rfl⟩⟩

/-- 闭无界性沿任意成员满单射绝对保持与反射。 -/
theorem oc_club_transfer_l (κ C : M.Domain) :
    Oc_club_d (M := E) (e κ) (e C) ↔ Oc_club_d (M := M) κ C :=
  and_congr (oc_closed_transfer_l e hi he κ C) (oc_unbounded_transfer_l e hi he κ C)

end Transfer

/-- 任意非零极限序数自身是闭无界集，因而是平稳集。 -/
theorem oc_self_club_l {κ : M.Domain} (hκ : M.IsLimitOrdinal κ) : Oc_club_d κ κ :=
  ⟨⟨fun _ h => h, fun _ h _ => h⟩, hκ.2.2⟩

theorem oc_stationary_self_l {κ : M.Domain} (hκ : M.IsLimitOrdinal κ) : Oc_stationary_d κ κ :=
  ⟨fun _ h => h, fun _ hC =>
    let ⟨β, hβ⟩ := hκ.2.1
    let ⟨α, hαC, _⟩ := hC.2 β hβ
    ⟨α, hC.1.1 α hαC, hαC⟩⟩

/-- KP 中任意小于极限序数 κ 的尾集 {α ∈ κ : γ ∈ α} 为闭无界集。 -/
theorem oc_tail_club_l (hKP : M.Models KP) {κ γ : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (hγ : M.mem γ κ) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔ M.mem α κ ∧ M.mem γ α := by
  let φ : Delta0UnarySchema 1 := { body := .mem (.bound 1) .newest, delta0 := .mem _ _ }
  obtain ⟨C, hC⟩ := KP.separation_exists_d hKP φ ⟨fun _ => γ, fun _ => γ⟩ κ
  have spec α : M.mem α C ↔ M.mem α κ ∧ M.mem γ α := by
    refine (hC α).trans (and_congr_right fun _ => ?_)
    simp only [φ, Formula.satisfies_mem_iff, Term.eval_bound_one_push, Definitional.Term.eval_newest]
    rfl
  refine ⟨C, ⟨⟨fun α hα => ((spec α).mp hα).1, fun α hακ ⟨⟨ξ, hξα, hξC⟩, _⟩ => ?_⟩, fun β hβ => ?_⟩, spec⟩
  · exact (spec α).mpr ⟨hακ, (hκ.1.mem hακ).transitive ξ hξα γ ((spec ξ).mp hξC).2⟩
  · rcases hκ.1.wellOrder.linear.compare β hβ γ hγ with hsame | hβγ | hγβ
    · obtain ⟨α, hακ, hβα⟩ := hκ.2.2 β hβ
      exact ⟨α, (spec α).mpr ⟨hακ, hKP.1.eq_of_same_members β γ hsame ▸ hβα⟩, hβα⟩
    · obtain ⟨α, hακ, hγα⟩ := hκ.2.2 γ hγ
      exact ⟨α, (spec α).mpr ⟨hακ, hγα⟩, (hκ.1.mem hακ).transitive γ hγα β hβγ⟩
    · obtain ⟨α, hακ, hβα⟩ := hκ.2.2 β hβ
      exact ⟨α, (spec α).mpr ⟨hακ, (hκ.1.mem hακ).transitive β hβα γ hγβ⟩, hβα⟩

end YesMetaZFC.SetTheory.Ideal
