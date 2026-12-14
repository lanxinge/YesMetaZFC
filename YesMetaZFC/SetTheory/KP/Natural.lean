import YesMetaZFC.SetTheory.KP.Transitive
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # KPi 中的内部自然数

用遗传的“空或后继”条件作 Δ₀ 分离，再由公式成员归纳证明最小性。
这里的有限性由模型解释，允许非标准自然数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

namespace KP

set_predicate succ0_native_d / succ0_m (s x) in M satisfies succ0_native_sat_l :=
  ⟪x ∈ s ∧ x ⊆ s ∧ ∀ x2 ∈ s, x2 ∈ x ∨ Formula.satisfies_extensionalEq_iff_eq(x2, x)⟫

theoremₛ succ0_delta_l {n} (s x : Term n) : Formula.IsDelta0 (succ0_m s x) :=
  .conj (.mem _ _) (.conj (.atom _ _ _) (.forallMem _ (.disj (.mem _ _) (.atom _ _ _))))

theoremₛ succ0_sat_l (hE : Extensional M) .. (ρ : Env M n) (s x) :
    Formula.satisfies ρ (succ0_m s x) ↔ M.SuccessorOf (s.eval ρ) (x.eval ρ) := by
  simp only [succ0_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨hx, hs, h⟩ a
    exact ⟨fun ha => (h a ha).imp_right (fun (he : a = x.eval ρ) => he ▸ (fun _ => Iff.rfl)),
      fun ha => ha.elim (hs a) (fun he => (hE.eq_of_same_members _ _ he).symm ▸ hx)⟩
  · intro h
    exact ⟨h.predecessor_mem, fun a ha => (h a).mpr (Or.inl ha),
      fun a ha => ((h a).mp ha).imp_right (hE.eq_of_same_members _ _)⟩

set_predicate N0_base_d / n0_base_m (x) in M :=
  ⟪(∀ a ∈ x, ⊥) ∨ ∃ y ∈ x, succ0_sat_l(x, y)⟫

theoremₛ n0_base_delta_l .. (x) : Formula.IsDelta0 (n0_base_m x) :=
  .disj (.forallMem _ .falsum) (.existsMem _ (succ0_delta_l ..))

set_predicate N0_d / n0_m (x) in M :=
  ⟪Formula.satisfies_isTransitive_iff(x) ∧ N0_base_d(x) ∧ ∀ a ∈ x, Formula.satisfies_isTransitive_iff(a) ∧
    N0_base_d(a)⟫

theoremₛ n0_delta_l .. (x) : Formula.IsDelta0 (n0_m x) :=
  .conj (Formula.isTransitive_delta0 _) (.conj (n0_base_delta_l _)
    (.forallMem _ (.conj (Formula.isTransitive_delta0 _) (n0_base_delta_l _))))

theoremₛ N0_d.mem_l {x y} (h : N0_d x) (hy : M.mem y x) : N0_d y :=
  ⟨(h.2.2 y hy).1, (h.2.2 y hy).2, fun a ha => h.2.2 a (h.1 y hy a ha)⟩

theoremₛ n0_empty_l {x} (h : ∀ a, ¬ M.mem a x) : N0_d x :=
  ⟨fun a ha => (h a ha).elim, Or.inl h, fun a ha => (h a ha).elim⟩

theoremₛ n0_succ_l (hE) {x s} (h : N0_d x) (hs : M.SuccessorOf s x) : N0_d s := by
  have split a : M.mem a s ↔ M.mem a x ∨ a = x :=
    (hs a).trans (or_congr_right ⟨hE.eq_of_same_members _ _, fun he => he ▸ (fun _ => Iff.rfl)⟩)
  refine ⟨?_, Or.inr ⟨x, hs.predecessor_mem, hs⟩, fun a ha => ?_⟩
  · intro a ha b hb
    exact (split b).mpr (Or.inl (((split a).mp ha).elim (fun ha => h.1 a ha b hb) (fun he => he ▸ hb)))
  · exact ((split a).mp ha).elim (h.2.2 a) (fun he => he.symm ▸ ⟨h.1, h.2.1⟩)

/-- 传递的序数集合是序数；最小元只使用集合正则。 -/
theoremₛ ordinal_of_transitive_l (hKP : M.Models KP) {A} (hA : M.TransitiveSet A)
    (ho : ∀ a, M.mem a A → M.IsOrdinal a) : M.IsOrdinal A := by
  have cmp a ha b hb := Structure.IsOrdinal.trichotomy hKP.1 (ho a ha) (ho b hb)
    (difference_exists_d hKP) (intersection_exists_d hKP a b)
  refine ⟨hA, ⟨⟨fun a _ => mem_irrefl_d hKP a,
    fun a _ b _ c hc hab hbc => (ho c hc).transitive b hbc a hab, cmp⟩, ?_⟩⟩
  intro B hB hn
  obtain_dep ⟨a, ha, hm⟩ := mem_minimal_exists_d hKP hn
  exact ⟨a, ha, fun b hb => (cmp a (hB a ha) b (hB b hb)).elim Or.inl
    (fun h => h.elim Or.inr (fun h => (hm b hb h).elim))⟩

end KP
namespace KPi

theoremₛ n0_in_inductive_l (hM : M.Models KPi) {I x} (hI : M.IsInductive I)
    (hx : KP.N0_d x) : M.mem x I := by
  obtain ⟨hKP, hi⟩ := models_iff_l.mp hM
  let ρ : Env M 1 := ⟨fun _ => I, fun _ => I⟩
  let φ : UnarySchema 1 := { code := closedₛ .imp (KP.n0_m .newest) (.mem .newest (.bound 1)) }
  have hφ a : φ.denote ρ a ↔ (KP.N0_d a → M.mem a I) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.n0_sat_l hKP.1, Formula.satisfies_mem_iff]
    rfl
  apply (hφ x).mp (hi φ ρ ?_ x) hx
  intro a ih
  apply (hφ a).mpr
  intro ha
  rcases ha.2.1 with he | ⟨b, hb, hs⟩
  · obtain_dep ⟨e, he', heI⟩ := hI.1
    exact (hKP.1.eq_of_empty_l he' he) ▸ heI
  · obtain_dep ⟨s, hs', hsI⟩ := hI.2 b ((hφ b).mp (ih b hb) (ha.mem_l hb))
    exact (Structure.SuccessorOf.eq hKP.1 hs' hs) ▸ hsI

theoremₛ exists_omega_l (hM) : ∃ ω, M.IsOmega ω ∧ ∀ x, M.mem x ω ↔ KP.N0_d x := by
  let hKP := (models_iff_l.mp hM).1
  obtain ⟨I, hI⟩ := KP.exists_inductive hKP
  obtainₛ ω, hω' := ⟪x ∈ I | KP.N0_d(x)⟫ via₀ hKP
  have hω x : M.mem x ω ↔ KP.N0_d x := by
    rw [hω' x]
    exact ⟨And.right, fun h => ⟨n0_in_inductive_l hM hI h, h⟩⟩
  refine ⟨ω, ⟨⟨?_, ?_⟩, fun J hJ x hx => n0_in_inductive_l hM hJ ((hω x).mp hx)⟩, hω⟩
  · obtain_dep ⟨e, he, _⟩ := hI.1
    exact ⟨e, he, (hω e).mpr (KP.n0_empty_l he)⟩
  · intro x hx
    obtain_dep ⟨s, hs, _⟩ := hI.2 x (n0_in_inductive_l hM hI ((hω x).mp hx))
    exact ⟨s, hs, (hω s).mpr (KP.n0_succ_l hKP.1 ((hω x).mp hx) hs)⟩

theoremₛ n0_ordinal_l (hM) .. (hx) : M.IsOrdinal x := by
  obtain ⟨hKP, hi⟩ := models_iff_l.mp hM
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => x⟩
  let φ : UnarySchema 0 := { code := closedₛ .imp (KP.n0_m .newest) (Formula.isOrdinal .newest) }
  have hφ a : φ.denote ρ a ↔ (KP.N0_d a → M.IsOrdinal a) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.n0_sat_l hKP.1,
      Formula.satisfies_isOrdinal_iff, Definitional.Term.eval_newest]
  apply (hφ x).mp (hi φ ρ ?_ x) hx
  intro a ih
  exact (hφ a).mpr fun ha => KP.ordinal_of_transitive_l hKP ha.1
    (fun b hb => (hφ b).mp (ih b hb) (ha.mem_l hb))

end KPi
end YesMetaZFC.SetTheory
