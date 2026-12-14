import YesMetaZFC.SetTheory.Descriptive.Tree.Trace
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 沿内部 ω 的射影求值

在 P(B) 上实际构造“补后投影”自映射，再沿内部 ω 迭代。序列的存在性和
唯一性都在模型内验证；层号不是 Lean 的 Nat，因此包含非标准有限层。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Pseq_d (ω B J C H : M.Domain) : Prop where
  fn : M.IsSetFunction I H
  dom : M.IsDomainOf I ω H
  bound : ∀ n D, M.PairMember I n D H → M.MemberSubset D B
  zero : ∀ z, (∀ x, ¬ M.mem x z) → M.PairMember I z C H
  step : ∀ n m D E, M.SuccessorOf m n → M.PairMember I n D H → M.PairMember I m E H → Pstep_d I B J D E

set_predicate Pseq_rules_d / pseq_m (ω B J C H) in M using I satisfies pseq_read_l :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(ω, H) ∧
    (∀ n D, Formula.satisfies_orderedPairMem_iff(n, D, H) → D ⊆ B) ∧
    (∀ z, Formula.satisfies_isEmpty_iff(z) → Formula.satisfies_orderedPairMem_iff(z, C, H)) ∧
    (∀ n m D E, Formula.satisfies_isSuccessor_iff(m, n) → Formula.satisfies_orderedPairMem_iff(n, D, H) →
      Formula.satisfies_orderedPairMem_iff(m, E, H) → pstep_sat_l(B, J, D, E))⟫

theoremₛ pseq_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω B J C H : Term d) :
    Formula.satisfies ρ (pseq_m (𝒞 := 𝒞) ω B J C H) ↔
      Pseq_d I (ω.eval ρ) (B.eval ρ) (J.eval ρ) (C.eval ρ) (H.eval ρ) := by
  rw [pseq_read_l I hE, Pseq_rules_d]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.fn, h.dom, h.bound, h.zero, h.step⟩⟩

theoremₛ pseq_exists_l (hZF : M.Models ZF) {ω B J C} (hω : M.IsOmega ω) (hC : M.MemberSubset C B) :
    ∃ H, Pseq_d I ω B J C H := by
  obtainₛ P, hP := ⟪𝒫(B)⟫
  obtainₛ F, hF, he := ⟪D ∈ P ↦ E ∈ P | Pstep_d(B, J, D, E)⟫ using I
  case total => exact fun D _ => pstep_exists_l I hZF B J D
  case unique => exact fun D _ E V h k => pstep_unique_l I hZF.1 h k
  case bound => exact fun D E _ h => (hP E).mpr (h.elim fun _ h => fun x hx => ((h.2 x).mp hx).1)
  obtain_dep ⟨H, hH, hz, hs⟩ := ZFC.iterate_l I hZF hω hF ((hP C).mpr hC)
  exact_pack ⟨H, hH.1, hH.2.1, fun n D h => (hP D).mp (hH.output_mem_of_pairMember h), hz,
    fun n m D E hnm hD hE => ((he D E).mp (hs n m D E hnm hD hE)).2⟩

/-- 比较性质本身先分离为内部集合，再使用内部归纳。 -/
theoremₛ pseq_agree_l (hZF) {ω B J C H G} (hω)
    (hH : Pseq_d I ω B J C H) (hG : Pseq_d I ω B J C G) :
    ∀ n, M.mem n ω → ∀ D E, M.PairMember I n D H → M.PairMember I n E G → D = E := by
  apply hω.induction (fun n => ∀ D E, M.PairMember I n D H → M.PairMember I n E G → D = E)
  · obtainₛ X, hX := ⟪n ∈ ω | ∀ D E, ⟨n, D⟩[_] ∈ H → ⟨n, E⟩[_] ∈ G → D = E⟫ using I
    exact ⟨X, hX⟩
  · intro z hz D E hD hE
    balance [Eq.trans, hH.fn.2, hH.zero, hG.fn.2, hG.zero]
  · intro n hn ih m hmn D E hD hE
    obtain_dep ⟨K, hK⟩ := (hH.dom n).mp hn
    obtain_dep ⟨L, hL⟩ := (hG.dom n).mp hn
    exact pstep_unique_l I hZF.1 (hH.step n m K D hmn hK hD) (ih K L hK hL ▸ hG.step n m L E hmn hL hE)

set_predicate Pval_d / pval_m (ω B J n C D) in M using I :=
  ⟪∃ H, pseq_sat_l(ω, B, J, C, H) ∧ Formula.satisfies_orderedPairMem_iff(n, D, H)⟫

theoremₛ pval_exists_unique_l (hZF) {ω B J n C} (hω)
    (hn : M.mem n ω) (hC) :
    ∃ D, Pval_d I ω B J n C D ∧ ∀ E, Pval_d I ω B J n C E → E = D := by
  obtain_dep ⟨H, hH⟩ := pseq_exists_l I hZF (J := J) hω hC
  obtain_dep ⟨D, hD⟩ := (hH.dom n).mp hn
  exact ⟨D, ⟨H, hH, hD⟩, fun E ⟨G, hG, hE⟩ => pseq_agree_l I hZF hω hG hH n hn E D hE hD⟩

theoremₛ pval_unique_l (hZF) {ω B J n C D E} (hω)
    (h : Pval_d I ω B J n C D) (k : Pval_d I ω B J n C E) : D = E := by
  obtain_dep ⟨H, hH, hD⟩ := h
  obtain_dep ⟨G, hG, hE⟩ := k
  exact pseq_agree_l I hZF hω hH hG n ((hH.dom n).mpr ⟨D, hD⟩) D E hD hE

theoremₛ pval_zero_l (hZF) {ω B J z C D} (hω)
    (hz : ∀ x, ¬ M.mem x z) (hC) :
    Pval_d I ω B J z C D ↔ D = C := by
  constructor
  · rintro ⟨H, hH, hD⟩
    balance [hH.fn.2, hH.zero]
  · intro e
    obtain_dep ⟨H, hH⟩ := pseq_exists_l I hZF (J := J) hω hC
    exact ⟨H, hH, e.symm ▸ hH.zero z hz⟩

theoremₛ pval_succ_l (hZF) {ω B J n m C E} (hω hn) (hm : M.SuccessorOf m n) : Pval_d I ω B J m C E ↔
      ∃ D, Pval_d I ω B J n C D ∧ Pstep_d I B J D E := by
  constructor
  · rintro ⟨H, hH, hE⟩
    obtain_dep ⟨D, hD⟩ := (hH.dom n).mp hn
    exact ⟨D, ⟨H, hH, hD⟩, by balance [hH.step]⟩
  · rintro ⟨D, ⟨H, hH, hD⟩, hs⟩
    obtain_dep ⟨m', hm', hmω⟩ := hω.1.2 n hn
    have hmω := Structure.SuccessorOf.eq hZF.1 hm' hm ▸ hmω
    obtain_dep ⟨E', hE⟩ := (hH.dom m).mp hmω
    exact ⟨H, hH, pstep_unique_l I hZF.1 (hH.step n m D E' hm hD hE) hs ▸ hE⟩

end YesMetaZFC.SetTheory.Descriptive
