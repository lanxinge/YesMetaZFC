import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Density

/-! # 严格倒数判据与非严格倒数判据在模型内等价 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Dz_strict_d / dz_strict_m (ω A) in M using I :=
  ⟪A ⊆ ω ∧ ∀ k ∈ ω, ∃ m ∈ ω, ∀ n ∈ ω, m ⊆ n →
    ∀ U P, (∀ x, x ∈ U ↔ x ∈ A ∧ x ∈ n) →
      Formula.satisfies_isCartesianProduct_iff(P, U, k) → Formula.satisfies_cardinalLess_iff(P, n)⟫

set_predicate Dz_strict_ideal_d / dz_strict_ideal_m (ω J) in M using I :=
  ⟪∀ A, A ∈ J ↔ Dz_strict_d(ω, A)⟫

variable (z : M.Models ZF) {ω A : M.Domain} (o : M.IsOmega ω)
include z o

/-- 从 U × (k+1) 中删去一个末列点。U 为空时直接使用空单射。 -/
private theorem shrink_l {n k j U P Q} (hn : M.mem n ω) (ne : ∃ x, M.mem x n)
    (s : M.SuccessorOf j k) (p : M.IsCartesianProduct I P U k)
    (q : M.IsCartesianProduct I Q U j) (h : M.CardinalLessOrEqual I Q n) :
    M.CardinalLess I P n := by
  obtain ⟨m, _, t⟩ := o.exists_predecessor_of_mem_of_nonempty z hn ne
  have bound : M.CardinalLessOrEqual I P m := by
    by_cases nz : ∃ a, M.mem a U
    · obtain ⟨a, x⟩ := nz
      obtain ⟨v, c⟩ := I.total a k
      have vq := (q v).mpr ⟨a, x, k, succ_mem_l s, c⟩
      obtain ⟨E, e⟩ := ZF.erase_set_l z v Q
      have sub : P ⊑ E := by
        intro w u
        obtain ⟨b, bm, y, ym, g⟩ := (p w).mp u
        refine (e w).mpr ⟨(q w).mpr ⟨b, bm, y, succ_sub_l s _ ym, g⟩, ?_⟩
        intro eq
        subst w
        exact KP.mem_irrefl_d (ZF.modelsKP z) k ((I.injective g c).2 ▸ ym)
      obtain ⟨f, nf⟩ := ZF.exists_inclusionInjection z I sub
      obtain ⟨g, ng⟩ := ZF.delete_bound_l I z t h vq e
      exact ZF.exists_compositionInjection z I nf ng
    · apply ZF.exists_inclusionInjection z I
      intro w u
      obtain ⟨a, x, _⟩ := (p w).mp u
      exact (nz ⟨a, x⟩).elim
  obtain ⟨f, nf⟩ := bound
  obtain ⟨g, ng⟩ := ZF.exists_inclusionInjection z I (succ_sub_l t)
  refine ⟨ZF.exists_compositionInjection z I nf ng, ?_⟩
  intro eq
  obtain ⟨v, nv⟩ := eq.symm z I
  exact ZF.finite_ordinal_not_le_l I z o n hn m (succ_mem_l t)
    (ZF.exists_compositionInjection z I nv.1 nf)

/-- 在内部自然数上，提高一次测试倍数、再提高一次起始阈值，即得严格版。 -/
theoremₛ density_strict_iff_l : Dz_zero_d I ω A ↔ Dz_strict_d I ω A := by
  constructor
  · rintro ⟨sub, test⟩
    refine ⟨sub, ?_⟩
    intro k hk
    obtain ⟨j, s, hj⟩ := o.1.2 k hk
    obtain ⟨m, hm, f⟩ := test j hj
    obtain ⟨b, t, hb⟩ := o.1.2 m hm
    refine ⟨b, hb, ?_⟩
    intro n hn bn U P u p
    letₛ Q := ⟪U × j⟫ using I
    exact shrink_l I z o hn ⟨m, bn _ (succ_mem_l t)⟩ s p hQ
      (f n hn (sub_trans_l (succ_sub_l t) bn) U Q u hQ)
  · rintro ⟨sub, test⟩
    refine ⟨sub, ?_⟩
    intro k hk
    obtain ⟨m, hm, f⟩ := test k hk
    exact ⟨m, hm, fun n hn e U P u p => (f n hn e U P u p).1⟩

theoremₛ strict_ideal_l {J} (d : Dz_ideal_d I ω J) : Dz_strict_ideal_d I ω J :=
  fun A => (d A).trans (density_strict_iff_l I z o)

end YesMetaZFC.Model.Forcing.Internal.Laver
