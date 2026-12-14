import YesMetaZFC.SetTheory.GeneralizedContinuum
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 极限基数以下的逐级幂集界 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
  {ω κ q : M.Domain}
include Z

/-- 不必预先假定 κ 是基数。连续的幂集界和 Cantor 定理已经排除了它被压短。 -/
theoremₛ ZF.strong_limit_of_powers_l (ok : M.IsOrdinal κ)
    (power : ∀ a, M.mem a κ → ∀ P, M.IsPowerSetOf P a →
      ∃ i, M.mem i κ ∧ M.CardinalLessOrEqual I P i) : M.IsStrongLimitCardinal I κ := by
  have card : M.IsCardinal I κ := by
    refine ⟨ok, ?_⟩
    rintro a ak eq
    obtainₛ P, pow := ⟪𝒫(a)⟫
    obtain_dep ⟨i, ik, _, pi⟩ := power a ak P pow
    obtainₛ _, inc := ⟪i ↪ κ⟫ using I via (ok.transitive i ik)
    obtain_dep ⟨_, ka⟩ := eq.symm Z I
    obtain_dep ⟨_, ia⟩ := ZF.exists_compositionInjection Z I inc ka.1
    have lt := ZF.cardinalLess_powerSet Z I pow
    exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I lt.1 (ZF.exists_compositionInjection Z I pi ia))
  refine ⟨card, ?_⟩
  intro a ak P pow
  obtain_dep ⟨i, ik, _, pi⟩ := power a ak P pow
  obtainₛ _, inc := ⟪i ↪ κ⟫ using I via (ok.transitive i ik)
  refine ⟨ZF.exists_compositionInjection Z I pi inc, fun eq => ?_⟩
  obtain_dep ⟨_, kp⟩ := eq.symm Z I
  exact ZF.cardinal_not_le_member_l I Z card ik (ZF.exists_compositionInjection Z I kp.1 pi)

/-- 只排除一个指定基数的后继等于 κ，就可控制所有大小不超过它的底集。 -/
theoremₛ GCH_d.below_l (hw : M.IsOmega ω) (hg : GCH_d I) (card : M.IsCardinal I κ)
    (inf : M.IsInfiniteCardinal I ω q) (qk : M.mem q κ) (gap : ¬ M.IsHartogsNumber I κ q)
    {S T} (sq : M.CardinalLessOrEqual I S q) (power : M.IsPowerSetOf T S) :
    ∃ i, M.mem i κ ∧ M.CardinalLessOrEqual I T i := by
  obtain_dep ⟨P, t, _, pow, next, bij⟩ := ZF.gch_power_l I Z hg hw inf
  have tk : M.mem t κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) next.1 card.1 with same | lt | gt
    · exact (gap (same ▸ next)).elim
    · exact lt
    · exact (ZF.cardinal_not_le_member_l I Z card qk ((next.2 κ card.1).mp gt)).elim
  obtain_dep ⟨_, inj⟩ := sq
  obtain_dep ⟨_, g⟩ := ZF.power_injection_l I Z power pow inj
  exact ⟨t, tk, ZF.exists_compositionInjection Z I g bij.1⟩

theoremₛ GCH_d.limit_l (hw hg card)
    (wk : M.mem ω κ) (limit : ∀ q, M.IsCardinal I q → ¬ M.IsHartogsNumber I κ q) :
    M.IsStrongLimitCardinal I κ := by
  apply ZF.strong_limit_of_powers_l I Z card.1
  intro a ak P pow
  obtain_dep ⟨q, qk, inf, aq, _⟩ := ZF.common_cardinal_l I Z card.1 wk ak ak
  exact hg.below_l I Z hw card inf qk (limit q inf.1) aq pow

end YesMetaZFC.SetTheory
