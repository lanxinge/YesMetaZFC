import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.Tactic.Witness.Standard
/-!
# 序数的基数代表
本层证明每个序数都与唯一的初始序数等势。该结论是一般基数论基础设施，不依赖
Aleph 枚举或基数算术。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace ZF
/-- 从给定序数的后继中分离与该序数等势的序数。 -/
private noncomputable def ordinalCardinalCandidate (𝒞 : Definitional.Project.OrderedPairConvention) :
    Definitional.Project.UnarySchema 1 where
  code := closedₛ .conj (Definitional.Project.Formula.isOrdinal (.bound 0)) (Definitional.Project.Formula.equinumerous 𝒞 (.bound 0) (.bound 1))
/-- 序数基数候选模式的模型语义。 -/
private theoremₛ satisfies_ordinalCardinalCandidate_iff
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ) (env : Env ℳ 1) (candidate : ℳ.Domain) :
    (ordinalCardinalCandidate 𝒞).denote env candidate ↔
      ℳ.IsOrdinal candidate ∧
        ℳ.Equinumerous 𝕀 candidate (env.bound 0) := by
  simp only [schema_read, ordinalCardinalCandidate,
    Definitional.Project.Formula.satisfies_conj_iff,
    Definitional.Project.Formula.satisfies_isOrdinal_iff,
    Definitional.Project.Formula.satisfies_equinumerous_iff 𝕀 hExt,
    Definitional.Project.Term.eval_bound_zero_push,
    Definitional.Project.Term.eval_bound_one_push]
  rfl
/-- 每个序数都有唯一的基数代表。 -/
theoremₛ ordinalCardinal_existsUnique
    .. (hZF : ℳ.Models SetTheory.ZF)
    {𝒞} (𝕀)
    {α} (hα : ℳ.IsOrdinal α) :
    ∃ κ,
      ℳ.IsCardinalOf 𝕀 κ α ∧
        ∀ μ, ℳ.IsCardinalOf 𝕀 μ α → μ = κ := by
  obtainₛ successor, hSuccessor := ⟪succₛ(α)⟫
  have hSuccessorOrdinal :
      ℳ.IsOrdinal successor :=
    KP.successor_isOrdinal (ZF.modelsKP hZF) hα hSuccessor
  obtainₛ candidates, hCandidates := ⟪candidate ∈ successor |
    Ord(candidate) ∧ Definitional.Project.Formula.satisfies_equinumerous_iff(candidate, α)⟫ using 𝕀
  have hCandidatesSubset :
      ℳ.MemberSubset candidates successor := by
    intro candidate hCandidate
    exact (hCandidates candidate).mp hCandidate |>.1
  have hαSuccessor : ℳ.mem α successor := (hSuccessor α).mpr <| Or.inr fun _ => Iff.rfl
  have hαCandidate : ℳ.mem α candidates := (hCandidates α).mpr
      ⟨hαSuccessor, hα,
        Structure.Equinumerous.refl hZF 𝕀 α⟩
  rcases hSuccessorOrdinal.least_eq_l hZF.1 hCandidatesSubset ⟨α, hαCandidate⟩ with
    ⟨κ, hκCandidate, hκLeast⟩
  rcases (hCandidates κ).mp hκCandidate with
    ⟨hκSuccessor, hκOrdinal, hκEquinumerous⟩
  have hκCardinal : ℳ.IsCardinal 𝕀 κ := by
    refine ⟨hκOrdinal, ?_⟩
    intro β hβκ hβκEquinumerous
    have hβOrdinal : ℳ.IsOrdinal β :=
      hκOrdinal.mem hβκ
    have hβSuccessor : ℳ.mem β successor := by
      rcases (hSuccessor κ).mp hκSuccessor with
        hκα | hκSame
      · exact (hSuccessor β).mpr <| Or.inl <|
          hα.transitive κ hκα β hβκ
      · have hκEq := hZF.1.eq_of_same_members κ α hκSame
        subst κ
        exact (hSuccessor β).mpr <| Or.inl hβκ
    have hβEquinumerousα :
        ℳ.Equinumerous 𝕀 β α :=
      hβκEquinumerous.trans hZF 𝕀 hκEquinumerous
    have hβCandidate : ℳ.mem β candidates := (hCandidates β).mpr
        ⟨hβSuccessor, hβOrdinal, hβEquinumerousα⟩
    rcases hκLeast β hβCandidate with
      hSame | hκβ
    · have hEq := hSame
      subst β
      balance [hκOrdinal.wellOrder.linear.irrefl]
    · balance [hκOrdinal.wellOrder.linear.irrefl, hκOrdinal.transitive]
  have hκCardinalOf : ℳ.IsCardinalOf 𝕀 κ α :=
    ⟨hκCardinal, hκEquinumerous⟩
  exact ⟨κ, hκCardinalOf, fun μ hμ =>
    hμ.eq hZF 𝕀 hκCardinalOf⟩
end ZF
end SetTheory
end YesMetaZFC
