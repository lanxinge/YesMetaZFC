import YesMetaZFC.SetTheory.CumulativeRank
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 集合值的可定义序数关系具有无界纤维

若每个足够大的序数都有一个集合中的颜色，而每种颜色的纤维都有界，
收集这些界再取共同秩界即矛盾。只用 ZF，不要求关系单值或对象选择。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

section
variable {k : Nat} (φ : BinarySchema k)

private set_predicate Uf_bound_d / uf_bound_m (e:assign[k] γ t β) in M using φ :=
  ⟪Formula.satisfies_isOrdinal_iff(β) ∧
    ∀ ν, Formula.satisfies_isOrdinal_iff(ν) → γ ∈ ν → β ∈ ν → ¬ binary_pred_sat_l(e, ν, t)⟫

end

include hZF in
/-- 原公式定义的集合值关系覆盖序数尾段时，某个实际颜色出现于无界多个高度。 -/
theoremₛ ordinal_unbounded_fiber_l {k} (φ : BinarySchema k) (ρ : Env M k)
    {γ P} (hγ : M.IsOrdinal γ)
    (total : ∀ ν, M.IsOrdinal ν → M.mem γ ν → ∃ t, M.mem t P ∧ φ.denote ρ ν t) :
    ∃ t, M.mem t P ∧ ∀ β, M.IsOrdinal β →
      ∃ ν, M.IsOrdinal ν ∧ M.mem γ ν ∧ M.mem β ν ∧ φ.denote ρ ν t := by
  apply Classical.byContradiction
  intro none
  letₛ C := ⟪∀ t ∈ P, ∃ β ∈ C, Uf_bound_d[φ](ρ, γ, t, β)⟫
  · intro t ht
    apply Classical.byContradiction
    intro noBound
    exact none ⟨t, ht, fun β hβ => Classical.byContradiction fun noPoint =>
      noBound ⟨β, hβ, fun ν hν hγν hβν h => noPoint ⟨ν, hν, hγν, hβν, h⟩⟩⟩
  -- 包含 C 与 γ 的秩层同时严格越过所有收集到的序数界。
  let I := kp_pair_l (modelsKP hZF)
  letₛ B := ⟪{C, γ}⟫
  obtain_dep ⟨ν, V, hV, hBV⟩ := v_cover_l I hZF B
  have tr := v_transitive_l I hV
  have hγν := v_ordinal_height_l hZF hV hγ (tr B hBV γ ((hB γ).mpr (Or.inr rfl)))
  obtain_dep ⟨t, ht, h⟩ := total ν (v_ordinal_l I hV) hγν
  obtain_dep ⟨β, hβC, hβ, bound⟩ := hC t ht
  exact bound ν (v_ordinal_l I hV) hγν (v_ordinal_height_l hZF hV hβ
    (tr C (tr B hBV C ((hB C).mpr (Or.inl rfl))) β hβC)) h

end YesMetaZFC.SetTheory.ZF
