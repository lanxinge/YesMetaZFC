import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullStep
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion
import YesMetaZFC.SetTheory.Card.SmallUnion
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 真实测度扩壳后继的内部选择图

好壳谓词保存初始壳、初等性、严格小大小界及同一个低片段。后继存在性
直接调用已完成的测度扩壳定理；在其余输入上返回实际初始壳，得到可递归的全图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule mc_sub := ssub_sat_l
set_predicate_rule mc_elem := selem_sat_l
set_predicate_rule mc_le := Formula.satisfies_cardinalLessOrEqual_iff

set_predicate Mc_hull_d / mc_hull_m (ω κ c H R V B X) in M using I :=
  ⟪B ⊆ X ∧ ∃ d S μ, mc_sub(c, d, H, R, X, S) ∧ mc_elem(ω, c, d) ∧ μ ∈ κ ∧
    mc_le(X, μ) ∧ ∀ y, y ∈ X ∧ y ∈ V ↔ y ∈ B ∧ y ∈ V⟫

set_predicate Mc_growth_d / mc_growth_m (κ X Y) in M :=
  ⟪X ⊆ Y ∧ ∃ α, α ∈ κ ∧ α ∈ Y ∧ ∀ ξ, ξ ∈ X → ξ ∈ κ → ξ ∈ α⟫

set_predicate_rule mc_eq := Formula.satisfies_extensionalEq_iff_eq

set_predicate Mc_next_d / mc_next_m (ω κ c H R V B X Y) in M using I :=
  ⟪(Mc_hull_d(ω, κ, c, H, R, V, B, X) ∧ Mc_hull_d(ω, κ, c, H, R, V, B, Y) ∧ Mc_growth_d(κ, X, Y)) ∨
    (¬ Mc_hull_d(ω, κ, c, H, R, V, B, X) ∧ mc_eq(Y, B))⟫

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 原测度扩壳在全部好壳上产生真正增长后继，并被收集成一张实际选择图。 -/
theorem mc_choice_l (hZFC : M.Models ZFC) {ω χ c H R κ U ρ V B P : M.Domain}
    (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
    (hκB : M.mem κ B) (hUB : M.mem U B) (hVB : M.mem V B)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ρ V)
    (base : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B B)
    (power : M.IsPowerSetOf P H) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F P P ∧
      ∀ X Y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) X Y F →
        Mc_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B X Y := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 7 := {
    code := closedₛ mc_next_m (𝒞 := kpair_convention_l) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η : Env M 7 := ⟨Fin.cases B (Fin.cases V (Fin.cases R (Fin.cases H
    (Fin.cases c (Fin.cases κ (fun _ => ω)))))), fun _ => H⟩
  have sat X Y : φ.denote η X Y ↔ Mc_next_d I ω κ c H R V B X Y := readₛ mc_next_sat_l I hZF.1 ..
  have into X (good : Mc_hull_d I ω κ c H R V B X) : M.mem X P := by
    obtain_dep ⟨_, d, S, μ, sub, _, _, _, _⟩ := good
    exact (power X).mpr sub.subset
  obtain_dep ⟨F, fn, read⟩ := ZFC.uniformize_formula_l I hZFC φ η (X := P) (Y := P) (by
    intro X _
    by_cases good : Mc_hull_d I ω κ c H R V B X
    · obtain_dep ⟨hBX, d, S, μ, sub, elem, hμ, ⟨j, small⟩, low⟩ := good
      obtain_dep ⟨Y, d', S', α, sub', elem', incl, size, hα, hαY, above, low'⟩ :=
        mh_rank_extension_l hZFC hω hχ hωχ hH model sub elem (hBX κ hκB) (hBX U hUB) (hBX V hVB)
          hωκ hκ hU nonprincipal complete hρ rank hμ small
      have goodY : Mc_hull_d I ω κ c H R V B Y :=
        ⟨fun x hx => incl x (hBX x hx), d', S', μ, sub', elem', hμ, size,
          fun y => (low' y).trans (low y)⟩
      exact ⟨Y, into Y goodY, (sat X Y).mpr (.inl
        ⟨⟨hBX, d, S, μ, sub, elem, hμ, ⟨j, small⟩, low⟩, goodY, incl, α, hα, hαY, above⟩)⟩
    · exact ⟨B, into B base, (sat X B).mpr (.inr ⟨good, rfl⟩)⟩)
  exact ⟨F, fn, fun X Y h => (sat X Y).mp (read X Y h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
