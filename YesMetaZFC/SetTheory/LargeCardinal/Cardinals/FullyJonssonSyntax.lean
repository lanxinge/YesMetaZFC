import YesMetaZFC.SetTheory.Stationary.FullProjection
import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Notation

/-! # 完全 Jónsson 性的同一内部公式

大点集直接用交迹与实际双射描述，并由完整幂集分离构造。长链证明和正规
超幂反射使用同一个原公式；不把平稳性、支撑或基数大小解释为外部谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule inter := sp_inter_sat_l
set_predicate_rule equip := Formula.satisfies_equinumerous_iff
set_predicate_rule stationary := fs_stationary_sat_l
set_predicate_rule rank_level := v_sat_l
set_predicate_rule omega := Formula.satisfies_isOmega_iff
set_predicate_rule regular := Formula.satisfies_isRegularCardinal_iff
set_predicate_rule strong_limit := Formula.satisfies_isStrongLimitCardinal_iff

set_predicate Fj_point_d / fj_point_m (κ V X A Z) in M using I :=
  ⟪Z ⊆ V ∧ ∃ t q, inter(X, Z, t) ∧ t ∈ A ∧ inter(κ, Z, q) ∧ equip(q, κ)⟫

set_predicate Fj_points_d / fj_points_m (κ V X A B) in M using I :=
  ⟪∀ Z, Z ∈ B ↔ Fj_point_d(κ, V, X, A, Z)⟫

/-- 大点集本身是真实对象模型集合，不用新的集合存在性假设。 -/
theorem fj_points_exists_l (hZF : M.Models ZF) (κ V X A : M.Domain) : ∃ B, Fj_points_d I κ V X A B := by
  obtain_dep ⟨Q, power⟩ := ZF.exists_powerSet hZF V
  let ρ : Env M 4 := ⟨Fin.cases A (Fin.cases X (Fin.cases V (fun _ => κ))), fun _ => V⟩
  let φ : UnarySchema 4 := {
    code := closedₛ fj_point_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨B, sep⟩ := ZF.separation_exists_d hZF φ ρ Q
  refine ⟨B, fun Z => (sep Z).trans ?_⟩
  have sat : φ.denote ρ Z ↔ Fj_point_d I κ V X A Z := readₛ fj_point_sat_l I hZF.1 ..
  exact (and_congr_right fun _ => sat).trans
    ⟨And.right, fun h => ⟨(power Z).mpr h.1, h⟩⟩

set_predicate Fj_positive_d / fj_positive_m (ω κ V X A) in M using I :=
  ⟪∃ T B, Fj_points_d(κ, V, X, A, B) ∧ stationary(ω, V, T, B)⟫

/-- 不可达性与任意低秩平稳迹的大点正性，正是完全 Jónsson 的原定义。 -/
set_predicate FullyJonsson_d / fj_m (ω κ) in M using I :=
  ⟪omega(ω) ∧ ω ∈ κ ∧ regular(κ) ∧ strong_limit(κ) ∧
    ∀ V A X S, rank_level(κ, V) → A ∈ V → stationary(ω, X, S, A) → Fj_positive_d(ω, κ, V, X, A)⟫

end YesMetaZFC.SetTheory.LargeCardinal
