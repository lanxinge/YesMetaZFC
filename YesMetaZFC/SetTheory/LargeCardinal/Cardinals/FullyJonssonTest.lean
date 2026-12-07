import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonSyntax

/-! # 完全 Jónsson 性的逐闭包函数检验

消去大点集 B 的存在量词：只量化实际有限元闭包函数和一个闭点。大点集仍由
原分离构造恢复，因此这是真正等价的检验，不是新增的正性前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule fj_function := Formula.satisfies_isFunctionFromTo_iff
set_predicate_rule fj_closed := fs_closed_sat_l

set_predicate Fj_test_d / fj_test_m (ω κ V X A T) in M using I :=
  ⟪∀ F, fj_function(F, T, V) → ∃ Z, Fj_point_d(κ, V, X, A, Z) ∧ fj_closed(ω, F, Z)⟫

theorem fj_positive_test_l (hZF : M.Models ZF) {ω κ V X A T : M.Domain}
    (space : Fseq_space_d I ω V T) (nonempty : ∃ v, M.mem v V) :
    Fj_positive_d I ω κ V X A ↔ Fj_test_d I ω κ V X A T := by
  constructor
  · rintro ⟨T', B, points, stationary⟩ F hF
    have eq : T' = T := hZF.1.eq_of_same_members T' T (fun s => (stationary.1 s).trans (space s).symm)
    subst T'
    obtain_dep ⟨Z, hZ, closed⟩ := stationary.2.2.2 F hF
    exact ⟨Z, (points Z).mp hZ, closed⟩
  · intro test
    obtain ⟨B, points⟩ := fj_points_exists_l I hZF κ V X A
    obtain ⟨v, hv⟩ := nonempty
    obtain_dep ⟨F, hF, _⟩ := ZF.exists_constantFunction hZF I (source := T) hv
    obtain_dep ⟨Z, point, _⟩ := test F hF
    exact_pack ⟨T, B, points, space, (fun z hz => ((points z).mp hz).1), ⟨Z, (points Z).mpr point⟩,
      fun G hG => (test G hG).imp fun z hz => ⟨(points z).mpr hz.1, hz.2⟩⟩

/-- 反射所用的 κ 以下完全 Jónsson 点集，直接由同一个原公式分离。 -/
theorem fj_below_exists_l (hZF : M.Models ZF) (ω κ : M.Domain) : ∃ C,
    ∀ α, M.mem α C ↔ M.mem α κ ∧ FullyJonsson_d I ω α := by
  let φ : UnarySchema 1 := { code := closedₛ fj_m (𝒞 := 𝒞) (.bound 1) .newest }
  obtain ⟨C, sep⟩ := ZF.separation_exists_d hZF φ ⟨fun _ => ω, fun _ => ω⟩ κ
  exact ⟨C, fun α => (sep α).trans (and_congr_right fun _ => readₛ fj_sat_l I hZF.1 ..)⟩

end YesMetaZFC.SetTheory.LargeCardinal
