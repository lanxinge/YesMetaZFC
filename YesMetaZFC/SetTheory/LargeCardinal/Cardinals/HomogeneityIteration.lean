import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FiniteHomogeneity
import YesMetaZFC.SetTheory.IndexedIteration

/-! # 全部内部有限元的同一张齐化表

全部着色共用一个函数空间。规范后继是一张从 ω×V 到 V 的实际函数图，
ZF 的带指标迭代产生 Q:ω→V；原公式归纳证明 Q 的第 n 项同时齐化全部 n 元着色。
不以逐个 n 的存在命题替代内部表，也不选择齐性集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule mh_code := OrderedPairConvention.Interpretation.satisfies_code_iff

-- 一个状态中的长度与旧表决定唯一的新表。
set_predicate Mh_step_d / mh_step_m (κ U S P z p G) in M using I :=
  ⟪∃ n F, mh_code(p, n, F) ∧ Mh_next_d(κ, U, S, P, z, n, F, G)⟫

-- 同一张内部 ω 表逐项给出相应元数的全着色齐化表。
set_predicate Mh_iteration_d / mh_iteration_m (ω P U V Q) in M using I :=
  ⟪mh_fn(ω, V, Q) ∧ ∀ n F, mh_entry(n, F, Q) → Mh_table_d(n, P, U, F)⟫

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 正规超滤在 ZF 中产生全内部 ω 的实际齐化表，无需选择公理或完备性。 -/
theorem mh_iteration_l {ω κ U S P : M.Domain} (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (normal : Nm_normal_d κ U)
    (hS : Fseq_space_d I ω κ S) (hP : M.IsPowerSetOf P S) :
    ∃ V Q, M.IsFunctionSpace I V P U ∧ Fn0_d ω V Q ∧
      ∀ n F, Rd_entry_d n F Q → Mh_table_d I n P U F := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨V, hV⟩ := ZF.exists_functionSpace hZF I P U
  obtain_dep ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I ω V
  obtain_dep ⟨z, hz, _⟩ := hω.1.1
  -- 全部旧表上的规范后继均有唯一实际图，故可一次收集为状态函数。
  let ρ : Env M 5 := ⟨Fin.cases z (Fin.cases P (Fin.cases S (Fin.cases U (fun _ => κ)))), fun _ => z⟩
  let φ : BinarySchema 5 := {
    code := closedₛ mh_step_m (𝒞 := kpair_convention_l)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p G : φ.denote ρ p G ↔ Mh_step_d I κ U S P z p G := readₛ mh_step_sat_l I hZF.1 ..
  obtain_dep ⟨K, hK, edges⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := D) (target := V) (by
      intro p hp
      obtain_dep ⟨n, _, F, hFV, code⟩ := (hD p).mp hp
      obtain_dep ⟨G, hG⟩ := mh_next_exists_l I hZF hκ hU normal hP
        (fn0_of_function_l hKP ((hV F).mp hFV)) z n
      exact ⟨G, (read p G).mpr ⟨n, F, code, hG⟩⟩) (by
      intro p hp G H hG hH
      obtain_dep ⟨n, _, F, hFV, code⟩ := (hD p).mp hp
      obtain_dep ⟨i, E, codeG, hG⟩ := (read p G).mp hG
      obtain_dep ⟨j, J, codeH, hH⟩ := (read p H).mp hH
      obtain_dep ⟨ei, eE⟩ := (I).injective code codeG
      subst i E
      obtain_dep ⟨ej, eJ⟩ := (I).injective code codeH
      subst j J
      exact mh_next_unique_l I hZF.1 (fn0_of_function_l hKP ((hV F).mp hFV)) hG hH)
    (by
      intro p G _ hG
      obtain_dep ⟨_, _, _, hG⟩ := (read p G).mp hG
      exact (hV G).mpr (fn0_function_l hKP hG.1))
  -- 初始表为常值 κ；零元列只有空列，故任一合法表都齐化零元着色。
  obtain_dep ⟨F₀, hF₀, _⟩ := ZF.exists_constantFunction hZF I (source := P) hU.1.2.1
  obtain_dep ⟨Q, hQ, first, next⟩ := ZF.indexed_iteration_l I hZF hω hD hK ((hV F₀).mpr hF₀)
  have tables : ∀ n, M.mem n ω → ∀ F, Rd_entry_d n F Q → Mh_table_d I n P U F := by
    apply hω.induction (fun n => ∀ F, Rd_entry_d n F Q → Mh_table_d I n P U F)
    · let η : Env M 3 := ⟨Fin.cases Q (Fin.cases U (fun _ => P)), fun _ => z⟩
      let ψ : UnarySchema 3 := {
        code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
          (mh_table_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 4) (.bound 3) .newest)) }
      obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF ψ η ω
      refine ⟨B, fun n => ?_⟩
      simpa only [schema_read, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        rd_entry0_sat_l hZF.1, mh_table_sat_l I hZF.1] using! hB n
    · intro e he F hF
      have eq := hQ.1.2 e F F₀ hF (first e he)
      subst F
      exact mh_table_zero_l I hZF.1 he (fn0_of_function_l hKP hF₀)
    · intro n hn ih m hmn G hmG
      obtain_dep ⟨F, _, hnF⟩ := hQ.2.2 n hn
      obtain_dep ⟨p, code, hpG⟩ := next n m F G hmn hnF hmG
      obtain_dep ⟨i, E, code', step⟩ := (read p G).mp ((edges p G).mp hpG).2
      obtain_dep ⟨ei, eE⟩ := (I).injective code code'
      subst i E
      exact mh_next_hom_l hZF hω hz hU.1 hS hn hmn (ih F hnF) step
  exact ⟨V, Q, hV, fn0_of_function_l hKP hQ,
    fun n F hF => tables n (hQ.input_mem_of_pairMember hF) F hF⟩

end YesMetaZFC.SetTheory.LargeCardinal
