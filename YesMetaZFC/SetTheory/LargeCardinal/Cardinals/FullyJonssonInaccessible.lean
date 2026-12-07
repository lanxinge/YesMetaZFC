import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonPointAbsolute
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 不可达性在完整幂集秩层中的精确读取

共尾图、双射图与小幂集在实际 P(Vκ) 中全部回收。切片本身不必满足 ZF，
也不假设它对任意高秩配对封闭；所有相关图的坐标都属于 Vκ。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {κ V P : M.Domain} (limit : M.IsLimitOrdinal κ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) κ V) (power : M.IsPowerSetOf P V)
  (np : Nonempty {x // M.mem x P})
local_alias "N" => rt_model_l P np
include limit rank power

theorem fj_cardinal_absolute_l {d} (ρ : Env N d) (kt : Term d) (hk : (kt.eval ρ).val = κ) :
    Formula.satisfies ρ (Formula.isCardinal kpair_convention_l kt) ↔ M.IsCardinal I κ := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subκ := ZF.v_ordinal_subset_l I hZF rank
  simp only [Formula.isCardinal, Formula.equinumerous, Formula.satisfies_conj_iff,
    Formula.satisfies_isOrdinal_iff, rt_ordinal_iff_l trans np (ZF.modelsKP hZF),
    Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, Formula.satisfies_exists_iff,
    rt_bijection_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hk]
  constructor
  · rintro ⟨ordinal, no⟩
    refine ⟨ordinal, fun a ha ⟨f, hf⟩ => ?_⟩
    have suba : M.MemberSubset a V := fun x hx => subκ x (ordinal.transitive a ha x hx)
    exact no ⟨a, (power a).mpr suba⟩ (by change M.mem a (kt.eval ρ).val; exact hk.symm ▸ ha)
      ⟨⟨f, fj_graph_power_l hZF limit rank power suba subκ hf.1.1⟩, hf⟩
  · exact fun h => ⟨h.1, fun a ha ⟨f, hf⟩ => h.2 a.val (hk ▸ ha) ⟨f.val, hf⟩⟩

omit limit in
/-- 完整幂集层包含其任何成员的所有实际子集，故相对幂集没有遗漏。 -/
theorem fj_power_absolute_l {d} (ρ : Env N d) (pt at' : Term d) :
    Formula.satisfies ρ (Formula.isPowerSet pt at') ↔
      M.IsPowerSetOf (pt.eval ρ).val (at'.eval ρ).val := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  simp only [Formula.satisfies_isPowerSet_iff]
  constructor
  · intro h B
    constructor
    · intro hB x hx
      have hbP := trans _ (pt.eval ρ).property B hB
      exact (h ⟨B, hbP⟩).mp hB ⟨x, trans B hbP x hx⟩ hx
    · intro sub
      have hBP := (power B).mpr (fun x hx => ((power (at'.eval ρ).val).mp (at'.eval ρ).property) x (sub x hx))
      exact (h ⟨B, hBP⟩).mpr (fun x hx => sub x.val hx)
  · intro h B
    exact ⟨fun hb x hx => (h B.val).mp hb x.val hx,
      fun sub => (h B.val).mpr (fun x hx => sub ⟨x, trans B.val B.property x hx⟩ hx)⟩

theorem fj_regular_absolute_l {d} (ρ : Env N d) (kt : Term d) (hk : (kt.eval ρ).val = κ) :
    Formula.satisfies ρ (Formula.isRegularCardinal kpair_convention_l kt) ↔ M.IsRegularCardinal I κ := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subκ := ZF.v_ordinal_subset_l I hZF rank
  have graphs {μ f} (sub : M.MemberSubset μ κ) (cf : M.IsCofinalOrdinalSequence I f μ κ) :
      M.mem f P ∧ ∃ A, M.mem A P ∧ M.IsRangeOf I A f := by
    obtain_dep ⟨A, rangeA, _⟩ := cf.2.2.1.2.2
    exact ⟨fj_graph_power_l hZF limit rank power (fun x hx => subκ x (sub x hx)) subκ cf.isSetFunctionFromTo,
      A, (power A).mpr (fun x hx => subκ x ((cf.range_isCofinalSubset hZF.1 rangeA).2.1 x hx)), rangeA⟩
  simp only [Formula.isRegularCardinal, Formula.isCofinality, Formula.satisfies_conj_iff,
    fj_cardinal_absolute_l hZF limit rank power np ρ kt hk, Formula.hasCofinalOrdinalSequence,
    Formula.satisfies_exists_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l hZF.1 trans np),
    Formula.satisfies_mem_iff, rt_cofinal_formula_l (ZF.modelsKP hZF) trans np,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hk]
  constructor
  · rintro ⟨card, ⟨f, cf, _⟩, minimal⟩
    refine ⟨card, ⟨f.val, cf⟩, fun μ ⟨g, cg⟩ => ?_⟩
    rcases Structure.IsOrdinal.trichotomy hZF.1 limit.1 cg.isIncreasing.1.1.1
        (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) κ μ) with eq | lt | gt
    · exact .inl (hZF.1.eq_of_same_members κ μ eq)
    · exact .inr lt
    · have subμ := limit.1.transitive μ gt
      obtain_dep ⟨hg, range⟩ := graphs subμ cg
      rcases minimal ⟨μ, (power μ).mpr (fun x hx => subκ x (subμ x hx))⟩ ⟨⟨g, hg⟩, cg, range⟩ with eq | lt
      · exact .inl (hk.symm.trans (congrArg Subtype.val eq))
      · exact .inr (hk ▸ lt)
  · intro regular
    obtain_dep ⟨f, cf⟩ := regular.2.1
    obtain_dep ⟨hf, range⟩ := graphs (fun _ h => h) cf
    refine ⟨regular.1, ⟨⟨f, hf⟩, cf, range⟩, ?_⟩
    rintro μ ⟨g, cg, _⟩
    exact (regular.2.2 μ.val ⟨g.val, cg⟩).imp (fun eq => Subtype.ext (hk.trans eq))
      (fun lt => show M.mem (kt.eval ρ).val μ.val from hk.symm ▸ lt)

theorem fj_strong_limit_absolute_l {d} (ρ : Env N d) (kt : Term d) (hk : (kt.eval ρ).val = κ) :
    Formula.satisfies ρ (Formula.isStrongLimitCardinal kpair_convention_l kt) ↔ M.IsStrongLimitCardinal I κ := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subκ := ZF.v_ordinal_subset_l I hZF rank
  simp only [Formula.isStrongLimitCardinal, Formula.satisfies_conj_iff,
    fj_cardinal_absolute_l hZF limit rank power np ρ kt hk, Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, fj_power_absolute_l hZF rank power np,
    Formula.cardinalLess, Formula.cardinalLessOrEqual, Formula.equinumerous,
    Formula.satisfies_exists_iff, Formula.satisfies_neg_iff,
    rt_injection_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    rt_bijection_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hk]
  constructor
  · rintro ⟨card, small⟩
    refine ⟨card, fun a ha Q hQ => ?_⟩
    have haV := ZF.v_ordinal_mem_l I hZF rank ha
    have hQV := v_power_mem_l I rank limit haV hQ
    have haP := (power a).mpr ((v_transitive_l I rank) a haV)
    have hQP := (power Q).mpr ((v_transitive_l I rank) Q hQV)
    have haq : (N).mem ⟨a, haP⟩ (kt.eval ρ) := by
      change M.mem a (kt.eval ρ).val
      exact hk.symm ▸ ha
    obtain_dep ⟨⟨f, hf⟩, no⟩ := small ⟨a, haP⟩ haq ⟨Q, hQP⟩ hQ
    refine ⟨⟨f.val, hf⟩, fun ⟨g, hg⟩ => ?_⟩
    exact no ⟨⟨g, fj_graph_power_l hZF limit rank power ((power Q).mp hQP) subκ hg.1.1⟩, hg⟩
  · intro strong
    refine ⟨strong.1, fun a ha Q hQ => ?_⟩
    obtain_dep ⟨⟨f, hf⟩, no⟩ := strong.2 a.val (hk ▸ ha) Q.val hQ
    exact ⟨⟨⟨f, fj_graph_power_l hZF limit rank power ((power Q.val).mp Q.property) subκ hf.1⟩, hf⟩,
      fun ⟨g, hg⟩ => no ⟨g.val, hg⟩⟩

/-- 原始不可达性在两层之间双向一致，而非仅由大模型向下保持。 -/
theorem fj_inaccessible_absolute_l {d} (ρ : Env N d) (wt kt : Term d) (hk : (kt.eval ρ).val = κ) :
    Formula.satisfies ρ (sc_inaccessible_m wt kt) ↔
      M.mem (wt.eval ρ).val κ ∧ M.IsRegularCardinal I κ ∧ M.IsStrongLimitCardinal I κ := by
  rw [sc_inaccessible_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_conj_iff, fj_regular_absolute_l hZF limit rank power np ρ kt hk,
    fj_strong_limit_absolute_l hZF limit rank power np ρ kt hk]
  exact and_congr (show M.mem (wt.eval ρ).val (kt.eval ρ).val ↔ M.mem (wt.eval ρ).val κ from hk ▸ Iff.rfl) Iff.rfl

end YesMetaZFC.SetTheory.LargeCardinal
