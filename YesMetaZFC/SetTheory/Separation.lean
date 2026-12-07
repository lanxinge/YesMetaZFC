import YesMetaZFC.SetTheory.Axioms.ZF
import YesMetaZFC.Model.SetTheory.Theory
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy
/-!
# 分离模式的语义接口与常用集合构造
本层先把任意一元公式模式的分离公理整理为稳定的语义接口；ZF 消费任意模式，KP
消费带 `Δ₀` 证据的模式。差集与交集等常用构造继续作为 KP 的具体实例提供。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Axioms.Schema
/-- 分离核心公式恰好给出原集合中满足 schema 的子集。 -/
theorem separation_sat_iff_d {ℳ : Structure.{u}}
    {parameterCount : Nat} (env : Env ℳ parameterCount) (schema : Definitional.Project.UnarySchema parameterCount) :
    Definitional.Project.Formula.satisfies env (separationCore schema) ↔
      ∀ source, ∃ subset, ∀ value,
        ℳ.mem value subset ↔
          ℳ.mem value source ∧
            schema.denote env value := by
  simp only [Definitional.Project.UnarySchema.denote_iff, separationCore,
    Definitional.Project.Formula.satisfies_forall_iff,
    Definitional.Project.Formula.satisfies_exists_iff,
    Definitional.Project.Formula.satisfies_iff_iff,
    Definitional.Project.Formula.satisfies_mem_iff,
    Definitional.Project.Formula.satisfies_conj_iff,
    Definitional.Term.eval]
  constructor
  · intro h source
    rcases h source with ⟨subset, hSubset⟩
    refine ⟨subset, fun value => ?_⟩
    have hValue := hSubset value
    rw [Definitional.Project.Formula.satisfies_rename] at hValue
    simpa only [Env.reindex_push_unaryUnderTwo] using! hValue
  · intro h source
    rcases h source with ⟨subset, hSubset⟩
    refine ⟨subset, fun value => ?_⟩
    rw [Definitional.Project.Formula.satisfies_rename]
    simpa only [Env.reindex_push_unaryUnderTwo] using! hSubset value
end Axioms.Schema

/-- 任意原公式在已有集合上的分离模式。 -/
noncomputable def Sep_schema_d (ℳ : Structure.{u}) : Prop :=
  ∀ {n} (φ : Definitional.Project.UnarySchema n) (ρ : Env ℳ n) (A : ℳ.Domain),
    ∃ B, ∀ x, ℳ.mem x B ↔ ℳ.mem x A ∧ φ.denote ρ x

/-- 仅有界原公式的分离模式，可以在尚未验证完整 KP 的结构中使用。 -/
noncomputable def Sep0_schema_d (ℳ : Structure.{u}) : Prop :=
  ∀ {n} (φ : Definitional.Project.Delta0UnarySchema n) (ρ : Env ℳ n) (A : ℳ.Domain),
    ∃ B, ∀ x, ℳ.mem x B ↔ ℳ.mem x A ∧ φ.toUnarySchema.denote ρ x

theorem Sep_schema_d.bounded_l {ℳ : Structure.{u}} (h : Sep_schema_d ℳ) : Sep0_schema_d ℳ :=
  fun φ => h φ.toUnarySchema

namespace ZF
/-- ZF 分离任意公式模式在给定参数环境下定义的子类。 -/
theorem separation_exists_d {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {parameterCount : Nat} (schema : Definitional.Project.UnarySchema parameterCount) (env : Env ℳ parameterCount) (source : ℳ.Domain) :
    ∃ subset, ∀ value,
      ℳ.mem value subset ↔
        ℳ.mem value source ∧
          schema.denote env value := by
  have hSentence :=
    hZF.2 (Axioms.Schema.separation schema) (Axiom.separation schema) env.free
  have hCore :
      Definitional.Project.Formula.satisfies env (Axioms.Schema.separationCore schema) := by
    have hAll := (Definitional.Project.Formula.satisfies_forallClosure_iff env.free (Axioms.Schema.separationCore schema)).mp hSentence
    simpa only using hAll env.bound
  exact (Axioms.Schema.separation_sat_iff_d env schema).mp
      hCore source

theorem separates_l {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF) : Sep_schema_d ℳ :=
  separation_exists_d hZF
end ZF
namespace KP
/-- KP 分离带 `Δ₀` 证据的公式模式。 -/
theorem separation_exists_d {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {parameterCount : Nat} (schema : Definitional.Project.Delta0UnarySchema parameterCount) (env : Env ℳ parameterCount) (source : ℳ.Domain) :
    ∃ subset, ∀ value,
      ℳ.mem value subset ↔
        ℳ.mem value source ∧
          schema.toUnarySchema.denote env value := by
  have hSentence :=
    hKP.2 (Axioms.Schema.separation schema.toUnarySchema) (Axiom.separation schema) env.free
  have hCore :
      Definitional.Project.Formula.satisfies env (Axioms.Schema.separationCore schema.toUnarySchema) := by
    have hAll := (Definitional.Project.Formula.satisfies_forallClosure_iff env.free (Axioms.Schema.separationCore schema.toUnarySchema)).mp
          hSentence
    simpa only using hAll env.bound
  exact (Axioms.Schema.separation_sat_iff_d
      env schema.toUnarySchema).mp hCore source
/-- 固定右参数后，从给定集合中分离出不属于右参数的元素。 -/
noncomputable def differenceSchema : Definitional.Project.Delta0UnarySchema 1 where
  code := .neg (.mem 0 1)
  delta0 := .neg (.mem _ _)
/-- KP 中任意两个集合都有差集。 -/
theorem difference_exists_d {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) (left right : ℳ.Domain) :
    ∃ difference, ∀ value,
      ℳ.mem value difference ↔
        ℳ.mem value right ∧ ¬ ℳ.mem value left := by
  let env : Env ℳ 1 := {
    bound := fun _ => left
    free := fun _ => left
  }
  rcases KP.separation_exists_d hKP differenceSchema env right with
    ⟨difference, hDifference⟩
  refine ⟨difference, fun value => ?_⟩
  simpa [schema_eval, differenceSchema, Definitional.ClosedFormula.erase, Definitional.Project.Formula.satisfies,
    Definitional.Semantics.satisfies, Definitional.Term.eval, Env.push, env] using!
      hDifference value
/-- 固定右参数后，从给定集合中分离出同时属于右参数的元素。 -/
noncomputable def intersectionSchema : Definitional.Project.Delta0UnarySchema 1 where
  code := .mem 0 1
  delta0 := .mem _ _
/-- KP 中任意两个集合都有交集。 -/
theorem intersection_exists_d {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) (left right : ℳ.Domain) :
    ∃ intersection, ∀ value,
      ℳ.mem value intersection ↔
        ℳ.mem value left ∧ ℳ.mem value right := by
  let env : Env ℳ 1 := {
    bound := fun _ => right
    free := fun _ => left
  }
  rcases KP.separation_exists_d hKP intersectionSchema env left with
    ⟨intersection, hIntersection⟩
  refine ⟨intersection, fun value => ?_⟩
  simpa [schema_eval, intersectionSchema, Definitional.ClosedFormula.erase, Definitional.Project.Formula.satisfies,
    Definitional.Semantics.satisfies, Definitional.Term.eval, Env.push, env] using!
      hIntersection value
end KP
end SetTheory
end YesMetaZFC
