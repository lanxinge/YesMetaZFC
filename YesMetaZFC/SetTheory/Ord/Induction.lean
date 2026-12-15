import YesMetaZFC.SetTheory.Ord.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
/-!
# 超限归纳
本文件把序数良序上的最小反例论证整理为通用语义核，并将任意一元公式模式编译为
超限归纳闭句。ZF 使用全分离证明任意公式模式的超限归纳；KP 只对 `Δ₀` 模式导出
对应定理。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `successor` 的成员恰为 `predecessor` 的成员以及其自身。 -/
noncomputable def SuccessorOf (ℳ : SetTheory.Structure.{u}) (successor predecessor : ℳ.Domain) : Prop :=
  ∀ value, ℳ.mem value successor ↔
    ℳ.mem value predecessor ∨ ℳ.SameMembers value predecessor
/-- 非零极限序数的纸面语义。 -/
noncomputable def IsLimitOrdinal (ℳ : SetTheory.Structure.{u}) (α : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal α ∧ (∃ value, ℳ.mem value α) ∧
    ∀ predecessor, ℳ.mem predecessor α →
      ∃ larger, ℳ.mem larger α ∧ ℳ.mem predecessor larger
end Structure
namespace Structure.SuccessorOf
/-- 后继对象包含其前驱。 -/
theoremₛ predecessor_mem {ℳ : SetTheory.Structure.{u}}
    {successor predecessor : ℳ.Domain} (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.mem predecessor successor := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
end Structure.SuccessorOf
namespace Structure.IsOrdinal
/-- 序数上的最小反例归纳核。 -/
theoremₛ induction {ℳ : SetTheory.Structure.{u}} {α : ℳ.Domain} (hα : Structure.IsOrdinal ℳ α)
    (property : ℳ.Domain → Prop)
    (hCounterexamples : ∃ counterexamples, ∀ value,
      ℳ.mem value counterexamples ↔ ℳ.mem value α ∧ ¬ property value)
    (hProgressive : ∀ β, Structure.IsOrdinal ℳ β →
      (∀ predecessor, ℳ.mem predecessor β → property predecessor) → property β) :
    property α := by
  classical
  apply Classical.byContradiction
  intro hαBad
  obtain_dep ⟨C, hC⟩ := hCounterexamples
  have hNe : ∃ v, ℳ.mem v C := Classical.byContradiction fun hE =>
    hαBad (hProgressive α hα fun p hp => Classical.byContradiction fun hpBad =>
      hE ⟨p, (hC p).mpr ⟨hp, hpBad⟩⟩)
  obtain_dep ⟨least, hLeastC, hLeast⟩ :=
    hα.wellOrder.least C (fun v hv => (hC v).mp hv |>.1) hNe
  have ⟨hLeastα, hLeastBad⟩ := (hC least).mp hLeastC
  apply hLeastBad
  refine hProgressive least (mem hα hLeastα) fun p hp => Classical.byContradiction fun hpBad => ?_
  rcases hLeast p ((hC p).mpr ⟨hα.transitive least hLeastα p hp, hpBad⟩) with hSame | hLP
  · exact hα.wellOrder.linear.irrefl p (hα.transitive least hLeastα p hp) ((hSame p).mp hp)
  · exact hα.wellOrder.linear.irrefl least hLeastα
      (hα.wellOrder.linear.trans least hLeastα p (hα.transitive least hLeastα p hp) least hLeastα hLP hp)
/--
固定上界内的序数归纳。
归纳步只需覆盖上界自身及其成员；这适合算子或闭包条件仅在给定序数以下成立的证明。
-/
theoremₛ inductionWithin .. (hα property hCounterexamples)
    (hProgressive : ∀ β, Structure.IsOrdinal ℳ β → (β = α ∨ ℳ.mem β α) →
      (∀ predecessor, ℳ.mem predecessor β → property predecessor) → property β) :
    property α := by
  obtain_dep ⟨C, hC⟩ := hCounterexamples
  exact hα.induction (fun β => (β = α ∨ ℳ.mem β α) → property β)
    ⟨C, fun v => (hC v).trans ⟨fun ⟨hv, hp⟩ => ⟨hv, fun h => hp (h (Or.inr hv))⟩,
      fun ⟨hv, hg⟩ => ⟨hv, fun hp => hg fun _ => hp⟩⟩⟩
    (fun β hβ hPrev hWithin => hProgressive β hβ hWithin fun p hp =>
      hPrev p hp (hWithin.elim (fun he => Or.inr (he ▸ hp)) fun hm => Or.inr (hα.transitive β hm p hp)))
    (Or.inl rfl)
/-- 每个序数为空、为后继序数或为非零极限序数。 -/
theoremₛ classify {ℳ : SetTheory.Structure.{u}} {α : ℳ.Domain} (hExt : Extensional ℳ) (hα) :
    (∀ value, ¬ ℳ.mem value α) ∨
      (∃ predecessor, Structure.IsOrdinal ℳ predecessor ∧ ℳ.SuccessorOf α predecessor) ∨
      ℳ.IsLimitOrdinal α := by
  classical
  by_cases hEmpty : ∀ v, ¬ ℳ.mem v α
  · exact Or.inl hEmpty
  have hNe : ∃ v, ℳ.mem v α :=
    Classical.byContradiction fun h => hEmpty fun v hv => h ⟨v, hv⟩
  by_cases hG : ∃ p, ℳ.mem p α ∧ ∀ v, ℳ.mem v α → ℳ.mem v p ∨ ℳ.SameMembers v p
  · obtain_dep ⟨p, hp, hG⟩ := hG
    exact Or.inr <| Or.inl ⟨p, hα.mem hp, fun v => ⟨hG v, fun hv => hv.elim
      (fun hvp => hα.transitive p hp v hvp)
      (fun hs => hExt.eq_of_same_members v p hs ▸ hp)⟩⟩
  · refine Or.inr <| Or.inr ⟨hα, hNe, fun p hp => Classical.byContradiction fun hNo =>
      hG ⟨p, hp, fun v hv => ?_⟩⟩
    rcases hα.wellOrder.linear.compare v hv p hp with hs | hvp | hpv
    · exact Or.inr hs
    · exact Or.inl hvp
    · exact (hNo ⟨v, hv, hpv⟩).elim
end Structure.IsOrdinal
namespace Definitional
namespace Project
namespace Formula
/-- 对象公式中的空集条件与纸面语义一致。 -/
theoremₛ satisfies_isEmpty_iff {ℳ : Structure.{u}} {depth : Nat} (env : Env ℳ depth) (set : Term depth) :
    satisfies env (isEmpty set) ↔
      ∀ value, ¬ ℳ.mem value (set.eval env) := by
  simp only [isEmpty, satisfies_forall_iff, satisfies_neg_iff,
    satisfies_mem_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]

set_predicate_rule isEmpty := satisfies_isEmpty_iff

/-- 对象公式中的后继关系与纸面语义一致。 -/
theoremₛ satisfies_isSuccessor_iff {ℳ : Structure.{u}}
    {depth : Nat} (env : Env ℳ depth) (successor predecessor : Term depth) :
    satisfies env (isSuccessor successor predecessor) ↔
      ℳ.SuccessorOf (successor.eval env) (predecessor.eval env) := by
  simp only [isSuccessor, Structure.SuccessorOf,
    Structure.SameMembers, satisfies_forall_iff,
    satisfies_iff_iff, satisfies_mem_iff,
    satisfies_disj_iff, satisfies_extensionalEq_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

set_predicate_rule isSuccessor := satisfies_isSuccessor_iff

/-- 对象公式中的极限序数定义与纸面语义一致。 -/
theoremₛ satisfies_isLimitOrdinal_iff .. (env) (α : Term depth) :
    satisfies env (isLimitOrdinal α) ↔
      ℳ.IsLimitOrdinal (α.eval env) := by
  simp only [isLimitOrdinal, Structure.IsLimitOrdinal,
    satisfies_conj_iff, satisfies_isOrdinal_iff,
    satisfies_existsMem_iff, satisfies_forallMem_iff,
    satisfies_truth_iff, satisfies_mem_iff, and_true,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl

set_predicate_rule isLimitOrdinal := satisfies_isLimitOrdinal_iff
end Formula
namespace UnarySchema
/-- 一元模式的补性质。 -/
noncomputable def neg {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    UnarySchema parameterCount where
  code := .neg schema.code

@[simp] theoremₛ denote_neg {M : Structure.{u}} {n} (φ : UnarySchema n) (ρ : Env M n) (x : M.Domain) :
    φ.neg.denote ρ x ↔ ¬ φ.denote ρ x := Iff.rfl

/-- 该性质对序数递进。 -/
noncomputable def progressiveCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .forallE <| .imp (Formula.isOrdinal Term.newest) <|
    .imp (Formula.forallMem Term.newest <|
        schema.code.erase.rename BoundEmbedding.unaryUnderOne)
      schema.code.erase
/-- 该性质在所有序数上成立。 -/

noncomputable def inductionCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .forallE <| .imp (Formula.isOrdinal Term.newest) schema.code.erase
/-- 性质在零序数处成立。 -/

noncomputable def zeroCaseCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .forallE <| .imp (Formula.isEmpty Term.newest) schema.code.erase
/-- 性质对序数后继封闭。 -/

noncomputable def successorCaseCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .forallE <| .forallE <|
    .imp (Formula.isOrdinal (.bound 1)) <|
      .imp (schema.code.erase.rename Fin.succ) <|
        .imp (Formula.isSuccessor Term.newest (.bound 1)) (schema.code.erase.rename BoundEmbedding.unaryUnderOne)
/-- 性质对非零极限序数封闭。 -/

noncomputable def limitCaseCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .forallE <| .imp (Formula.isLimitOrdinal Term.newest) <|
    .imp (Formula.forallMem Term.newest <|
        schema.code.erase.rename BoundEmbedding.unaryUnderOne)
      schema.code.erase
/-- 零、后继与非零极限三种闭包条件。 -/
noncomputable def casesCore {parameterCount : Nat} (schema : UnarySchema parameterCount) : Formula 1 parameterCount :=
  .conj (zeroCaseCore schema) <|
    .conj (successorCaseCore schema) (limitCaseCore schema)
private theoremₛ progressiveCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (progressiveCore schema).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ rfl,
   ⟨(Formula.forallMem_freeClosed _ _).mpr ⟨rfl, (Formula.freeClosed_rename _ _).mpr schema.code.closed⟩,
    schema.code.closed⟩⟩
private theoremₛ inductionCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (inductionCore schema).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ rfl, schema.code.closed⟩
private theoremₛ zeroCaseCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (zeroCaseCore schema).FreeClosed :=
  ⟨Formula.isEmpty_freeClosed _ rfl, schema.code.closed⟩
private theoremₛ successorCaseCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (successorCaseCore schema).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ rfl,
   ⟨(Formula.freeClosed_rename _ _).mpr schema.code.closed,
    ⟨Formula.isSuccessor_freeClosed _ _ rfl rfl, (Formula.freeClosed_rename _ _).mpr schema.code.closed⟩⟩⟩
private theoremₛ limitCaseCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (limitCaseCore schema).FreeClosed :=
  ⟨Formula.isLimitOrdinal_freeClosed _ rfl,
   ⟨(Formula.forallMem_freeClosed _ _).mpr ⟨rfl, (Formula.freeClosed_rename _ _).mpr schema.code.closed⟩,
    schema.code.closed⟩⟩
private theoremₛ casesCore_freeClosed {parameterCount : Nat} (schema : UnarySchema parameterCount) :
    (casesCore schema).FreeClosed :=
  ⟨zeroCaseCore_freeClosed schema, ⟨successorCaseCore_freeClosed schema, limitCaseCore_freeClosed schema⟩⟩
/-- 超限归纳原理的闭句。 -/

noncomputable def inductionSentence {parameterCount : Nat} (schema : UnarySchema parameterCount) : Sentence :=
  Sentence.forallClosure (.imp (progressiveCore schema) (inductionCore schema))
    ⟨progressiveCore_freeClosed schema, inductionCore_freeClosed schema⟩
/-- 按零、后继与极限三类序数表述的超限归纳闭句。 -/

noncomputable def caseInductionSentence {parameterCount : Nat} (schema : UnarySchema parameterCount) : Sentence :=
  Sentence.forallClosure (.imp (casesCore schema) (inductionCore schema))
    ⟨casesCore_freeClosed schema, inductionCore_freeClosed schema⟩
/-- 递进公式的语义正是序数上的递进性质。 -/
theoremₛ satisfies_progressiveCore_iff {ℳ : Structure.{u}}
    {parameterCount : Nat} (env : Env ℳ parameterCount) (schema : UnarySchema parameterCount) :
    Formula.satisfies env (progressiveCore schema) ↔
      ∀ α, Structure.IsOrdinal ℳ α → (∀ predecessor, ℳ.mem predecessor α →
          Formula.satisfies (env.push predecessor) schema.code.erase) →
        Formula.satisfies (env.push α) schema.code.erase := by
  simp only [schema_read, progressiveCore, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_rename,
    Env.reindex_push_unaryUnderOne, Definitional.Term.eval_newest]
/-- 归纳结论公式的语义是在所有序数上成立。 -/
theoremₛ satisfies_inductionCore_iff .. (env) (schema) :
    Formula.satisfies env (inductionCore schema) ↔
      ∀ α, Structure.IsOrdinal ℳ α →
        Formula.satisfies (env.push α) schema.code.erase := by
  simp only [schema_read, inductionCore, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isOrdinal_iff,
    Definitional.Term.eval_newest]
/-- 零序数闭包公式的直接语义。 -/
theoremₛ satisfies_zeroCaseCore_iff .. (env) (schema) :
    Formula.satisfies env (zeroCaseCore schema) ↔
      ∀ empty, (∀ value, ¬ ℳ.mem value empty) →
        Formula.satisfies (env.push empty) schema.code.erase := by
  simp only [schema_read, zeroCaseCore, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isEmpty_iff,
    Definitional.Term.eval_newest]
/-- 后继序数闭包公式的直接语义。 -/
theoremₛ satisfies_successorCaseCore_iff .. (env) (schema) :
    Formula.satisfies env (successorCaseCore schema) ↔
      ∀ predecessor successor,
        Structure.IsOrdinal ℳ predecessor →
        Formula.satisfies (env.push predecessor) schema.code.erase →
        ℳ.SuccessorOf successor predecessor →
        Formula.satisfies (env.push successor) schema.code.erase := by
  simp only [schema_read, successorCaseCore, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_isSuccessor_iff, Formula.satisfies_rename,
    Env.reindex_push_succ, Env.reindex_push_unaryUnderOne,
    Definitional.Term.eval_newest]
  rfl
/-- 极限序数闭包公式的直接语义。 -/
theoremₛ satisfies_limitCaseCore_iff .. (env) (schema) :
    Formula.satisfies env (limitCaseCore schema) ↔
      ∀ α, ℳ.IsLimitOrdinal α → (∀ predecessor, ℳ.mem predecessor α →
          Formula.satisfies (env.push predecessor) schema.code.erase) →
        Formula.satisfies (env.push α) schema.code.erase := by
  simp only [schema_read, limitCaseCore, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isLimitOrdinal_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_rename,
    Env.reindex_push_unaryUnderOne, Definitional.Term.eval_newest]
/-- 三类序数闭包公式的语义分解。 -/
theoremₛ satisfies_casesCore_iff .. (env) (schema) :
    Formula.satisfies env (casesCore schema) ↔
      Formula.satisfies env (zeroCaseCore schema) ∧
        Formula.satisfies env (successorCaseCore schema) ∧
          Formula.satisfies env (limitCaseCore schema) := by
  simp only [schema_read, casesCore, Formula.satisfies_conj_iff]
/-- 渐进闭包与反例分离共同推出完整的超限归纳结论。 -/
theoremₛ satisfies_inductionCore_of_progressive .. (env) (schema)
    (hCounterexamples : ∀ α, ∃ counterexamples, ∀ value,
      ℳ.mem value counterexamples ↔
        ℳ.mem value α ∧ ¬ Formula.satisfies (env.push value) schema.code.erase)
    (hProgressive : Formula.satisfies env (progressiveCore schema)) :
    Formula.satisfies env (inductionCore schema) := by
  rw [satisfies_progressiveCore_iff] at hProgressive
  rw [satisfies_inductionCore_iff]
  exact fun α hα => Structure.IsOrdinal.induction hα _ (hCounterexamples α) hProgressive
/-- 三类闭包与反例分离共同推出完整的超限归纳结论。 -/
theoremₛ satisfies_inductionCore_of_cases .. (env) (schema) (hExt : Extensional ℳ)
    (hCounterexamples : ∀ α, ∃ counterexamples, ∀ value,
      ℳ.mem value counterexamples ↔
        ℳ.mem value α ∧ ¬ Formula.satisfies (env.push value) schema.code.erase)
    (hCases : Formula.satisfies env (casesCore schema)) :
    Formula.satisfies env (inductionCore schema) := by
  simp only [satisfies_casesCore_iff, satisfies_zeroCaseCore_iff,
    satisfies_successorCaseCore_iff, satisfies_limitCaseCore_iff] at hCases
  rw [satisfies_inductionCore_iff]
  refine fun α hα => Structure.IsOrdinal.induction hα _ (hCounterexamples α) fun c hc hPrev => ?_
  rcases Structure.IsOrdinal.classify hExt hc with hE | ⟨p, hp, hs⟩ | hL
  · exact hCases.1 c hE
  · exact hCases.2.1 p c hp (hPrev p hs.predecessor_mem) hs
  · exact hCases.2.2 c hL hPrev
end UnarySchema
namespace Delta0UnarySchema
/-- `Δ₀` 一元模式对否定封闭。 -/
noncomputable def neg {parameterCount : Nat} (schema : Delta0UnarySchema parameterCount) :
    Delta0UnarySchema parameterCount where
  toUnarySchema := schema.toUnarySchema.neg
  delta0 := .neg schema.delta0
end Delta0UnarySchema
end Project
end Definitional

private theoremₛ entails_schema_imp {T : Theory} {n : Nat}
    {P Q : Definitional.Project.Formula 1 n}
    {hc : (Definitional.Formula.imp P Q).FreeClosed}
    (h : ∀ {ℳ : Structure.{0}}, ℳ.Models T → ∀ (env : Env ℳ n),
      Definitional.Project.Formula.satisfies env P →
      Definitional.Project.Formula.satisfies env Q) :
    SemanticallyEntails.{0} T (Definitional.Project.Sentence.forallClosure (.imp P Q) hc) := by
  intro ℳ hM free
  change Definitional.Project.Formula.satisfies { bound := Fin.elim0, free := free }
    (Definitional.Project.Formula.forallClosure n (.imp P Q))
  rw [Definitional.Project.Formula.satisfies_forallClosure_iff]
  intro bound
  exact (Definitional.Project.Formula.satisfies_imp_iff _ _ _).mpr
    (h hM { bound := bound, free := free })

namespace ZF
/-- ZF 分离为任意一元模式收集给定序数中的全部反例。 -/
private theoremₛ ordinalCounterexamples {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF) {parameterCount : Nat}
    (schema : Definitional.Project.UnarySchema parameterCount) (env : Env ℳ parameterCount) :
    ∀ α, ∃ counterexamples, ∀ value,
      ℳ.mem value counterexamples ↔
        ℳ.mem value α ∧
          ¬ Definitional.Project.Formula.satisfies (env.push value) schema.code.erase := fun α => by
  simpa only [schema_eval, Definitional.Project.UnarySchema.neg,
    Definitional.Project.Formula.satisfies_neg_iff] using
    ZF.separation_exists_d hZF schema.neg env α
/-- ZF 证明任意公式模式的超限归纳。 -/
theoremₛ ordInduction {parameterCount : Nat} (schema : Definitional.Project.UnarySchema parameterCount) :
    SemanticallyEntails.{0} SetTheory.ZF schema.inductionSentence :=
  entails_schema_imp fun hZF env =>
    Definitional.Project.UnarySchema.satisfies_inductionCore_of_progressive env schema
      (ordinalCounterexamples hZF schema env)
/-- ZF 中按零、后继与极限三类序数表述的超限归纳。 -/
theoremₛ ordInductionCases {parameterCount : Nat} (schema : Definitional.Project.UnarySchema parameterCount) :
    SemanticallyEntails.{0} SetTheory.ZF
      schema.caseInductionSentence :=
  entails_schema_imp fun hZF env =>
    Definitional.Project.UnarySchema.satisfies_inductionCore_of_cases env schema hZF.1
      (ordinalCounterexamples hZF schema env)
end ZF
namespace KP
/-- KP 的 `Δ₀` 分离收集给定序数中的全部模式反例。 -/
private theoremₛ delta0OrdinalCounterexamples {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) {parameterCount : Nat}
    (schema : Definitional.Project.Delta0UnarySchema parameterCount) (env : Env ℳ parameterCount) :
    ∀ α, ∃ counterexamples, ∀ value,
      ℳ.mem value counterexamples ↔
        ℳ.mem value α ∧
          ¬ Definitional.Project.Formula.satisfies (env.push value) schema.toUnarySchema.code.erase := fun α => by
  simpa only [schema_eval, Definitional.Project.Delta0UnarySchema.neg,
    Definitional.Project.UnarySchema.neg,
    Definitional.Project.Formula.satisfies_neg_iff] using
      KP.separation_exists_d hKP schema.neg env α
/-- KP 证明 `Δ₀` 公式模式的超限归纳。 -/
theoremₛ delta0OrdInduction {parameterCount : Nat} (schema : Definitional.Project.Delta0UnarySchema parameterCount) :
    SemanticallyEntails.{0} SetTheory.KP
      schema.toUnarySchema.inductionSentence :=
  entails_schema_imp fun hKP env =>
    Definitional.Project.UnarySchema.satisfies_inductionCore_of_progressive env schema.toUnarySchema
      (delta0OrdinalCounterexamples hKP schema env)
/-- KP 中按零、后继与极限三类序数表述的 `Δ₀` 超限归纳。 -/
theoremₛ delta0OrdInductionCases {parameterCount : Nat} (schema : Definitional.Project.Delta0UnarySchema parameterCount) :
    SemanticallyEntails.{0} SetTheory.KP
      schema.toUnarySchema.caseInductionSentence :=
  entails_schema_imp fun hKP env =>
    Definitional.Project.UnarySchema.satisfies_inductionCore_of_cases env schema.toUnarySchema hKP.1
      (delta0OrdinalCounterexamples hKP schema env)
end KP
end SetTheory
end YesMetaZFC