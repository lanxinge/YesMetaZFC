import YesMetaZFC.SetTheory.Ord.Normal
import YesMetaZFC.Tactic.Witness
/-!
# 序数值闭包
本文件把“可定义类函数的值保持为序数”整理为可复用的一元归纳模式。具体序数算术
只需证明零、后继与极限步骤，不再各自复制反例分离和最小反例论证。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace BinarySchema
/-- “当前输入处的全部函数值都是序数”的一元归纳模式。 -/
noncomputable def ordinalValueClosure {parameterCount : Nat} (function : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .imp (Formula.related function (TermVector.boundParameters parameterCount 2) (.bound 1) Term.newest) (Formula.isOrdinal Term.newest)
/-- “当前序数以下的函数值都严格小于当前函数值”的一元归纳模式。 -/
noncomputable def ordinalIncreasingAt {parameterCount : Nat} (function : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .imp (.mem Term.newest (.bound 1)) <|
    .forallE <| .forallE <| .imp (.conj (Formula.related function (TermVector.boundParameters parameterCount 4) (.bound 2) (.bound 1)) (Formula.related function
          (TermVector.boundParameters parameterCount 4) (.bound 3) Term.newest)) (.mem (.bound 1) Term.newest)
/-- “当前输入处的全部函数值都为空”的一元归纳模式。 -/
noncomputable def emptyValueAt {parameterCount : Nat} (function : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .imp (Formula.related function (TermVector.boundParameters parameterCount 2) (.bound 1) Term.newest) (Formula.isEmpty Term.newest)
/-- “当前输入处的全部函数值都非空”的一元归纳模式。 -/
noncomputable def nonemptyValueAt {parameterCount : Nat} (function : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .imp (Formula.related function (TermVector.boundParameters parameterCount 2) (.bound 1) Term.newest)
    (.existsE <| .mem Term.newest (.bound 1))
/-- “当前输入不大于当前函数值”的一元归纳模式。 -/
noncomputable def inputLeValueAt {parameterCount : Nat} (function : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .imp (Formula.related function (TermVector.boundParameters parameterCount 2) (.bound 1) Term.newest) <|
    .disj (Formula.extensionalEq (.bound 1) Term.newest) (.mem (.bound 1) Term.newest)
/-- “两个类关系在当前输入处的任意函数值相等”的一元归纳模式。 -/
noncomputable def agreeAt {parameterCount : Nat} (first second : BinarySchema parameterCount) :
    UnarySchema parameterCount where
  code := closedₛ .forallE <| .forallE <| .imp (.conj (Formula.related first (TermVector.boundParameters parameterCount 3) (.bound 2) (.bound 1))
      (Formula.related second (TermVector.boundParameters parameterCount 3) (.bound 2) Term.newest)) (Formula.extensionalEq (.bound 1) Term.newest)
end BinarySchema
namespace Formula
/-- 序数值闭包模式的语义正是“该输入处的全部函数值都是序数”。 -/
theoremₛ satisfies_ordinalValueClosure_iff
    {ℳ : Structure.{u}} {parameterCount : Nat} (env : Env ℳ parameterCount) (function : BinarySchema parameterCount) (α : ℳ.Domain) :
    function.ordinalValueClosure.denote env α ↔
      ∀ value, function.denote env α value →
        ℳ.IsOrdinal value := by
  simp only [schema_read, BinarySchema.ordinalValueClosure,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_related_iff,
    satisfies_isOrdinal_iff, TermVector.evalEnv_boundParameters_two,
    Definitional.Term.eval_newest]
  rfl
/-- 严格递增归纳模式的语义。 -/

theoremₛ satisfies_ordinalIncreasingAt_iff
    .. (env function α) :
    function.ordinalIncreasingAt.denote env α ↔
      ∀ predecessor, ℳ.mem predecessor α →
        ∀ predecessorValue αValue,
          function.denote env predecessor predecessorValue →
          function.denote env α αValue →
            ℳ.mem predecessorValue αValue := by
  simp only [schema_read, BinarySchema.ordinalIncreasingAt,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff,
    satisfies_mem_iff, satisfies_related_iff,
    TermVector.evalEnv_boundParameters_four,
    Definitional.Term.eval_newest, and_imp]
  rfl
/-- 空值归纳模式的语义。 -/

theoremₛ satisfies_emptyValueAt_iff
    .. (env function α) :
    function.emptyValueAt.denote env α ↔
      ∀ value, function.denote env α value →
        ∀ member, ¬ ℳ.mem member value := by
  simp only [schema_read, BinarySchema.emptyValueAt,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_related_iff,
    satisfies_isEmpty_iff, TermVector.evalEnv_boundParameters_two,
    Definitional.Term.eval_newest]
  rfl
/-- 非空值归纳模式的语义。 -/

theoremₛ satisfies_nonemptyValueAt_iff
    .. (env function α) :
    function.nonemptyValueAt.denote env α ↔
      ∀ value, function.denote env α value →
        ∃ member, ℳ.mem member value := by
  simp only [schema_read, BinarySchema.nonemptyValueAt,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_exists_iff,
    satisfies_mem_iff, satisfies_related_iff,
    TermVector.evalEnv_boundParameters_two, Definitional.Term.eval_newest]
  rfl
/-- 输入不大于函数值模式的语义。 -/

theoremₛ satisfies_inputLeValueAt_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {parameterCount : Nat} (env function α) :
    function.inputLeValueAt.denote env α ↔
      ∀ value, function.denote env α value →
        α = value ∨ ℳ.mem α value := by
  simp only [schema_read, BinarySchema.inputLeValueAt,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_disj_iff,
    satisfies_mem_iff, satisfies_related_iff,
    satisfies_extensionalEq_iff_eq hExt,
    TermVector.evalEnv_boundParameters_two, Definitional.Term.eval_newest]
  rfl
/-- 类关系逐点一致归纳模式的语义。 -/

theoremₛ satisfies_agreeAt_iff
    .. (hExt)
    {parameterCount} (env) (first second : BinarySchema parameterCount) (α) :
    (first.agreeAt second).denote env α ↔
      ∀ firstValue secondValue,
        first.denote env α firstValue →
        second.denote env α secondValue →
          firstValue = secondValue := by
  simp only [schema_read, BinarySchema.agreeAt,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff,
    satisfies_related_iff, satisfies_extensionalEq_iff_eq hExt,
    TermVector.evalEnv_boundParameters_three,
    Definitional.Term.eval_newest, and_imp]
  rfl
end Formula
end Project
end Definitional
namespace ZF
/-- 将一元模式的语义读法直接编译为 ZF 中的超限归纳。 -/
private theoremₛ induction_of_unarySchema {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {parameterCount : Nat} (env : Env ℳ parameterCount)
    (schema : Definitional.Project.UnarySchema parameterCount)
    (P : ℳ.Domain → Prop)
    (hRead : ∀ x, schema.denote env x ↔ P x)
    (hProg : ∀ α, ℳ.IsOrdinal α → (∀ p, ℳ.mem p α → P p) → P α) :
    ∀ α, ℳ.IsOrdinal α → P α := fun α hα => by
  refine hα.induction P ?_ hProg
  have read x : schema.neg.denote env x ↔ ¬ P x := not_congr (hRead x)
  exact letₛ D := ⟪x ∈ α | read(x)⟫ in ⟨D, hD⟩

/--
若可定义类函数在序数上全定义且单值，并且其序数值性质是递进的，
则它是序数值类函数。
-/
theoremₛ ordinalClassFunction_of_progressive
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (function : Definitional.Project.BinarySchema parameterCount)
    (hClass : ℳ.IsClassFunctionOnOrdinals (function.denote env))
    (hProgressive : ∀ α, ℳ.IsOrdinal α → (∀ predecessor, ℳ.mem predecessor α →
        ∀ value, function.denote env predecessor value → ℳ.IsOrdinal value) →
      ∀ value, function.denote env α value → ℳ.IsOrdinal value) :
    ℳ.IsOrdinalClassFunction (function.denote env) :=
  ⟨hClass, fun α value hα hValue =>
    induction_of_unarySchema hZF env function.ordinalValueClosure _
      (Definitional.Project.Formula.satisfies_ordinalValueClosure_iff env function)
      hProgressive α hα value hValue⟩
/--
若“当前序数以下的函数值都严格小于当前函数值”是递进性质，
则该可定义类关系在序数上严格递增。
-/
theoremₛ increasingOnOrdinals_of_progressive
    .. (hZF) (env function) (hProgressive : ∀ α, ℳ.IsOrdinal α →
      (∀ predecessor, ℳ.mem predecessor α →
        ∀ earlier, ℳ.mem earlier predecessor →
          ∀ earlierValue predecessorValue,
            function.denote env earlier earlierValue →
            function.denote env predecessor predecessorValue →
              ℳ.mem earlierValue predecessorValue) →
      ∀ predecessor, ℳ.mem predecessor α →
        ∀ predecessorValue αValue,
          function.denote env predecessor predecessorValue →
          function.denote env α αValue →
            ℳ.mem predecessorValue αValue) :
    ℳ.IsIncreasingOnOrdinals (function.denote env) :=
  fun _ _ _ hRight hLeftRight =>
    induction_of_unarySchema hZF env function.ordinalIncreasingAt _
      (Definitional.Project.Formula.satisfies_ordinalIncreasingAt_iff env function)
      hProgressive _ hRight _ hLeftRight
/--
若可定义类关系的“当前输入处全部值为空”性质是递进的，
则它在所有序数输入处都只取空值。
-/
theoremₛ emptyValuesOnOrdinals_of_progressive
    .. (hZF) (env function) (hProgressive : ∀ α, ℳ.IsOrdinal α →
      (∀ predecessor, ℳ.mem predecessor α →
        ∀ value, function.denote env predecessor value →
          ∀ member, ¬ ℳ.mem member value) →
      ∀ value, function.denote env α value →
        ∀ member, ¬ ℳ.mem member value) :
    ∀ α, ℳ.IsOrdinal α →
      ∀ value, function.denote env α value →
        ∀ member, ¬ ℳ.mem member value :=
  induction_of_unarySchema hZF env function.emptyValueAt _
    (Definitional.Project.Formula.satisfies_emptyValueAt_iff env function) hProgressive
/--
若可定义类关系的“当前输入处全部值非空”性质是递进的，
则它在所有序数输入处都只取非空值。
-/
theoremₛ nonemptyValuesOnOrdinals_of_progressive
    .. (hZF) (env function) (hProgressive : ∀ α, ℳ.IsOrdinal α →
      (∀ predecessor, ℳ.mem predecessor α →
        ∀ value, function.denote env predecessor value →
          ∃ member, ℳ.mem member value) →
      ∀ value, function.denote env α value →
        ∃ member, ℳ.mem member value) :
    ∀ α, ℳ.IsOrdinal α →
      ∀ value, function.denote env α value →
        ∃ member, ℳ.mem member value :=
  induction_of_unarySchema hZF env function.nonemptyValueAt _
    (Definitional.Project.Formula.satisfies_nonemptyValueAt_iff env function) hProgressive
/--
任意可定义正规序数函数都逐点不小于恒等函数。
后继步使用严格递增，极限步使用连续性；可定义性只用于收集最小反例。
-/
theoremₛ normalValuesDominateInputs
    .. (hZF) (env function) (hNormal :
      ℳ.IsNormalOrdinalFunction (function.denote env)) :
    ∀ α, ℳ.IsOrdinal α →
      ∀ value, function.denote env α value →
        α = value ∨ ℳ.mem α value := by
  refine induction_of_unarySchema hZF env function.inputLeValueAt _
    (Definitional.Project.Formula.satisfies_inputLeValueAt_iff hZF.1 env function)
    fun current hCurrent hPrevious currentValue hCurrentValue => ?_
  have hCVO := hNormal.1.2 current currentValue hCurrent hCurrentValue
  have of_subset (hSub : ℳ.MemberSubset current currentValue) :
      current = currentValue ∨ ℳ.mem current currentValue :=
    Classical.byCases
      (fun hSame : ℳ.SameMembers current currentValue => Or.inl (hZF.1.eq_of_same_members _ _ hSame))
      (fun hSame => Or.inr (Structure.IsOrdinal.mem_of_properSubset hZF.1 hCurrent hCVO
        ⟨hSub, hSame⟩ (KP.difference_exists_d (ZF.modelsKP hZF) current currentValue)))
  have le_lt {a b c : ℳ.Domain} (hc : ℳ.IsOrdinal c) (h : a = b ∨ ℳ.mem a b) (hbc : ℳ.mem b c) :
      ℳ.mem a c :=
    h.elim (fun e => e ▸ hbc) fun hab => hc.transitive b hbc a hab
  rcases hCurrent.classify hZF.1 with hEmpty | ⟨p, hpO, hSucc⟩ | hLimit
  · exact Classical.byCases
      (fun hVE : ∀ m, ¬ ℳ.mem m currentValue => Or.inl (hZF.1.eq_of_empty_l hEmpty hVE))
      (fun hVE => Or.inr (hCVO.empty_mem_of_nonempty (ZF.modelsKP hZF)
        (Classical.byContradiction fun hNo => hVE fun m hm => hNo ⟨m, hm⟩) hEmpty))
  · have hp : ℳ.mem p current := hSucc.predecessor_mem
    obtain_dep ⟨pv, hpv, _⟩ := hNormal.1.1 p hpO
    have hpCV := le_lt hCVO (hPrevious p hp pv hpv)
      (hNormal.2.1 p current hpO hCurrent hp pv currentValue hpv hCurrentValue)
    exact of_subset fun m hm => ((hSucc m).mp hm).elim
      (fun hmp => hCVO.transitive p hpCV m hmp)
      fun hs => hZF.1.eq_of_same_members m p hs ▸ hpCV
  · obtain_dep ⟨range, hRange, hUnion⟩ := hNormal.2.2 current currentValue ⟨hLimit, hCurrentValue⟩
    refine of_subset fun m hm => ?_
    obtain_dep ⟨l, hl, hml⟩ := hLimit.2.2 m hm
    obtain_dep ⟨mv, hmv, _⟩ := hNormal.1.1 m (hLimit.1.mem hm)
    obtain_dep ⟨lv, hlv, _⟩ := hNormal.1.1 l (hLimit.1.mem hl)
    have hlvO := hNormal.1.2 l lv (hLimit.1.mem hl) hlv
    have hmLV := le_lt hlvO (hPrevious m hm mv hmv)
      (hNormal.2.1 m l (hLimit.1.mem hm) (hLimit.1.mem hl) hml mv lv hmv hlv)
    exact (hUnion m).mpr ⟨lv, (hRange lv).mpr ⟨l, hl, hlv⟩, hmLV⟩
/--
若两个可定义类关系在当前序数处取相同值的性质是递进的，
则它们在所有序数输入处逐点一致。
-/
theoremₛ agreeOnOrdinals_of_progressive
    .. (hZF) (env) (first second : Definitional.Project.BinarySchema parameterCount)
    (hProgressive : ∀ α, ℳ.IsOrdinal α →
      (∀ predecessor, ℳ.mem predecessor α →
        ∀ firstValue secondValue,
          first.denote env predecessor firstValue →
          second.denote env predecessor secondValue →
            firstValue = secondValue) →
      ∀ firstValue secondValue,
        first.denote env α firstValue →
        second.denote env α secondValue →
          firstValue = secondValue) :
    ∀ α, ℳ.IsOrdinal α →
      ∀ firstValue secondValue,
        first.denote env α firstValue →
        second.denote env α secondValue →
          firstValue = secondValue :=
  induction_of_unarySchema hZF env (first.agreeAt second) _
    (Definitional.Project.Formula.satisfies_agreeAt_iff hZF.1 env first second) hProgressive
end ZF
end SetTheory
end YesMetaZFC