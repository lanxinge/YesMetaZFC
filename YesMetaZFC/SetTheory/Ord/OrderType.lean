import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Ord.Arithmetic.Semantics
/-!
# 良序的序型
本文件为集合编码良序建立 Mostowski 坍缩所需的对象语言谓词与纸面语义。最终得到的
坍缩值和序型保持模型内部集合编码，不借用宿主层序数或宿主层函数。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
structure IsSetCodedWellOrder {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier : ℳ.Domain) : Prop where
  linear : ℳ.IsSetCodedLinearOrder 𝕀 relation carrier
  least :
    ∀ subset, ℳ.MemberSubset subset carrier → (∃ value, ℳ.mem value subset) →
        ∃ candidate, ℳ.mem candidate subset ∧
          ∀ value, ℳ.mem value subset →
            ℳ.SameMembers candidate value ∨
              ℳ.PairMember 𝕀 candidate value relation
noncomputable def IsPredecessorSet {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (predecessors relation carrier current : ℳ.Domain) : Prop :=
  ∀ value, ℳ.mem value predecessors ↔
    ℳ.mem value carrier ∧
      ℳ.PairMember 𝕀 value current relation
noncomputable def IsRelationInitialSegment {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (segment relation carrier : ℳ.Domain) : Prop :=
  ℳ.MemberSubset segment carrier ∧
    ∀ current, ℳ.mem current segment →
      ∀ predecessor, ℳ.mem predecessor carrier →
        ℳ.PairMember 𝕀 predecessor current relation →
          ℳ.mem predecessor segment
noncomputable def IsWellOrderCollapseFunction {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (function relation carrier domain : ℳ.Domain) : Prop :=
  ℳ.IsSetFunction 𝕀 function ∧
    ℳ.IsDomainOf 𝕀 domain function ∧
      ℳ.IsRelationInitialSegment 𝕀 domain relation carrier ∧
        ∀ current, ℳ.mem current domain →
          ∀ value, ℳ.PairMember 𝕀 current value function →
            ∀ member, ℳ.mem member value ↔
              ∃ predecessor,
                ℳ.mem predecessor domain ∧
                  ℳ.PairMember 𝕀 predecessor current relation ∧
                    ℳ.PairMember 𝕀 predecessor member function
noncomputable def IsWellOrderCollapseValue {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier current value : ℳ.Domain) : Prop :=
  ∃ predecessors function,
    ℳ.IsPredecessorSet 𝕀
        predecessors relation carrier current ∧
      ℳ.IsWellOrderCollapseFunction 𝕀
        function relation carrier predecessors ∧
        ℳ.IsRangeOf 𝕀 value function
end Structure
namespace Definitional
namespace Project
namespace Formula
noncomputable def isSetCodedWellOrder (𝒞 : OrderedPairConvention)
    {depth : Nat} (relation carrier : Term depth) : Formula 1 depth :=
  .conj (isRelation 𝒞 relation) (isWellOrderRelation 𝒞 relation carrier)
derive_free_closed isSetCodedWellOrder
noncomputable def isPredecessorSet (𝒞 : OrderedPairConvention)
    {depth : Nat} (predecessors relation carrier current : Term depth) :
    Formula 1 depth :=
  .forallE <| .iff (.mem Term.newest predecessors.weaken) <|
    .conj (.mem Term.newest carrier.weaken) (orderedPairMem 𝒞 Term.newest current.weaken
        relation.weaken)
derive_free_closed isPredecessorSet
noncomputable def isRelationInitialSegment (𝒞 : OrderedPairConvention)
    {depth : Nat} (segment relation carrier : Term depth) :
    Formula 1 depth :=
  .conj (subset segment carrier) <|
    forallMem segment <| forallMem carrier.weaken <| .imp (orderedPairMem 𝒞 Term.newest (.bound 1)
        relation.weaken.weaken) (.mem Term.newest segment.weaken.weaken)
derive_free_closed isRelationInitialSegment
noncomputable def isWellOrderCollapseFunction (𝒞 : OrderedPairConvention)
    {depth : Nat} (function relation carrier domain : Term depth) :
    Formula 1 depth :=
  .conj (isFunction 𝒞 function) <| .conj (isDomain 𝒞 domain function) <| .conj (isRelationInitialSegment 𝒞 domain relation carrier) <|
      forallMem domain <| .forallE <| .imp (orderedPairMem 𝒞 (.bound 1) Term.newest
          function.weaken.weaken) <|
        .forallE <| .iff (.mem Term.newest (.bound 1)) <|
          existsMem domain.weaken.weaken.weaken <| .conj (orderedPairMem 𝒞 Term.newest (.bound 3)
              relation.weaken.weaken.weaken.weaken) <|
            orderedPairMem 𝒞 Term.newest (.bound 1)
              function.weaken.weaken.weaken.weaken
derive_free_closed isWellOrderCollapseFunction
noncomputable def isWellOrderCollapseValue (𝒞 : OrderedPairConvention)
    {depth : Nat} (relation carrier current value : Term depth) :
    Formula 1 depth :=
  .existsE <| .existsE <| .conj (isPredecessorSet 𝒞 (.bound 1)
      relation.weaken.weaken carrier.weaken.weaken
      current.weaken.weaken) <| .conj (isWellOrderCollapseFunction 𝒞 Term.newest
      relation.weaken.weaken carrier.weaken.weaken (.bound 1)) (isRange 𝒞 value.weaken.weaken Term.newest)
derive_free_closed isWellOrderCollapseValue
theoremₛ satisfies_isPredecessorSet_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {depth : Nat} (env : Env ℳ depth) (predecessors relation carrier current : Term depth) :
    satisfies env (isPredecessorSet 𝒞
          predecessors relation carrier current) ↔
      ℳ.IsPredecessorSet 𝕀 (predecessors.eval env) (relation.eval env) (carrier.eval env) (current.eval env) := by
  simp only [isPredecessorSet, Structure.IsPredecessorSet,
    satisfies_forall_iff, satisfies_iff_iff, satisfies_conj_iff,
    satisfies_mem_iff, satisfies_orderedPairMem_iff 𝕀,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
/-- 集合编码良序公式与纸面语义一致。 -/
theoremₛ satisfies_isSetCodedWellOrder_iff
    .. (𝕀) {depth} (env) (relation carrier : Term depth) :
    satisfies env (isSetCodedWellOrder 𝒞 relation carrier) ↔
      ℳ.IsSetCodedWellOrder 𝕀 (relation.eval env) (carrier.eval env) := by
  have hLeast :
      satisfies env (.forallE <| .imp (.conj (subset Term.newest carrier.weaken) (existsMem Term.newest .truth)) <|
          .existsE <| isLeastOf (RelationSchema.setCoded 𝒞)
            (TermVector.singleton relation).weaken.weaken (.bound 1) Term.newest) ↔
        ∀ subset, ℳ.MemberSubset subset (carrier.eval env) → (∃ value, ℳ.mem value subset) →
          ∃ candidate, ℳ.mem candidate subset ∧
            ∀ value, ℳ.mem value subset →
              ℳ.SameMembers candidate value ∨ ℳ.PairMember 𝕀 candidate value (relation.eval env) := by
    simp only [satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff, satisfies_subset_iff,
      satisfies_existsMem_iff, satisfies_truth_iff, satisfies_exists_iff, satisfies_forallMem_iff,
      satisfies_mem_iff, satisfies_disj_iff, satisfies_extensionalEq_iff, satisfies_related_iff,
      isLeastOf, lessOrEqual, BinarySchema.denote_setCoded_iff 𝕀,
      TermVector.evalEnv_weaken, TermVector.evalEnv_singleton_bound,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken,
      Structure.MemberSubset, Structure.SameMembers, and_true]
    exact ⟨fun h s hs ⟨v, hv⟩ => h s ⟨hs, v, hv⟩, fun h s ⟨hs, v, hv⟩ => h s hs ⟨v, hv⟩⟩
  rw [isSetCodedWellOrder, isWellOrderRelation, isWellOrderOn, satisfies_conj_iff, satisfies_conj_iff]
  have hLin := satisfies_isSetCodedLinearOrder_iff 𝕀 env relation carrier
  rw [isSetCodedLinearOrder, isLinearOrderRelation, satisfies_conj_iff] at hLin
  exact ⟨fun ⟨hR, hL, hM⟩ => ⟨hLin.mp ⟨hR, hL⟩, hLeast.mp hM⟩,
    fun ⟨hL, hM⟩ => let ⟨hR, hL'⟩ := hLin.mpr hL; ⟨hR, hL', hLeast.mpr hM⟩⟩
theoremₛ satisfies_isRelationInitialSegment_iff
    .. (𝕀) {depth} (env) (segment relation carrier : Term depth) :
    satisfies env (isRelationInitialSegment 𝒞 segment relation carrier) ↔
      ℳ.IsRelationInitialSegment 𝕀 (segment.eval env) (relation.eval env) (carrier.eval env) := by
  simp only [isRelationInitialSegment, Structure.IsRelationInitialSegment,
    satisfies_conj_iff, satisfies_subset_iff, satisfies_forallMem_iff,
    satisfies_imp_iff, satisfies_orderedPairMem_iff 𝕀, satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Structure.MemberSubset]
  rfl
theoremₛ satisfies_isWellOrderCollapseFunction_iff
    .. (𝕀) (hExt : Extensional ℳ) {depth} (env) (function relation carrier domain : Term depth) :
    satisfies env (isWellOrderCollapseFunction 𝒞
          function relation carrier domain) ↔
      ℳ.IsWellOrderCollapseFunction 𝕀 (function.eval env) (relation.eval env) (carrier.eval env) (domain.eval env) := by
  simp only [isWellOrderCollapseFunction, Structure.IsWellOrderCollapseFunction,
    satisfies_conj_iff, satisfies_isFunction_iff 𝕀 hExt, satisfies_isDomain_iff 𝕀,
    satisfies_isRelationInitialSegment_iff 𝕀, satisfies_forallMem_iff,
    satisfies_existsMem_iff, satisfies_forall_iff, satisfies_imp_iff, satisfies_iff_iff,
    satisfies_orderedPairMem_iff 𝕀, satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl
theoremₛ satisfies_isWellOrderCollapseValue_iff
    .. (𝕀 hExt) {depth} (env) (relation carrier current value : Term depth) :
    satisfies env (isWellOrderCollapseValue 𝒞
          relation carrier current value) ↔
      ℳ.IsWellOrderCollapseValue 𝕀 (relation.eval env) (carrier.eval env) (current.eval env) (value.eval env) := by
  simp only [isWellOrderCollapseValue, Structure.IsWellOrderCollapseValue,
    satisfies_exists_iff, satisfies_conj_iff, satisfies_isPredecessorSet_iff 𝕀,
    satisfies_isWellOrderCollapseFunction_iff 𝕀 hExt, satisfies_isRange_iff 𝕀,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl
end Formula
namespace BinarySchema
/-- 用逆双射把序数隶属关系传输到目标载体。 -/
noncomputable def transportedOrdinalMembership (𝒞 : OrderedPairConvention) : BinarySchema 1 where
  code := closedₛ .existsE <| .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 4)) <| .conj (Formula.orderedPairMem 𝒞
      (.bound 2) (.bound 0) (.bound 4)) (.mem (.bound 1) (.bound 0))
noncomputable def wellOrderCollapseValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ Formula.isWellOrderCollapseValue 𝒞 (.bound 2) (.bound 3) (.bound 1) (.bound 0)
end BinarySchema
namespace UnarySchema
/-- 从固定载体中分离当前点的全部严格前驱。 -/
noncomputable def wellOrderPredecessorMembership (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ Formula.orderedPairMem 𝒞
    Term.newest (.bound 2) (.bound 1)
/-- 从良序载体中分离函数值落入固定子集的输入。 -/
noncomputable def wellOrderRangePreimageMembership (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ Formula.existsMem (.bound 2) <|
    Formula.orderedPairMem 𝒞 (.bound 1) Term.newest (.bound 2)
/-- 当前点的良序坍缩值存在且唯一。 -/
noncomputable def wellOrderCollapseValueExistsUnique (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ .conj (.existsE <| Formula.isWellOrderCollapseValue 𝒞 (.bound 2) (.bound 3) (.bound 1) (.bound 0)) <|
    .forallE <| .forallE <| .imp (.conj (Formula.isWellOrderCollapseValue 𝒞 (.bound 3) (.bound 4) (.bound 2) (.bound 1)) (Formula.isWellOrderCollapseValue 𝒞
          (.bound 3) (.bound 4) (.bound 2) (.bound 0))) (Formula.extensionalEq (.bound 1) (.bound 0))
end UnarySchema
namespace Formula
/-- 传输后的序关系由逆双射像之间的序数隶属关系精确刻画。 -/
theoremₛ denote_transportedOrdinalMembership_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 1) (left right : ℳ.Domain) :
    (BinarySchema.transportedOrdinalMembership 𝒞).denote
        env left right ↔
      ∃ leftOrdinal rightOrdinal,
        ℳ.PairMember 𝕀 left leftOrdinal (env.bound 0) ∧
          ℳ.PairMember 𝕀 right rightOrdinal (env.bound 0) ∧
            ℳ.mem leftOrdinal rightOrdinal := by
  simp only [BinarySchema.transportedOrdinalMembership, schema_eval,
    satisfies_exists_iff, satisfies_conj_iff, satisfies_orderedPairMem_iff 𝕀, satisfies_mem_iff]
  rfl
/-- 前驱成员模式的纸面语义。 -/
theoremₛ satisfies_wellOrderPredecessorMembership_iff
    .. (𝕀) (env : Env ℳ 2) (value : ℳ.Domain) :
    (UnarySchema.wellOrderPredecessorMembership 𝒞).denote env value ↔
      ℳ.PairMember 𝕀 value (env.bound 1) (env.bound 0) := by
  simp only [schema_read, UnarySchema.wellOrderPredecessorMembership,
    satisfies_orderedPairMem_iff 𝕀]
  rfl
/-- 良序值域逆像成员模式的纸面语义。 -/
theoremₛ satisfies_wellOrderRangePreimageMembership_iff
    .. (𝕀) (env : Env ℳ 2) (input : ℳ.Domain) :
    (UnarySchema.wellOrderRangePreimageMembership 𝒞).denote env input ↔
      ∃ output,
        ℳ.mem output (env.bound 1) ∧
          ℳ.PairMember 𝕀 input output (env.bound 0) := by
  simp only [schema_read, UnarySchema.wellOrderRangePreimageMembership,
    satisfies_existsMem_iff, satisfies_orderedPairMem_iff 𝕀]
  rfl
theoremₛ denote_wellOrderCollapseValue_iff
    .. (𝕀) (hExt : Extensional ℳ) (env : Env ℳ 2) (current value : ℳ.Domain) :
    (BinarySchema.wellOrderCollapseValue 𝒞).denote
        env current value ↔
      ℳ.IsWellOrderCollapseValue 𝕀 (env.bound 0) (env.bound 1) current value := by
  simp only [schema_read, BinarySchema.wellOrderCollapseValue,
    satisfies_isWellOrderCollapseValue_iff 𝕀 hExt]
  rfl
/-- 坍缩值存在唯一模式的纸面语义。 -/
theoremₛ satisfies_wellOrderCollapseValueExistsUnique_iff
    .. (𝕀 hExt) (env : Env ℳ 2) (current : ℳ.Domain) :
    (UnarySchema.wellOrderCollapseValueExistsUnique 𝒞).denote env current ↔
      ∃ value,
        ℳ.IsWellOrderCollapseValue 𝕀 (env.bound 0) (env.bound 1) current value ∧
          ∀ other,
            ℳ.IsWellOrderCollapseValue 𝕀 (env.bound 0) (env.bound 1) current other →
              other = value := by
  simp only [schema_read, UnarySchema.wellOrderCollapseValueExistsUnique,
    satisfies_conj_iff, satisfies_exists_iff, satisfies_forall_iff, satisfies_imp_iff,
    satisfies_isWellOrderCollapseValue_iff 𝕀 hExt, satisfies_extensionalEq_iff_eq hExt,
    Term.eval_bound]
  exact ⟨fun ⟨⟨v, hv⟩, u⟩ => ⟨v, hv, fun o ho => (u v o ⟨hv, ho⟩).symm⟩,
    fun ⟨v, hv, u⟩ => ⟨⟨v, hv⟩, fun a b ⟨ha, hb⟩ => (u a ha).trans (u b hb).symm⟩⟩
end Formula
end Project
end Definitional

set_predicate_rule wellOrderPredecessor := Definitional.Project.Formula.satisfies_isPredecessorSet_iff
set_predicate_rule setCodedWellOrder := Definitional.Project.Formula.satisfies_isSetCodedWellOrder_iff
set_predicate_rule relationInitialSegment := Definitional.Project.Formula.satisfies_isRelationInitialSegment_iff
set_predicate_rule wellOrderCollapseFn := Definitional.Project.Formula.satisfies_isWellOrderCollapseFunction_iff
set_predicate_rule wellOrderCollapseVal := Definitional.Project.Formula.satisfies_isWellOrderCollapseValue_iff

private noncomputable abbrev env1 (ℳ : Structure.{u}) (a : ℳ.Domain) : Env ℳ 1 :=
  ⟨fun _ => a, fun _ => Classical.choice ℳ.nonempty⟩

private noncomputable abbrev env2 (ℳ : Structure.{u}) (a b : ℳ.Domain) : Env ℳ 2 :=
  ⟨Fin.cases a <| Fin.cases b Fin.elim0, fun _ => Classical.choice ℳ.nonempty⟩
namespace Structure.IsSetCodedWellOrder
/-- 良序关系没有载体内自环。 -/
theoremₛ irrefl {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {relation carrier value : ℳ.Domain} (hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hValue : ℳ.mem value carrier) :
    ¬ ℳ.PairMember 𝕀 value value relation :=
  hOrder.linear.2.1.1 value hValue
/-- 良序关系在载体上保持传递。 -/
theoremₛ trans .. {𝕀 relation carrier left middle right} (hOrder)
    (hLeft : ℳ.mem left carrier) (hMiddle : ℳ.mem middle carrier) (hRight : ℳ.mem right carrier)
    (hLeftMiddle : ℳ.PairMember 𝕀 left middle relation) (hMiddleRight : ℳ.PairMember 𝕀 middle right relation) :
    ℳ.PairMember 𝕀 left right relation := by balance [hOrder.linear.2.1.2]
/-- 良序关系在线性载体上给出三分比较。 -/
theoremₛ compare .. {𝕀 relation carrier left right} (hOrder hLeft hRight) :
    ℳ.SameMembers left right ∨
      ℳ.PairMember 𝕀 left right relation ∨
        ℳ.PairMember 𝕀 right left relation := by balance [hOrder.linear.2.2]
/--
若反例类能在载体内分离成集合，则集合编码良序支持对应的良序归纳。
-/
theoremₛ induction
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {relation carrier : ℳ.Domain} (hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (property : ℳ.Domain → Prop) (hCounterexamples :
      ∃ counterexamples, ∀ value,
        ℳ.mem value counterexamples ↔
          ℳ.mem value carrier ∧ ¬ property value) (hProgressive :
      ∀ current, ℳ.mem current carrier → (∀ predecessor, ℳ.mem predecessor carrier →
          ℳ.PairMember 𝕀 predecessor current relation →
            property predecessor) →
          property current) :
    ∀ current, ℳ.mem current carrier → property current := by
  intro current hCurrent
  apply Classical.byContradiction
  intro hNot
  obtain_dep ⟨c, hc⟩ := hCounterexamples
  have hSub : ℳ.MemberSubset c carrier := fun v hv => ((hc v).mp hv).1
  obtain_dep ⟨least, hLeastMem, hLeast⟩ := hOrder.least c hSub ⟨current, (hc current).mpr ⟨hCurrent, hNot⟩⟩
  have hL := (hc least).mp hLeastMem
  refine hL.2 (hProgressive least hL.1 fun p hpC hpl => Classical.byContradiction fun hp => ?_)
  rcases hLeast p ((hc p).mpr ⟨hpC, hp⟩) with hSame | hlp
  · exact hOrder.irrefl hL.1 (hExt.eq_of_same_members least p hSame ▸ hpl)
  · exact hOrder.irrefl hL.1 (hOrder.trans hL.1 hpC hL.1 hlp hpl)
end Structure.IsSetCodedWellOrder
namespace Structure.IsPredecessorSet
/-- 同一载体中同一点的两个前驱集相等。 -/
theoremₛ eq {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {left right relation carrier current : ℳ.Domain} (hLeft :
      ℳ.IsPredecessorSet 𝕀 left relation carrier current) (hRight :
      ℳ.IsPredecessorSet 𝕀 right relation carrier current) :
    left = right := hExt.eq_of_spec_l hLeft hRight
/-- 良序中某一点的前驱集是真初段所需的向下闭初段。 -/
theoremₛ isInitialSegment {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {predecessors relation carrier current : ℳ.Domain} (hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hCurrent : ℳ.mem current carrier) (hPredecessors :
      ℳ.IsPredecessorSet 𝕀
        predecessors relation carrier current) :
    ℳ.IsRelationInitialSegment 𝕀
      predecessors relation carrier := by
  refine ⟨fun v hv => ((hPredecessors v).mp hv).1, fun c hc p hp hpc => (hPredecessors p).mpr ⟨hp, ?_⟩⟩
  have hc' := (hPredecessors c).mp hc
  exact hOrder.trans hp hc'.1 hCurrent hpc hc'.2
end Structure.IsPredecessorSet
namespace Structure.IsRelationInitialSegment
/-- 整个载体是自身的向下闭初段。 -/
theoremₛ refl {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier : ℳ.Domain) :
    ℳ.IsRelationInitialSegment 𝕀 carrier relation carrier :=
  ⟨fun _ h => h, fun _ _ _ h _ => h⟩
end Structure.IsRelationInitialSegment
namespace ZF
/-- ZF 中集合编码关系的载体内前驱集存在。 -/
theoremₛ exists_wellOrderPredecessorSet
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier current : ℳ.Domain) :
    ∃ predecessors,
      ℳ.IsPredecessorSet 𝕀
        predecessors relation carrier current := by
  let η := env2 ℳ relation current
  obtain_dep ⟨p, hp⟩ := separation_exists_d hZF (Definitional.Project.UnarySchema.wellOrderPredecessorMembership 𝒞) η carrier
  exact ⟨p, fun v => (hp v).trans (and_congr_right fun _ =>
    Definitional.Project.Formula.satisfies_wellOrderPredecessorMembership_iff 𝕀 η v)⟩
end ZF
namespace Structure.IsWellOrderCollapseFunction
/-- 坍缩函数限制到定义域内一点的前驱集后仍满足同一坍缩方程。 -/
theoremₛ restriction
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {function relation carrier domain current predecessors
      restricted : ℳ.Domain} (hOrder :
      ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hFunction :
      ℳ.IsWellOrderCollapseFunction 𝕀
        function relation carrier domain) (hCurrent : ℳ.mem current domain) (hPredecessors :
      ℳ.IsPredecessorSet 𝕀
        predecessors relation carrier current) (hRestriction :
      ℳ.IsRestrictionOf 𝕀 restricted function predecessors) :
    ℳ.IsWellOrderCollapseFunction 𝕀
      restricted relation carrier predecessors := by
  have hCC : ℳ.mem current carrier := hFunction.2.2.1.1 current hCurrent
  have hSub : ℳ.MemberSubset predecessors domain := fun p hp =>
    let d := (hPredecessors p).mp hp; hFunction.2.2.1.2 current hCurrent p d.1 d.2
  refine ⟨hRestriction.isSetFunction hFunction.1, hRestriction.isDomainOf hFunction.2.1 hSub,
    hPredecessors.isInitialSegment hOrder hCC, fun x hx v hv m => ?_⟩
  rw [hFunction.2.2.2 x (hSub x hx) v ((hRestriction.2 x v).mp hv).2 m]
  refine ⟨fun ⟨p, hpD, hpx, hpm⟩ => ?_, fun ⟨p, hpP, hpx, hpm⟩ => ⟨p, hSub p hpP, hpx, ((hRestriction.2 p m).mp hpm).2⟩⟩
  have hxc := (hPredecessors x).mp hx
  have hpP := (hPredecessors p).mpr ⟨hFunction.2.2.1.1 p hpD, hOrder.trans (hFunction.2.2.1.1 p hpD) hxc.1 hCC hpx hxc.2⟩
  exact ⟨p, hpP, hpx, (hRestriction.2 p m).mpr ⟨hpP, hpm⟩⟩
/-- 坍缩函数在定义域内一点的函数值正是该点的坍缩值。 -/
theoremₛ collapseValue_of_pairMember
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {function relation carrier domain current value : ℳ.Domain} (hOrder :
      ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hFunction :
      ℳ.IsWellOrderCollapseFunction 𝕀
        function relation carrier domain) (hCurrent : ℳ.mem current domain) (hValue : ℳ.PairMember 𝕀 current value function) :
    ℳ.IsWellOrderCollapseValue 𝕀
      relation carrier current value := by
  obtain_dep ⟨preds, hPreds⟩ := ZF.exists_wellOrderPredecessorSet hZF 𝕀 relation carrier current
  obtain_dep ⟨rest, hRest⟩ := ZF.exists_restriction hZF 𝕀 function preds
  refine ⟨preds, rest, hPreds, hFunction.restriction 𝕀 hOrder hCurrent hPreds hRest, fun m => ?_⟩
  rw [hFunction.2.2.2 current hCurrent value hValue m]
  refine ⟨fun ⟨p, hpD, hpc, hpm⟩ => ⟨p, (hRest.2 p m).mpr ⟨(hPreds p).mpr ⟨hFunction.2.2.1.1 p hpD, hpc⟩, hpm⟩⟩,
    fun ⟨p, hpR⟩ => ?_⟩
  have h1 := (hRest.2 p m).mp hpR
  have h2 := (hPreds p).mp h1.1
  exact ⟨p, hFunction.2.2.1.2 current hCurrent p h2.1 h2.2, h2.2, h1.2⟩
/--
同一初段上的两个坍缩函数若各点坍缩值唯一，则两个函数图相等。
-/
theoremₛ eq_of_collapseValue_unique
    .. (hZF 𝕀) {left right relation carrier domain} (hOrder)
    (hLeft : ℳ.IsWellOrderCollapseFunction 𝕀 left relation carrier domain)
    (hRight : ℳ.IsWellOrderCollapseFunction 𝕀 right relation carrier domain)
    (hUnique : ∀ current, ℳ.mem current domain →
      ∀ first second, ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current first →
        ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current second → first = second) :
    left = right := by
  apply hLeft.1.1.eq_of_pairMember_iff hZF.1 hRight.1.1
  have transfer {f g : ℳ.Domain}
      (hf : ℳ.IsWellOrderCollapseFunction 𝕀 f relation carrier domain)
      (hg : ℳ.IsWellOrderCollapseFunction 𝕀 g relation carrier domain)
      {c v : ℳ.Domain} (hp : ℳ.PairMember 𝕀 c v f) : ℳ.PairMember 𝕀 c v g := by
    have hc := (hf.2.1 c).mpr ⟨v, hp⟩
    obtain_dep ⟨s, hs⟩ := (hg.2.1 c).mp hc
    have heq := hUnique c hc v s (hf.collapseValue_of_pairMember hZF 𝕀 hOrder hc hp)
      (hg.collapseValue_of_pairMember hZF 𝕀 hOrder hc hs)
    exact heq ▸ hs
  exact fun _ _ => ⟨transfer hLeft hRight, transfer hRight hLeft⟩
/-- 全载体坍缩函数是单射。 -/
theoremₛ isSetInjective
    .. (hZF 𝕀) {function relation carrier} (hOrder)
    (hFunction : ℳ.IsWellOrderCollapseFunction 𝕀 function relation carrier carrier) :
    ℳ.IsSetInjective 𝕀 function := by
  intro first second output hFirst hSecond
  have hFC := (hFunction.2.1 first).mpr ⟨output, hFirst⟩
  have hSC := (hFunction.2.1 second).mpr ⟨output, hSecond⟩
  have no_lt {a b} (ha : ℳ.mem a carrier) (hb : ℳ.mem b carrier)
      (fa : ℳ.PairMember 𝕀 a output function) (fb : ℳ.PairMember 𝕀 b output function)
      (hab : ℳ.PairMember 𝕀 a b relation) : False :=
    KP.mem_irrefl_d (ZF.modelsKP hZF) output ((hFunction.2.2.2 b hb output fb output).mpr ⟨a, ha, hab, fa⟩)
  rcases hOrder.compare hFC hSC with hSame | hlt | hgt
  · exact hZF.1.eq_of_same_members first second hSame
  · exact (no_lt hFC hSC hFirst hSecond hlt).elim
  · exact (no_lt hSC hFC hSecond hFirst hgt).elim
/-- 坍缩函数把原良序关系精确变为值域上的隶属关系。 -/
theoremₛ relation_iff_mem
    .. (hZF 𝕀) {function relation carrier first second firstValue secondValue} (hOrder)
    (hFunction : ℳ.IsWellOrderCollapseFunction 𝕀 function relation carrier carrier)
    (hFirst : ℳ.PairMember 𝕀 first firstValue function)
    (hSecond : ℳ.PairMember 𝕀 second secondValue function) :
    ℳ.PairMember 𝕀 first second relation ↔
      ℳ.mem firstValue secondValue := by
  have hFC := (hFunction.2.1 first).mpr ⟨firstValue, hFirst⟩
  have hSC := (hFunction.2.1 second).mpr ⟨secondValue, hSecond⟩
  rw [hFunction.2.2.2 second hSC secondValue hSecond firstValue]
  refine ⟨fun h => ⟨first, hFC, h, hFirst⟩, fun ⟨p, _, hps, hpf⟩ => ?_⟩
  exact hFunction.isSetInjective hZF 𝕀 hOrder first p firstValue hFirst hpf ▸ hps
end Structure.IsWellOrderCollapseFunction
namespace ZF
/--
若某个向下闭初段上每一点的坍缩值都存在唯一，则这些值可由 Replacement 收集成该
初段上的坍缩函数。
-/
theoremₛ exists_wellOrderCollapseFunction
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {relation carrier domain : ℳ.Domain} (hOrder :
      ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hInitial :
      ℳ.IsRelationInitialSegment 𝕀 domain relation carrier) (hValues :
      ∀ current, ℳ.mem current domain →
        ∃ value,
          ℳ.IsWellOrderCollapseValue 𝕀
              relation carrier current value ∧
            ∀ other,
              ℳ.IsWellOrderCollapseValue 𝕀
                  relation carrier current other →
                other = value) :
    ∃ function,
      ℳ.IsWellOrderCollapseFunction 𝕀
        function relation carrier domain := by
  let env := env2 ℳ relation carrier
  let valueSchema := Definitional.Project.BinarySchema.wellOrderCollapseValue 𝒞
  have hGraph (x p : ℳ.Domain) :
      (valueSchema.functionGraph 𝒞).denote env x p ↔
        ∃ v, ℳ.IsWellOrderCollapseValue 𝕀 relation carrier x v ∧ 𝕀.Codes p x v :=
    (Definitional.Project.Formula.denote_functionGraph_iff 𝕀 valueSchema env x p).trans
      (exists_congr fun _ => and_congr_left fun _ =>
        Definitional.Project.Formula.denote_wellOrderCollapseValue_iff 𝕀 hZF.1 env x _)
  have hGraphTotal : ∀ current, ℳ.mem current domain → ∃ pair, (valueSchema.functionGraph 𝒞).denote env current pair := by
    intro c hc
    obtain_dep ⟨v, hv, _⟩ := hValues c hc
    obtain_dep ⟨p, hp⟩ := 𝕀.total c v
    exact ⟨p, (hGraph c p).mpr ⟨v, hv, hp⟩⟩
  have hGraphUnique : ∀ current, ℳ.mem current domain →
      ∀ first second, (valueSchema.functionGraph 𝒞).denote env current first →
        (valueSchema.functionGraph 𝒞).denote env current second → first = second := by
    intro c hc p₁ p₂ h₁ h₂
    obtain_dep ⟨v₁, hv₁, hc₁⟩ := (hGraph c p₁).mp h₁
    obtain_dep ⟨v₂, hv₂, hc₂⟩ := (hGraph c p₂).mp h₂
    obtain_dep ⟨_, _, hU⟩ := hValues c hc
    exact 𝕀.unique ((hU v₁ hv₁).symm ▸ hc₁) ((hU v₂ hv₂).symm ▸ hc₂)
  obtain_dep ⟨function, hFunctionMembers⟩ :=
    exists_functionalImageOn hZF (valueSchema.functionGraph 𝒞) env domain hGraphTotal hGraphUnique
  have hPairMember (c v : ℳ.Domain) :
      ℳ.PairMember 𝕀 c v function ↔ ℳ.mem c domain ∧ ℳ.IsWellOrderCollapseValue 𝕀 relation carrier c v := by
    constructor
    · rintro ⟨p, hCode, hp⟩
      obtain_dep ⟨s, hs, hg⟩ := (hFunctionMembers p).mp hp
      obtain_dep ⟨o, ho, hc⟩ := (hGraph s p).mp hg
      obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hCode hc
      exact ⟨hs, ho⟩
    · rintro ⟨hc, hv⟩
      obtain_dep ⟨p, hCode⟩ := 𝕀.total c v
      exact ⟨p, hCode, (hFunctionMembers p).mpr ⟨c, hc, (hGraph c p).mpr ⟨v, hv, hCode⟩⟩⟩
  have hRel : ℳ.IsSetRelation 𝕀 function := fun p hp => by
    obtain_dep ⟨c, _, hg⟩ := (hFunctionMembers p).mp hp
    obtain_dep ⟨v, _, hc⟩ := (hGraph c p).mp hg
    exact ⟨c, v, hc⟩
  have hFn : ℳ.IsSetFunction 𝕀 function := ⟨hRel, fun c v₁ v₂ h₁ h₂ => by
    obtain_dep ⟨hc, hv₁⟩ := (hPairMember c v₁).mp h₁
    obtain_dep ⟨_, _, hU⟩ := hValues c hc
    exact (hU v₁ hv₁).trans (hU v₂ ((hPairMember c v₂).mp h₂).2).symm⟩
  have hDom : ℳ.IsDomainOf 𝕀 domain function := fun c =>
    ⟨fun hc => let ⟨v, hv, _⟩ := hValues c hc; ⟨v, (hPairMember c v).mpr ⟨hc, hv⟩⟩,
     fun ⟨_, hv⟩ => ((hPairMember c _).mp hv).1⟩
  refine ⟨function, hFn, hDom, hInitial, fun c hc v hv m => ?_⟩
  obtain_dep ⟨preds, prior, hPreds, hPrior, hRange⟩ := ((hPairMember c v).mp hv).2
  rw [hRange m]
  constructor
  · rintro ⟨p, hpm⟩
    have hpP := (hPrior.2.1 p).mpr ⟨m, hpm⟩
    have hpd := (hPreds p).mp hpP
    have hpD := hInitial.2 c hc p hpd.1 hpd.2
    exact ⟨p, hpD, hpd.2, (hPairMember p m).mpr ⟨hpD, hPrior.collapseValue_of_pairMember hZF 𝕀 hOrder hpP hpm⟩⟩
  · rintro ⟨p, hpD, hpc, hpm⟩
    have hpP := (hPreds p).mpr ⟨hInitial.1 p hpD, hpc⟩
    obtain_dep ⟨pv, hpv⟩ := (hPrior.2.1 p).mp hpP
    obtain_dep ⟨_, _, hU⟩ := hValues p hpD
    have heq := (hU m ((hPairMember p m).mp hpm).2).trans
      (hU pv (hPrior.collapseValue_of_pairMember hZF 𝕀 hOrder hpP hpv)).symm
    exact ⟨p, heq ▸ hpv⟩
end ZF
namespace Structure
/-- `ordinal` 是集合编码良序的规范坍缩值域。 -/
noncomputable def IsWellOrderType {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier ordinal : ℳ.Domain) : Prop :=
  ∃ function,
    ℳ.IsWellOrderCollapseFunction 𝕀
        function relation carrier carrier ∧
      ℳ.IsRangeOf 𝕀 ordinal function
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- `ordinal` 是集合编码良序的规范坍缩值域。 -/
noncomputable def isWellOrderType (𝒞 : OrderedPairConvention)
    {depth : Nat} (relation carrier ordinal : Term depth) : Formula 1 depth :=
  .existsE <| .conj (isWellOrderCollapseFunction 𝒞 Term.newest
      relation.weaken carrier.weaken carrier.weaken) (isRange 𝒞 ordinal.weaken Term.newest)
derive_free_closed isWellOrderType
/-- 良序规范序型公式与纸面坍缩值域一致。 -/
theoremₛ satisfies_isWellOrderType_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (relation carrier ordinal : Term depth) :
    satisfies env (isWellOrderType 𝒞 relation carrier ordinal) ↔
      ℳ.IsWellOrderType 𝕀 (relation.eval env) (carrier.eval env) (ordinal.eval env) := by
  simp only [isWellOrderType, Structure.IsWellOrderType,
    satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isWellOrderCollapseFunction_iff 𝕀 hExt,
    satisfies_isRange_iff 𝕀,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
end Formula
end Project
end Definitional

set_predicate_rule wellOrderType := Definitional.Project.Formula.satisfies_isWellOrderType_iff

namespace ZF
private theoremₛ wellOrderCollapseRange_eq
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {relation carrier domain f₁ f₂ o₁ o₂ : ℳ.Domain}
    (hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier)
    (hF₁ : ℳ.IsWellOrderCollapseFunction 𝕀 f₁ relation carrier domain)
    (hF₂ : ℳ.IsWellOrderCollapseFunction 𝕀 f₂ relation carrier domain)
    (hR₁ : ℳ.IsRangeOf 𝕀 o₁ f₁) (hR₂ : ℳ.IsRangeOf 𝕀 o₂ f₂)
    (hUnique : ∀ current, ℳ.mem current domain →
      ∀ first second,
        ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current first →
        ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current second →
        first = second) :
    o₂ = o₁ := by
  have hEq := hF₂.eq_of_collapseValue_unique hZF 𝕀 hOrder hF₁ hUnique
  subst f₂
  exact hR₂.eq hZF.1 hR₁
/-- 集合编码良序中每一点的规范坍缩值都存在且唯一。 -/
theoremₛ wellOrderCollapseValue_existsUnique
    .. (hZF 𝕀) {relation carrier} (hOrder) :
    ∀ current, ℳ.mem current carrier →
      ∃ value,
        ℳ.IsWellOrderCollapseValue 𝕀
            relation carrier current value ∧
          ∀ other,
            ℳ.IsWellOrderCollapseValue 𝕀
                relation carrier current other →
              other = value := by
  let η := env2 ℳ relation carrier
  let property : ℳ.Domain → Prop := fun current =>
    ∃ value, ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current value ∧
      ∀ other, ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current other → other = value
  apply hOrder.induction hZF.1 property
  · obtain_dep ⟨c, hc⟩ := separation_exists_d hZF
      (Definitional.Project.UnarySchema.wellOrderCollapseValueExistsUnique 𝒞).neg η carrier
    exact ⟨c, fun x => (hc x).trans (by
      simp only [Definitional.Project.UnarySchema.denote_neg, property,
        Definitional.Project.Formula.satisfies_wellOrderCollapseValueExistsUnique_iff 𝕀 hZF.1 η x]
      rfl)⟩
  · intro current hCurrent hPrevious
    obtain_dep ⟨preds, hPreds⟩ := exists_wellOrderPredecessorSet hZF 𝕀 relation carrier current
    have hPV : ∀ p, ℳ.mem p preds → property p := fun p hp =>
      let d := (hPreds p).mp hp; hPrevious p d.1 d.2
    obtain_dep ⟨fn, hFn⟩ := exists_wellOrderCollapseFunction hZF 𝕀 hOrder
      (hPreds.isInitialSegment hOrder hCurrent) hPV
    obtain_dep ⟨v, hRange⟩ := exists_range_of_setFunction hZF 𝕀 hFn.1 hFn.2.1
    refine ⟨v, ⟨preds, fn, hPreds, hFn, hRange⟩, fun other ⟨op, of, hop, hof, hor⟩ => ?_⟩
    obtain_dep rfl := hop.eq hZF.1 hPreds
    exact wellOrderCollapseRange_eq hZF 𝕀 hOrder hFn hof hRange hor fun p hp s₁ s₂ hs₁ hs₂ =>
      let ⟨_, _, hU⟩ := hPV p hp; (hU s₁ hs₁).trans (hU s₂ hs₂).symm
/-- 每个集合编码良序都有唯一的规范坍缩序型。 -/
theoremₛ wellOrderType_existsUnique
    .. (hZF 𝕀) {relation carrier} (hOrder) :
    ∃ ordinal,
      ℳ.IsWellOrderType 𝕀 relation carrier ordinal ∧
        ∀ other,
          ℳ.IsWellOrderType 𝕀 relation carrier other →
            other = ordinal := by
  have hValues := wellOrderCollapseValue_existsUnique hZF 𝕀 hOrder
  obtain_dep ⟨fn, hFn⟩ := exists_wellOrderCollapseFunction hZF 𝕀 hOrder
    (Structure.IsRelationInitialSegment.refl 𝕀 relation carrier) hValues
  obtain_dep ⟨ord, hRange⟩ := exists_range_of_setFunction hZF 𝕀 hFn.1 hFn.2.1
  refine ⟨ord, ⟨fn, hFn, hRange⟩, fun other ⟨of, hof, hor⟩ =>
    wellOrderCollapseRange_eq hZF 𝕀 hOrder hFn hof hRange hor fun c hc s₁ s₂ hs₁ hs₂ =>
      let ⟨_, _, hU⟩ := hValues c hc; (hU s₁ hs₁).trans (hU s₂ hs₂).symm⟩
end ZF
namespace Structure.IsWellOrderType
/-- 良序载体与其规范序型等势。 -/
theoremₛ equinumerous
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {relation carrier ordinal : ℳ.Domain} (hOrder :
      ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hType :
      ℳ.IsWellOrderType 𝕀 relation carrier ordinal) :
    ℳ.Equinumerous 𝕀 carrier ordinal := by
  obtain_dep ⟨fn, hFn, hRange⟩ := hType
  refine ⟨fn, ⟨⟨⟨hFn.1, hFn.2.1, fun i hi => ?_⟩, hFn.isSetInjective hZF 𝕀 hOrder⟩, fun o ho => ?_⟩⟩
  · obtain_dep ⟨o, ho⟩ := (hFn.2.1 i).mp hi
    exact ⟨o, (hRange o).mpr ⟨i, ho⟩, ho⟩
  · obtain_dep ⟨i, hi⟩ := (hRange o).mp ho
    exact ⟨i, (hFn.2.1 i).mpr ⟨o, hi⟩, hi⟩
/-- 良序的规范坍缩值域是序数。 -/
theoremₛ isOrdinal
    .. (hZF 𝕀) {relation carrier ordinal} (hOrder hType) :
    ℳ.IsOrdinal ordinal := by
  obtain_dep ⟨fn, hFn, hRange⟩ := hType
  have inv {y} (hy : ℳ.mem y ordinal) : ∃ x, ℳ.mem x carrier ∧ ℳ.PairMember 𝕀 x y fn := by
    obtain_dep ⟨x, hxy⟩ := (hRange y).mp hy
    exact ⟨x, (hFn.2.1 x).mpr ⟨y, hxy⟩, hxy⟩
  have mem_or_eq {a b x y} (hax : ℳ.PairMember 𝕀 a x fn) (hby : ℳ.PairMember 𝕀 b y fn)
      (hCmp : ℳ.SameMembers a b ∨ ℳ.PairMember 𝕀 a b relation) :
      ℳ.SameMembers x y ∨ ℳ.mem x y := by
    rcases hCmp with hSame | hlt
    · obtain_dep rfl := hZF.1.eq_of_same_members a b hSame
      have heq := hFn.1.2 a x y hax hby
      exact .inl fun _ => by simp [heq]
    · exact .inr ((hFn.relation_iff_mem hZF 𝕀 hOrder hax hby).mp hlt)
  have hTrans : ℳ.TransitiveSet ordinal := fun y hy m hm => by
    obtain_dep ⟨c, hc, hcy⟩ := inv hy
    obtain_dep ⟨p, _, _, hpm⟩ := (hFn.2.2.2 c hc y hcy m).mp hm
    exact (hRange m).mpr ⟨p, hpm⟩
  refine ⟨hTrans, ⟨{
    irrefl := fun v _ h => KP.mem_irrefl_d (ZF.modelsKP hZF) v h
    trans := fun l hl m hm r hr hlm hmr => by
      obtain_dep ⟨a, ha, hal⟩ := inv hl
      obtain_dep ⟨b, hb, hbm⟩ := inv hm
      obtain_dep ⟨c, hc, hcr⟩ := inv hr
      have rel := hOrder.trans ha hb hc
        ((hFn.relation_iff_mem hZF 𝕀 hOrder hal hbm).mpr hlm)
        ((hFn.relation_iff_mem hZF 𝕀 hOrder hbm hcr).mpr hmr)
      exact (hFn.relation_iff_mem hZF 𝕀 hOrder hal hcr).mp rel
    compare := fun l hl r hr => by
      obtain_dep ⟨a, ha, hal⟩ := inv hl
      obtain_dep ⟨b, hb, hbr⟩ := inv hr
      rcases hOrder.compare ha hb with hSame | hlt | hgt
      · exact (mem_or_eq hal hbr (.inl hSame)).elim Or.inl (fun h => .inr (.inl h))
      · exact .inr (.inl ((hFn.relation_iff_mem hZF 𝕀 hOrder hal hbr).mp hlt))
      · exact .inr (.inr ((hFn.relation_iff_mem hZF 𝕀 hOrder hbr hal).mp hgt))
  }, fun subset hSub ⟨v, hv⟩ => ?_⟩⟩
  let η := env2 ℳ fn subset
  obtain_dep ⟨pre, hPre⟩ := ZF.separation_exists_d hZF
    (Definitional.Project.UnarySchema.wellOrderRangePreimageMembership 𝒞) η carrier
  have hPreIff x : ℳ.mem x pre ↔ ℳ.mem x carrier ∧ ∃ o, ℳ.mem o subset ∧ ℳ.PairMember 𝕀 x o fn :=
    (hPre x).trans (and_congr_right fun _ =>
      Definitional.Project.Formula.satisfies_wellOrderRangePreimageMembership_iff 𝕀 η x)
  obtain_dep ⟨vIn, _, hvIn⟩ := inv (hSub v hv)
  obtain_dep ⟨la, hla, hMin⟩ := hOrder.least pre (fun x hx => ((hPreIff x).mp hx).1)
    ⟨vIn, (hPreIff vIn).mpr ⟨(hFn.2.1 vIn).mpr ⟨v, hvIn⟩, v, hv, hvIn⟩⟩
  obtain_dep ⟨_, lv, hlvS, hlv⟩ := (hPreIff la).mp hla
  refine ⟨lv, hlvS, fun ov hov => ?_⟩
  obtain_dep ⟨oa, _, hoa⟩ := inv (hSub ov hov)
  have hCmp := hMin oa ((hPreIff oa).mpr ⟨(hFn.2.1 oa).mpr ⟨ov, hoa⟩, ov, hov, hoa⟩)
  exact mem_or_eq hlv hoa hCmp
end Structure.IsWellOrderType
namespace ZF
/--
序数经模型内部单射传到目标集合的值域后，得到目标子集上的集合编码良序，且其规范
序型仍是原序数。
-/
theoremₛ exists_wellOrderRealization_of_ordinalInjection
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {α source function : ℳ.Domain} (hα : ℳ.IsOrdinal α)
    (hInjection : ℳ.IsSetInjectionFromTo 𝕀 function α source) :
    ∃ carrier relation,
      ℳ.MemberSubset carrier source ∧
        ℳ.IsSetRelationOn 𝕀 relation carrier ∧
          ℳ.IsSetCodedWellOrder 𝕀 relation carrier ∧
            ℳ.IsWellOrderType 𝕀 relation carrier α := by
  obtain_dep ⟨carrier, hCR⟩ := exists_range_of_setFunction hZF 𝕀 hInjection.1.1 hInjection.1.2.1
  have hCSub : ℳ.MemberSubset carrier source := fun o ho =>
    let ⟨_, hp⟩ := (hCR o).mp ho; hInjection.1.output_mem_of_pairMember hp
  have hBij : ℳ.IsSetBijectionFromTo 𝕀 function α carrier :=
    ⟨⟨⟨hInjection.1.1, hInjection.1.2.1, fun i hi =>
        let ⟨o, _, hp⟩ := hInjection.1.2.2 i hi; ⟨o, (hCR o).mpr ⟨i, hp⟩, hp⟩⟩, hInjection.2⟩,
     fun o ho => let ⟨i, hp⟩ := (hCR o).mp ho; ⟨i, hInjection.1.input_mem_of_pairMember hp, hp⟩⟩
  obtain_dep ⟨inv, hInv, _⟩ := exists_inverseBijectionWithPairs hZF 𝕀 hBij
  let η := env1 ℳ inv
  obtain_dep ⟨rel, hRelOn, hRelP⟩ :=
    exists_setRelationOn_of_denote hZF 𝕀 (Definitional.Project.BinarySchema.transportedOrdinalMembership 𝒞) η carrier
  have hRel a b : ℳ.PairMember 𝕀 a b rel ↔ ℳ.mem a carrier ∧ ℳ.mem b carrier ∧
      ∃ oa ob, ℳ.PairMember 𝕀 a oa inv ∧ ℳ.PairMember 𝕀 b ob inv ∧ ℳ.mem oa ob :=
    (hRelP a b).trans (and_congr_right fun _ => and_congr_right fun _ =>
      Definitional.Project.Formula.denote_transportedOrdinalMembership_iff 𝕀 η a b)
  have same_of_eq {a b o} (ha : ℳ.PairMember 𝕀 a o inv) (hb : ℳ.PairMember 𝕀 b o inv) :
      ℳ.SameMembers a b := fun _ => by simp [hInv.1.2 a b o ha hb]
  have hOrder : ℳ.IsSetCodedWellOrder 𝕀 rel carrier := by
    refine ⟨⟨hRelOn.1, ⟨⟨fun v _ hv => ?_, fun a ha b hb c hc hab hbc => ?_⟩, fun a ha b hb => ?_⟩⟩,
      fun subset hSub ⟨sel, hSel⟩ => ?_⟩
    · obtain_dep ⟨_, _, oa, ob, ha, hb, hm⟩ := (hRel v v).mp hv
      obtain_dep rfl := hInv.1.1.1.2 v oa ob ha hb
      exact hα.wellOrder.linear.irrefl oa (hInv.1.1.output_mem_of_pairMember ha) hm
    · obtain_dep ⟨_, _, oa, ob1, ha1, hb1, hm1⟩ := (hRel a b).mp hab
      obtain_dep ⟨_, _, ob2, oc, hb2, hc1, hm2⟩ := (hRel b c).mp hbc
      obtain_dep rfl := hInv.1.1.1.2 b ob1 ob2 hb1 hb2
      exact (hRel a c).mpr ⟨ha, hc, oa, oc, ha1, hc1, hα.wellOrder.linear.trans
        oa (hInv.1.1.output_mem_of_pairMember ha1) ob1 (hInv.1.1.output_mem_of_pairMember hb1)
        oc (hInv.1.1.output_mem_of_pairMember hc1) hm1 hm2⟩
    · obtain_dep ⟨oa, hoa, ha1⟩ := hInv.1.1.2.2 a ha
      obtain_dep ⟨ob, hob, hb1⟩ := hInv.1.1.2.2 b hb
      rcases hα.compare_eq_l hZF.1 hoa hob with rfl | hlt | hgt
      · exact .inl (same_of_eq ha1 hb1)
      · exact .inr (.inl ((hRel a b).mpr ⟨ha, hb, oa, ob, ha1, hb1, hlt⟩))
      · exact .inr (.inr ((hRel b a).mpr ⟨hb, ha, ob, oa, hb1, ha1, hgt⟩))
    · obtain_dep ⟨rest, hRest⟩ := exists_restriction hZF 𝕀 inv subset
      have hRF := hRest.isSetFunctionFromTo hInv.1.1 hSub
      obtain_dep ⟨img, hImgR⟩ := exists_range_of_setFunction hZF 𝕀 hRF.1 hRF.2.1
      obtain_dep ⟨so, _, hsp⟩ := hRF.2.2 sel hSel
      obtain_dep ⟨lo, hlo, hLeast⟩ := hα.least_eq_l hZF.1
        (fun o ho => let ⟨_, hp⟩ := (hImgR o).mp ho; hRF.output_mem_of_pairMember hp)
        ⟨so, (hImgR so).mpr ⟨sel, hsp⟩⟩
      obtain_dep ⟨l, hlR⟩ := (hImgR lo).mp hlo
      have hl : ℳ.PairMember 𝕀 l lo inv := ((hRest.2 l lo).mp hlR).2
      refine ⟨l, hRF.input_mem_of_pairMember hlR, fun o ho => ?_⟩
      obtain_dep ⟨oo, _, hoR⟩ := hRF.2.2 o ho
      have hoo : ℳ.PairMember 𝕀 o oo inv := ((hRest.2 o oo).mp hoR).2
      rcases hLeast oo ((hImgR oo).mpr ⟨o, hoR⟩) with rfl | hlt
      · exact .inl (same_of_eq hl hoo)
      · exact .inr ((hRel l o).mpr ⟨hSub l (hRF.input_mem_of_pairMember hlR), hSub o ho, lo, oo, hl, hoo, hlt⟩)
  have hInvRange : ℳ.IsRangeOf 𝕀 α inv := fun o =>
    ⟨fun ho => let ⟨i, _, hp⟩ := hInv.2 o ho; ⟨i, hp⟩, fun ⟨_, hp⟩ => hInv.1.1.output_mem_of_pairMember hp⟩
  have hCollapse : ℳ.IsWellOrderCollapseFunction 𝕀 inv rel carrier carrier := by
    refine ⟨hInv.1.1.1, hInv.1.1.2.1, Structure.IsRelationInitialSegment.refl 𝕀 rel carrier,
      fun c hc v hcv m => ⟨fun hm => ?_, fun ⟨p, _, hpc, hpv⟩ => ?_⟩⟩
    · obtain_dep ⟨p, hp, hpv⟩ := hInv.2 m (hα.transitive v (hInv.1.1.output_mem_of_pairMember hcv) m hm)
      exact ⟨p, hp, (hRel p c).mpr ⟨hp, hc, m, v, hpv, hcv, hm⟩, hpv⟩
    · obtain_dep ⟨_, _, oa, ob, ha, hb, hm⟩ := (hRel p c).mp hpc
      exact (hInv.1.1.1.2 p oa m ha hpv) ▸ (hInv.1.1.1.2 c ob v hb hcv) ▸ hm
  exact ⟨carrier, rel, hCSub, hRelOn, hOrder, inv, hCollapse, hInvRange⟩
end ZF
end SetTheory
end YesMetaZFC
