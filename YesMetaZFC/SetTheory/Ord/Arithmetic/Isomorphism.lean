import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
/-!
# 序数算术的序同构表示
本文件形式化序数加法与乘法的外延序型解释。严格序同构显式给出正反映射及关系等价；
加法源端使用不交并，乘法源端使用第二坐标优先的右字典序积。
-/
namespace YesMetaZFC
namespace SetTheory
universe u v
set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 两个严格关系之间的显式序同构。 -/
structure StrictOrderIsomorphism
    {Source : Type u} {Target : Type v} (sourceRelation : Source → Source → Prop) (targetRelation : Target → Target → Prop) where
  toFun : Source → Target
  invFun : Target → Source
  left_inv : ∀ source, invFun (toFun source) = source
  right_inv : ∀ target, toFun (invFun target) = target
  map_rel_iff :
    ∀ first second,
      sourceRelation first second ↔
        targetRelation (toFun first) (toFun second)
namespace Structure
/-- 序数的成员所成的载体类型。 -/
noncomputable abbrev OrdinalSegment (ℳ : Structure.{u}) (α : ℳ.Domain) :=
  { value : ℳ.Domain // ℳ.mem value α }
/-- 序数成员类型上的严格隶属序。 -/
noncomputable def OrdinalMembershipRelation (ℳ : Structure.{u})
    {α : ℳ.Domain} (first second : ℳ.OrdinalSegment α) : Prop :=
  ℳ.mem first.1 second.1
/-- 两个序数成员序的不交序和关系。 -/
noncomputable def OrdinalSumRelation (ℳ : Structure.{u}) (left right : ℳ.Domain) (first second :
      Sum (ℳ.OrdinalSegment left) (ℳ.OrdinalSegment right)) : Prop :=
  match first, second with
  | .inl first, .inl second => ℳ.mem first.1 second.1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr first, .inr second => ℳ.mem first.1 second.1
/-- 两个序数成员序的第二坐标优先右字典序。 -/
noncomputable def OrdinalRightLexicographicRelation (ℳ : Structure.{u}) (left right : ℳ.Domain) (first second :
      ℳ.OrdinalSegment left × ℳ.OrdinalSegment right) : Prop :=
  ℳ.mem first.2.1 second.2.1 ∨ (first.2.1 = second.2.1 ∧
      ℳ.mem first.1.1 second.1.1)
end Structure
namespace ZF
/-- 由双射单调映射直接构造显式严格序同构。 -/
private noncomputable def strictOrderIsomorphism_of_bij
    {Source : Type u} {Target : Type v}
    {sourceRelation : Source → Source → Prop} {targetRelation : Target → Target → Prop}
    (forward : Source → Target)
    (hSurj : ∀ target, ∃ source, forward source = target)
    (hInj : ∀ first second, forward first = forward second → first = second)
    (hRel : ∀ first second,
      sourceRelation first second ↔ targetRelation (forward first) (forward second)) :
    StrictOrderIsomorphism sourceRelation targetRelation where
  toFun := forward
  invFun := fun target => Classical.choose (hSurj target)
  left_inv := fun source => hInj _ _ (Classical.choose_spec (hSurj (forward source)))
  right_inv := fun target => Classical.choose_spec (hSurj target)
  map_rel_iff := hRel
/-- `left + right` 与 `left`、`right` 的不交序和严格序同构。 -/
noncomputable def ordinalAddition_strictOrderIsomorphism
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left right : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (hRight : ℳ.IsOrdinal right) (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    StrictOrderIsomorphism (ℳ.OrdinalSumRelation left right) (ℳ.OrdinalMembershipRelation (α := sum)) := by
  let tailExistence := fun index : ℳ.OrdinalSegment right =>
    ordinalAddition_existsUnique hZF 𝕀 left (hRight.mem index.2)
  let tailValue := fun index => Classical.choose (tailExistence index)
  have hTailValue index := (Classical.choose_spec (tailExistence index)).1
  let forward : Sum (ℳ.OrdinalSegment left) (ℳ.OrdinalSegment right) → ℳ.OrdinalSegment sum
    | .inl member => ⟨member.1, by balance [Iff.mpr, ordinalAddition_mem_iff, Or.inl member.2]⟩
    | .inr index => ⟨tailValue index, (ordinalAddition_mem_iff hZF 𝕀 hRight hSum).mpr
        (Or.inr ⟨index.1, index.2, hTailValue index⟩)⟩
  have hCross {a : ℳ.OrdinalSegment left} {b : ℳ.OrdinalSegment right}
      (hEq : a.1 = tailValue b) : False := by
    have hSelf : ℳ.mem (tailValue b) (tailValue b) := by
      simpa [hEq] using ordinalAddition_left_member_mem_value hZF 𝕀 hLeft (hRight.mem b.2) a.2 (hTailValue b)
    exact (ordinalAddition_isOrdinal hZF 𝕀 hLeft (hRight.mem b.2) (hTailValue b)).wellOrder.linear.irrefl
      (tailValue b) hSelf hSelf
  refine strictOrderIsomorphism_of_bij forward ?_ ?_ ?_
  · intro target
    rcases (ordinalAddition_mem_iff hZF 𝕀 hRight hSum).mp target.2 with
      hTargetLeft | ⟨index, hIndex, hIndexValue⟩
    · exact ⟨.inl ⟨target.1, hTargetLeft⟩, Subtype.ext rfl⟩
    · let sourceIndex : ℳ.OrdinalSegment right := ⟨index, hIndex⟩
      exact ⟨.inr sourceIndex, Subtype.ext
        ((Classical.choose_spec (tailExistence sourceIndex)).2 target.1 hIndexValue).symm⟩
  · intro first second hEqual
    rcases first with first | first <;> rcases second with second | second
    · exact congrArg Sum.inl (Subtype.ext (by simpa [forward] using congrArg Subtype.val hEqual))
    · exact False.elim (hCross (by simpa [forward] using congrArg Subtype.val hEqual))
    · exact False.elim (hCross (by simpa [forward] using (congrArg Subtype.val hEqual).symm))
    · have hValueEq : tailValue first = tailValue second := by
        simpa [forward] using congrArg Subtype.val hEqual
      have hSecondAtFirst : ℳ.IsOrdinalAddition 𝕀 (tailValue first) left second.1 := by
        simpa [hValueEq] using hTailValue second
      exact congrArg Sum.inr (Subtype.ext (by
        balance [ordinalAddition_right_injective, hRight.mem, first.2, second.2, hTailValue]))
  · intro first second
    rcases first with first | first <;> rcases second with second | second
    · rfl
    · have hMem : ℳ.mem first.1 (tailValue second) := by
        balance [ordinalAddition_left_member_mem_value, hRight.mem, second.2, hTailValue, first.2]
      exact (iff_true_intro hMem).symm
    · have hNot : ¬ ℳ.mem (tailValue first) second.1 := by
        balance [ordinalAddition_value_not_mem_left_member, hRight.mem, first.2, hTailValue, second.2]
      exact (iff_false_intro hNot).symm
    · exact (ordinalAddition_values_mem_iff hZF 𝕀 hLeft (hRight.mem first.2) (hRight.mem second.2)
        (hTailValue first) (hTailValue second)).symm
/-- `left · right` 与 `left × right` 的右字典序严格序同构。 -/
noncomputable def ordinalMultiplication_strictOrderIsomorphism
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {product left right : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (hRight : ℳ.IsOrdinal right) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    StrictOrderIsomorphism (ℳ.OrdinalRightLexicographicRelation left right) (ℳ.OrdinalMembershipRelation (α := product)) := by
  classical
  by_cases hLeftEmpty : ∀ member, ¬ ℳ.mem member left
  · have hProductEmpty := ordinalMultiplication_empty_left hZF 𝕀 hLeftEmpty right hRight product hProduct
    let sourceFalse : ℳ.OrdinalSegment left × ℳ.OrdinalSegment right → False := fun s => hLeftEmpty s.1.1 s.1.2
    let targetFalse : ℳ.OrdinalSegment product → False := fun t => hProductEmpty t.1 t.2
    exact
      { toFun := fun s => False.elim (sourceFalse s)
        invFun := fun t => False.elim (targetFalse t)
        left_inv := fun s => False.elim (sourceFalse s)
        right_inv := fun t => False.elim (targetFalse t)
        map_rel_iff := fun a _ => False.elim (sourceFalse a) }
  · have hLeftNonempty : ∃ member, ℳ.mem member left := Classical.not_forall_not.mp hLeftEmpty
    let blockExistence := fun index : ℳ.OrdinalSegment right =>
      ordinalMultiplication_existsUnique hZF 𝕀 left (hRight.mem index.2)
    let blockValue := fun index => Classical.choose (blockExistence index)
    have hBlockValue index := (Classical.choose_spec (blockExistence index)).1
    let pointExistence := fun point : ℳ.OrdinalSegment left × ℳ.OrdinalSegment right =>
      ordinalAddition_existsUnique hZF 𝕀 (blockValue point.2) (hLeft.mem point.1.2)
    let pointValue := fun point => Classical.choose (pointExistence point)
    have hPointValue point := (Classical.choose_spec (pointExistence point)).1
    let forward : ℳ.OrdinalSegment left × ℳ.OrdinalSegment right → ℳ.OrdinalSegment product :=
      fun point => ⟨pointValue point, (ordinalMultiplication_mem_iff hZF 𝕀 hLeft hRight hProduct).mpr
        ⟨point.2.1, point.2.2, blockValue point.2, hBlockValue point.2, point.1.1, point.1.2, hPointValue point⟩⟩
    refine strictOrderIsomorphism_of_bij forward ?_ ?_ ?_
    · intro target
      obtain_dep ⟨index, hIndex, block, hBlock, remainder, hRemainder, hTargetValue⟩ :=
        (ordinalMultiplication_mem_iff hZF 𝕀 hLeft hRight hProduct).mp target.2
      let source : ℳ.OrdinalSegment left × ℳ.OrdinalSegment right := (⟨remainder, hRemainder⟩, ⟨index, hIndex⟩)
      have hBlockEq := (Classical.choose_spec (blockExistence source.2)).2 block hBlock
      have hTargetAtSelected : ℳ.IsOrdinalAddition 𝕀 target.1 (blockValue source.2) source.1.1 := by
        simpa [source, hBlockEq] using hTargetValue
      exact ⟨source, Subtype.ext
        ((Classical.choose_spec (pointExistence source)).2 target.1 hTargetAtSelected).symm⟩
    · intro first second hEqual
      have hValueEq : pointValue first = pointValue second := by
        simpa [forward] using congrArg Subtype.val hEqual
      have hSecondAtFirst : ℳ.IsOrdinalAddition 𝕀 (pointValue first) (blockValue second.2) second.1.1 := by
        simpa [hValueEq] using hPointValue second
      have hCoords := ordinalMultiplication_block_coordinates_unique hZF 𝕀 hLeft hLeftNonempty
        (hRight.mem first.2.2) (hRight.mem second.2.2) (hBlockValue first.2) (hBlockValue second.2)
        first.1.2 second.1.2 (hPointValue first) hSecondAtFirst
      exact Prod.ext (Subtype.ext hCoords.2) (Subtype.ext hCoords.1)
    · intro first second
      exact (ordinalMultiplication_block_values_mem_iff hZF 𝕀 hLeft hLeftNonempty
        (hRight.mem first.2.2) (hRight.mem second.2.2) (hBlockValue first.2) (hBlockValue second.2)
        first.1.2 second.1.2 (hPointValue first) (hPointValue second)).symm
end ZF
end SetTheory
end YesMetaZFC
