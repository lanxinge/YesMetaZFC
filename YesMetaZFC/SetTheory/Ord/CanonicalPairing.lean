import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Tactic.Witness.Standard
/-!
# 序数对的典范次序
本层形式化基数论中使用的典范序数对次序：先比较两个坐标的最大值，最大值相同时
依次比较第一、第二坐标。关系本身由对象语言 schema 定义，并可在任意序数方块的
模型内部笛卡尔积上集合化。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `maximum` 是两个可比较对象按隶属次序取得的最大者；相等时固定选择左侧。 -/
noncomputable def IsOrdinalMaximum {ℳ : Structure.{u}} (left right maximum : ℳ.Domain) : Prop := (maximum = left ∧ (right = left ∨ ℳ.mem right left)) ∨
    (maximum = right ∧ ℳ.mem left right)
/-- 两个有序数坐标编码之间的典范次序。 -/
noncomputable def CanonicalOrdinalPairLess {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (first second : ℳ.Domain) : Prop :=
  ∃ firstLeft firstRight secondLeft secondRight firstMaximum secondMaximum,
    𝕀.Codes first firstLeft firstRight ∧
      𝕀.Codes second secondLeft secondRight ∧
        ℳ.IsOrdinalMaximum firstLeft firstRight firstMaximum ∧
          ℳ.IsOrdinalMaximum secondLeft secondRight secondMaximum ∧ (ℳ.mem firstMaximum secondMaximum ∨ (firstMaximum = secondMaximum ∧
                (ℳ.mem firstLeft secondLeft ∨ (firstLeft = secondLeft ∧
                    ℳ.mem firstRight secondRight))))
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- 两个序数中的较大者，相等时固定选择左侧。 -/
noncomputable def isOrdinalMaximum {depth : Nat} (left right maximum : Term depth) : Formula 1 depth :=
  .disj (.conj (extensionalEq maximum left) (.disj (extensionalEq right left) (.mem right left))) (.conj (extensionalEq maximum right) (.mem left right))
derive_free_closed isOrdinalMaximum
/-- 文献中的序数对典范次序。 -/
noncomputable def canonicalOrdinalPairLess (𝒞 : OrderedPairConvention) {depth : Nat} (first second : Term depth) : Formula 1 depth :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code first.weaken.weaken.weaken.weaken.weaken.weaken (.bound 5) (.bound 4)) <|
    .conj (𝒞.code second.weaken.weaken.weaken.weaken.weaken.weaken (.bound 3) (.bound 2)) <|
    .conj (isOrdinalMaximum (.bound 5) (.bound 4) (.bound 1)) <|
    .conj (isOrdinalMaximum (.bound 3) (.bound 2) (.bound 0)) <|
      .disj (.mem (.bound 1) (.bound 0)) (.conj (extensionalEq (.bound 1) (.bound 0)) <|
          .disj (.mem (.bound 5) (.bound 3)) (.conj (extensionalEq (.bound 5) (.bound 3)) (.mem (.bound 4) (.bound 2))))
derive_free_closed canonicalOrdinalPairLess
end Formula
namespace BinarySchema
/-- 无参数的序数对典范次序 schema。 -/
noncomputable def canonicalOrdinalPairLess (𝒞 : OrderedPairConvention) : BinarySchema 0 where
  code := closedₛ Formula.canonicalOrdinalPairLess 𝒞 (.bound 1) (.bound 0)
/-- 从有序对编码取第一坐标。 -/
noncomputable def orderedPairFirst (𝒞 : OrderedPairConvention) : BinarySchema 0 where
  code := closedₛ .existsE <| 𝒞.code (.bound 2) (.bound 1) (.bound 0)
/-- 从有序对编码取第二坐标。 -/
noncomputable def orderedPairSecond (𝒞 : OrderedPairConvention) : BinarySchema 0 where
  code := closedₛ .existsE <| 𝒞.code (.bound 2) (.bound 0) (.bound 1)
/-- 从有序数坐标编码取规范最大坐标。 -/
noncomputable def ordinalPairMaximum (𝒞 : OrderedPairConvention) : BinarySchema 0 where
  code := closedₛ .existsE <| .existsE <| .conj (𝒞.code (.bound 3) (.bound 1) (.bound 0)) (Formula.isOrdinalMaximum (.bound 1) (.bound 0) (.bound 2))
end BinarySchema
namespace UnarySchema
/-- 候选有序对的规范最大坐标等于给定参数。 -/
noncomputable def hasOrdinalPairMaximum (𝒞 : OrderedPairConvention) : UnarySchema 1 where
  code := closedₛ .existsE <| .existsE <| .conj (𝒞.code (.bound 2) (.bound 1) (.bound 0)) (Formula.isOrdinalMaximum (.bound 1) (.bound 0) (.bound 3))
/-- 候选有序对的第一坐标等于给定参数。 -/
noncomputable def hasOrderedPairFirst (𝒞 : OrderedPairConvention) : UnarySchema 1 where
  code := closedₛ .existsE <| 𝒞.code (.bound 1) (.bound 2) (.bound 0)
end UnarySchema
namespace Formula
/-- 序数最大值公式的模型语义。 -/
theoremₛ satisfies_isOrdinalMaximum_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (left right maximum : Term depth) :
    satisfies env (isOrdinalMaximum left right maximum) ↔
      ℳ.IsOrdinalMaximum (left.eval env) (right.eval env) (maximum.eval env) := by
  simp only [isOrdinalMaximum, Structure.IsOrdinalMaximum,
    satisfies_disj_iff, satisfies_conj_iff,
    satisfies_extensionalEq_iff_eq hExt, satisfies_mem_iff]
/-- 典范序数对 schema 精确解释为纸面关系。 -/
theoremₛ denote_canonicalOrdinalPairLess_iff
    .. {𝒞} (𝕀 : 𝒞.Interpretation ℳ) (hExt) (env : Env ℳ 0) (first second : ℳ.Domain) :
    (BinarySchema.canonicalOrdinalPairLess 𝒞).denote env first second ↔
      ℳ.CanonicalOrdinalPairLess 𝕀 first second := by
  simp only [BinarySchema.canonicalOrdinalPairLess,
    schema_eval, canonicalOrdinalPairLess,
    Structure.CanonicalOrdinalPairLess,
    satisfies_exists_iff, satisfies_conj_iff, satisfies_disj_iff,
    𝕀.satisfies_code_iff,
    satisfies_isOrdinalMaximum_iff hExt,
    satisfies_extensionalEq_iff_eq hExt, satisfies_mem_iff,
    Definitional.Term.eval_weaken]
  rfl
/-- 第一坐标投影 schema 的模型语义。 -/
theoremₛ denote_orderedPairFirst_iff
    {ℳ} {𝒞} (𝕀 env) (pair first : ℳ.Domain) :
    (BinarySchema.orderedPairFirst 𝒞).denote env pair first ↔
      ∃ second, 𝕀.Codes pair first second := by
  simp only [BinarySchema.orderedPairFirst, schema_eval,
    satisfies_exists_iff, 𝕀.satisfies_code_iff]
  rfl
/-- 第二坐标投影 schema 的模型语义。 -/
theoremₛ denote_orderedPairSecond_iff
    {ℳ} {𝒞} (𝕀 env pair second) :
    (BinarySchema.orderedPairSecond 𝒞).denote env pair second ↔
      ∃ first, 𝕀.Codes pair first second := by
  simp only [BinarySchema.orderedPairSecond, schema_eval,
    satisfies_exists_iff, 𝕀.satisfies_code_iff]
  rfl
/-- 最大坐标投影 schema 的模型语义。 -/
theoremₛ denote_ordinalPairMaximum_iff
    {ℳ} {𝒞} (𝕀 hExt env) (pair maximum : ℳ.Domain) :
    (BinarySchema.ordinalPairMaximum 𝒞).denote env pair maximum ↔
      ∃ left right,
        𝕀.Codes pair left right ∧
          ℳ.IsOrdinalMaximum left right maximum := by
  simp only [BinarySchema.ordinalPairMaximum, schema_eval,
    satisfies_exists_iff, satisfies_conj_iff,
    𝕀.satisfies_code_iff, satisfies_isOrdinalMaximum_iff hExt]
  rfl
/-- 最大坐标筛选 schema 的模型语义。 -/
theoremₛ satisfies_hasOrdinalPairMaximum_iff
    .. (𝕀 hExt) (env : Env ℳ 1) (pair) :
    (UnarySchema.hasOrdinalPairMaximum 𝒞).denote env pair ↔
      ∃ left right,
        𝕀.Codes pair left right ∧
          ℳ.IsOrdinalMaximum left right (env.bound 0) := by
  simp only [schema_read, UnarySchema.hasOrdinalPairMaximum,
    satisfies_exists_iff, satisfies_conj_iff,
    𝕀.satisfies_code_iff, satisfies_isOrdinalMaximum_iff hExt]
  rfl
/-- 第一坐标筛选 schema 的模型语义。 -/
theoremₛ satisfies_hasOrderedPairFirst_iff
    {ℳ} {𝒞} (𝕀 env pair) :
    (UnarySchema.hasOrderedPairFirst 𝒞).denote env pair ↔
      ∃ second, 𝕀.Codes pair (env.bound 0) second := by
  simp only [schema_read, UnarySchema.hasOrderedPairFirst,
    satisfies_exists_iff, 𝕀.satisfies_code_iff]
  rfl
end Formula
end Project
end Definitional

set_predicate_rule pairCodes := Definitional.Project.OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule ordinalMaximum := Definitional.Project.Formula.satisfies_isOrdinalMaximum_iff

private noncomputable abbrev env0 (ℳ : Structure.{u}) : Env ℳ 0 :=
  ⟨Fin.elim0, fun _ => Classical.choice ℳ.nonempty⟩
namespace Structure.IsOrdinalMaximum
/-- 两个序数成员总有规范最大值。 -/
theoremₛ exists_of_mem
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {α left right : ℳ.Domain} (hα : ℳ.IsOrdinal α) (hLeft : ℳ.mem left α) (hRight : ℳ.mem right α) :
    ∃ maximum, ℳ.IsOrdinalMaximum left right maximum := by
  rcases hα.compare_eq_l hExt hLeft hRight with
    hEq | hLeftRight | hRightLeft
  · exact ⟨left, Or.inl ⟨rfl, Or.inl hEq.symm⟩⟩
  · exact ⟨right, Or.inr ⟨rfl, hLeftRight⟩⟩
  · exact ⟨left, Or.inl ⟨rfl, Or.inr hRightLeft⟩⟩
/-- 最大值仍是同一序数载体的成员。 -/
theoremₛ mem
    .. {α left right maximum} (hMaximum : ℳ.IsOrdinalMaximum left right maximum) (hLeft hRight) :
    ℳ.mem maximum α := by
  rcases hMaximum with
    ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hLeft
  · exact hRight
/-- 第一坐标严格小于最大值，或就是最大值。 -/
theoremₛ left_mem_or_eq
    .. (hMaximum) :
    ℳ.mem left maximum ∨ left = maximum := by
  rcases hMaximum with
    ⟨hMaximumEq, _⟩ | ⟨hMaximumEq, hLeftRight⟩
  · exact Or.inr hMaximumEq.symm
  · exact Or.inl <| by simpa [hMaximumEq] using hLeftRight
/-- 第二坐标严格小于最大值，或就是最大值。 -/
theoremₛ right_mem_or_eq
    .. (hMaximum) :
    ℳ.mem right maximum ∨ right = maximum := by
  rcases hMaximum with
    ⟨hMaximumEq, hRightLeft⟩ | ⟨hMaximumEq, _⟩
  · rcases hRightLeft with hRightEq | hRightLeft
    · exact Or.inr <| hRightEq.trans hMaximumEq.symm
    · exact Or.inl <| by simpa [hMaximumEq] using hRightLeft
  · exact Or.inr hMaximumEq.symm
/-- 两个序数坐标的规范最大值唯一。 -/
theoremₛ eq
    ..
    {α left right first second} (hα hLeft hRight) (hFirst : ℳ.IsOrdinalMaximum left right first)
    (hSecond : ℳ.IsOrdinalMaximum left right second) :
    first = second := by
  rcases hFirst with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hSecond with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact h2.symm
  · rcases h1 with rfl | h1
    · exact h2.symm
    · exact (hα.wellOrder.linear.irrefl first hLeft (hα.wellOrder.linear.trans first hLeft right hRight first hLeft h3 h1)).elim
  · rcases h3 with rfl | h3
    · exact h2.symm
    · exact (hα.wellOrder.linear.irrefl left hLeft (hα.wellOrder.linear.trans left hLeft first hRight left hLeft h1 h3)).elim
  · exact h2.symm
end Structure.IsOrdinalMaximum
namespace ZF
/-- 典范序数对关系可在任意集合载体上集合化。 -/
theoremₛ exists_canonicalOrdinalPairRelation
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (carrier : ℳ.Domain) :
    ∃ relation,
      ℳ.IsSetRelationOn 𝕀 relation carrier ∧
        ∀ first second,
          ℳ.PairMember 𝕀 first second relation ↔
            ℳ.mem first carrier ∧
              ℳ.mem second carrier ∧
                ℳ.CanonicalOrdinalPairLess 𝕀 first second := by
  have read := Definitional.Project.Formula.denote_canonicalOrdinalPairLess_iff 𝕀 hZF.1 (env0 ℳ)
  letₛ R := ⟪x, y ∈ carrier | read(x, y)⟫ using 𝕀 with rel, edge
  exact ⟨R, rel, edge⟩
end ZF
namespace Structure
/-- 一个关系集合在给定序数方块上精确实现典范序数对次序。 -/
noncomputable def IsCanonicalOrdinalPairOrder {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (relation carrier α : ℳ.Domain) : Prop :=
  ℳ.IsCartesianProduct 𝕀 carrier α α ∧
    ℳ.IsSetRelationOn 𝕀 relation carrier ∧
      ∀ first second,
        ℳ.PairMember 𝕀 first second relation ↔
          ℳ.mem first carrier ∧
            ℳ.mem second carrier ∧
              ℳ.CanonicalOrdinalPairLess 𝕀 first second
end Structure
namespace Structure.IsCanonicalOrdinalPairOrder
/-- 固定两端编码后，典范关系只剩坐标最大值上的三重字典序比较。 -/
private theoremₛ pairMember_iff
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {relation carrier α first second
      firstLeft firstRight secondLeft secondRight : ℳ.Domain} (hOrder : ℳ.IsCanonicalOrdinalPairOrder 𝕀 relation carrier α)
    (hFirstCode : 𝕀.Codes first firstLeft firstRight) (hSecondCode : 𝕀.Codes second secondLeft secondRight) (hFirst : ℳ.mem first carrier)
    (hSecond : ℳ.mem second carrier) :
    ℳ.PairMember 𝕀 first second relation ↔
      ∃ firstMaximum secondMaximum,
        ℳ.IsOrdinalMaximum firstLeft firstRight firstMaximum ∧
          ℳ.IsOrdinalMaximum secondLeft secondRight secondMaximum ∧ (ℳ.mem firstMaximum secondMaximum ∨ (firstMaximum = secondMaximum ∧
                (ℳ.mem firstLeft secondLeft ∨ (firstLeft = secondLeft ∧
                    ℳ.mem firstRight secondRight)))) := by
  rw [hOrder.2.2 first second]
  refine ⟨fun ⟨_, _, fl', fr', sl', sr', fm, sm, hfc', hsc', hfm, hsm, hlt⟩ => ?_,
    fun ⟨fm, sm, hfm, hsm, hlt⟩ => ⟨hFirst, hSecond, firstLeft, firstRight, secondLeft, secondRight,
      fm, sm, hFirstCode, hSecondCode, hfm, hsm, hlt⟩⟩
  obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hFirstCode hfc'
  obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hSecondCode hsc'
  exact ⟨fm, sm, hfm, hsm, hlt⟩
/-- 典范序数对关系在序数方块上是严格线序。 -/
theoremₛ isSetCodedLinearOrder
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {relation carrier α : ℳ.Domain} (hα : ℳ.IsOrdinal α) (hOrder) :
    ℳ.IsSetCodedLinearOrder 𝕀 relation carrier := by
  have coord {p} (hp : ℳ.mem p carrier) : ∃ l, ℳ.mem l α ∧ ∃ r, ℳ.mem r α ∧ 𝕀.Codes p l r := (hOrder.1 p).mp hp
  refine ⟨hOrder.2.1.1, ⟨⟨fun p hp hSelf => ?_, fun a ha b hb c hc hab hbc => ?_⟩, fun a ha b hb => ?_⟩⟩
  · obtain_dep ⟨l, hl, r, hr, hC⟩ := coord hp
    obtain_dep ⟨m₁, m₂, hm₁, hm₂, hlt⟩ := (pairMember_iff hOrder hC hC hp hp).mp hSelf
    obtain_dep rfl := hm₁.eq hα hl hr hm₂
    rcases hlt with h | ⟨_, h | ⟨_, h⟩⟩
    · exact hα.wellOrder.linear.irrefl m₁ (hm₁.mem hl hr) h
    · exact hα.wellOrder.linear.irrefl l hl h
    · exact hα.wellOrder.linear.irrefl r hr h
  · obtain_dep ⟨al, hal, ar, har, haC⟩ := coord ha
    obtain_dep ⟨bl, hbl, br, hbr, hbC⟩ := coord hb
    obtain_dep ⟨cl, hcl, cr, hcr, hcC⟩ := coord hc
    obtain_dep ⟨am, bm₁, ham, hbm₁, h₁⟩ := (pairMember_iff hOrder haC hbC ha hb).mp hab
    obtain_dep ⟨bm₂, cm, hbm₂, hcm, h₂⟩ := (pairMember_iff hOrder hbC hcC hb hc).mp hbc
    obtain_dep rfl := hbm₁.eq hα hbl hbr hbm₂
    refine (pairMember_iff hOrder haC hcC ha hc).mpr ⟨am, cm, ham, hcm, ?_⟩
    rcases h₁ with h₁ | ⟨rfl, h₁⟩
    · rcases h₂ with h₂ | ⟨rfl, _⟩
      · exact .inl (hα.wellOrder.linear.trans am (ham.mem hal har) bm₁ (hbm₁.mem hbl hbr) cm (hcm.mem hcl hcr) h₁ h₂)
      · exact .inl h₁
    · rcases h₂ with h₂ | ⟨rfl, h₂⟩
      · exact .inl h₂
      · refine .inr ⟨rfl, ?_⟩
        rcases h₁ with h₁ | ⟨rfl, h₁⟩
        · rcases h₂ with h₂ | ⟨rfl, _⟩
          · exact .inl (hα.wellOrder.linear.trans al hal bl hbl cl hcl h₁ h₂)
          · exact .inl h₁
        · rcases h₂ with h₂ | ⟨rfl, h₂⟩
          · exact .inl h₂
          · exact .inr ⟨rfl, hα.wellOrder.linear.trans ar har br hbr cr hcr h₁ h₂⟩
  · obtain_dep ⟨al, hal, ar, har, haC⟩ := coord ha
    obtain_dep ⟨bl, hbl, br, hbr, hbC⟩ := coord hb
    obtain_dep ⟨am, ham⟩ := Structure.IsOrdinalMaximum.exists_of_mem hExt hα hal har
    obtain_dep ⟨bm, hbm⟩ := Structure.IsOrdinalMaximum.exists_of_mem hExt hα hbl hbr
    let mkLt {x y xm ym} (hx : ℳ.mem x carrier) (hy : ℳ.mem y carrier)
        {xl xr yl yr} (hxC : 𝕀.Codes x xl xr) (hyC : 𝕀.Codes y yl yr)
        (hxm : ℳ.IsOrdinalMaximum xl xr xm) (hym : ℳ.IsOrdinalMaximum yl yr ym)
        (h : ℳ.mem xm ym ∨ (xm = ym ∧ (ℳ.mem xl yl ∨ (xl = yl ∧ ℳ.mem xr yr)))) :
        ℳ.PairMember 𝕀 x y relation :=
      (pairMember_iff hOrder hxC hyC hx hy).mpr ⟨xm, ym, hxm, hym, h⟩
    rcases hα.compare_eq_l hExt (ham.mem hal har) (hbm.mem hbl hbr) with rfl | hm₁ | hm₂
    · rcases hα.compare_eq_l hExt hal hbl with rfl | hl₁ | hl₂
      · rcases hα.compare_eq_l hExt har hbr with rfl | hr₁ | hr₂
        · exact .inl (𝕀.unique haC hbC ▸ fun _ => Iff.rfl)
        · exact .inr (.inl (mkLt ha hb haC hbC ham hbm (.inr ⟨rfl, .inr ⟨rfl, hr₁⟩⟩)))
        · exact .inr (.inr (mkLt hb ha hbC haC hbm ham (.inr ⟨rfl, .inr ⟨rfl, hr₂⟩⟩)))
      · exact .inr (.inl (mkLt ha hb haC hbC ham hbm (.inr ⟨rfl, .inl hl₁⟩)))
      · exact .inr (.inr (mkLt hb ha hbC haC hbm ham (.inr ⟨rfl, .inl hl₂⟩)))
    · exact .inr (.inl (mkLt ha hb haC hbC ham hbm (.inl hm₁)))
    · exact .inr (.inr (mkLt hb ha hbC haC hbm ham (.inl hm₂)))
/-- 从给定非空载体经零元二元函数模式映射到序数后，存在取最小像值的原像。 -/
private theoremₛ least_image_of_binarySchema
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {α : ℳ.Domain} (hα : ℳ.IsOrdinal α)
    (schema : Definitional.Project.BinarySchema 0)
    {S : ℳ.Domain} (hNonempty : ∃ p, ℳ.mem p S)
    (hTotal : ∀ p, ℳ.mem p S → ∃ y, ℳ.mem y α ∧ schema.denote (env0 ℳ) p y)
    (hUnique : ∀ p, ℳ.mem p S → ∀ y₁ y₂,
      schema.denote (env0 ℳ) p y₁ → schema.denote (env0 ℳ) p y₂ → y₁ = y₂) :
    ∃ least, (∃ p, ℳ.mem p S ∧ schema.denote (env0 ℳ) p least) ∧
      ∀ p y, ℳ.mem p S → schema.denote (env0 ℳ) p y →
        least = y ∨ ℳ.mem least y := by
  obtain_dep ⟨imgs, hImgs⟩ := ZF.exists_functionalImageOn hZF schema (env0 ℳ) S
    (fun p hp => let ⟨y, _, hy⟩ := hTotal p hp; ⟨y, hy⟩) hUnique
  have hSub : ℳ.MemberSubset imgs α := fun y hy => by
    obtain_dep ⟨p, hp, hpy⟩ := (hImgs y).mp hy
    obtain_dep ⟨y', hy', hpy'⟩ := hTotal p hp
    exact hUnique p hp y y' hpy hpy' ▸ hy'
  obtain_dep ⟨p₀, hp₀⟩ := hNonempty
  obtain_dep ⟨y₀, _, hy₀⟩ := hTotal p₀ hp₀
  obtain_dep ⟨least, hLeastMem, hLeast⟩ := hα.least_eq_l hZF.1 hSub ⟨y₀, (hImgs y₀).mpr ⟨p₀, hp₀, hy₀⟩⟩
  exact ⟨least, (hImgs least).mp hLeastMem, fun p y hp hpy => hLeast y ((hImgs y).mpr ⟨p, hp, hpy⟩)⟩
/--
典范序数对关系在序数方块上是良序。
最小元按“最小最大坐标、最小第一坐标、最小第二坐标”三层模型内部选择得到。
-/
theoremₛ isSetCodedWellOrder
    .. (hZF : ℳ.Models SetTheory.ZF)
    {𝒞}
    {𝕀}
    {relation carrier α} (hα hOrder) :
    ℳ.IsSetCodedWellOrder 𝕀 relation carrier := by
  have coord {p} (hp : ℳ.mem p carrier) : ∃ l, ℳ.mem l α ∧ ∃ r, ℳ.mem r α ∧ 𝕀.Codes p l r := (hOrder.1 p).mp hp
  refine ⟨hOrder.isSetCodedLinearOrder hZF.1 hα, fun subset hSubset hSel => ?_⟩
  obtain_dep ⟨leastMax, ⟨p₀, hp₀, hpm₀⟩, hLeastMax⟩ :=
    least_image_of_binarySchema hZF hα (Definitional.Project.BinarySchema.ordinalPairMaximum 𝒞) hSel
      (fun p hp => by
        obtain_dep ⟨l, hl, r, hr, hC⟩ := coord (hSubset p hp)
        obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem hZF.1 hα hl hr
        exact ⟨m, hm.mem hl hr, (Definitional.Project.Formula.denote_ordinalPairMaximum_iff 𝕀 hZF.1 (env0 ℳ) p m).mpr ⟨l, r, hC, hm⟩⟩)
      (fun p hp m₁ m₂ h₁ h₂ => by
        rw [Definitional.Project.Formula.denote_ordinalPairMaximum_iff 𝕀 hZF.1] at h₁ h₂
        obtain_dep ⟨l₁, r₁, hc₁, hm₁⟩ := h₁
        obtain_dep ⟨l₂, r₂, hc₂, hm₂⟩ := h₂
        obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hc₁ hc₂
        obtain_dep ⟨l, hl, r, hr, hC⟩ := coord (hSubset p hp)
        obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hC hc₁
        exact hm₁.eq hα hl hr hm₂)
  letₛ maximumPairs := ⟪p ∈ subset | ∃ x y, pairCodes(p, x, y) ∧ ordinalMaximum(x, y, leastMax)⟫ using 𝕀 with hMP
  have hMPNe : ∃ p, ℳ.mem p maximumPairs :=
    ⟨p₀, (hMP p₀).mpr ⟨hp₀, (Definitional.Project.Formula.denote_ordinalPairMaximum_iff 𝕀 hZF.1 (env0 ℳ) p₀ leastMax).mp hpm₀⟩⟩
  obtain_dep ⟨leastFirst, ⟨p₁, hp₁, hpf₁⟩, hLeastFirst⟩ :=
    least_image_of_binarySchema hZF hα (Definitional.Project.BinarySchema.orderedPairFirst 𝒞) hMPNe
      (fun p hp => by
        obtain_dep ⟨hpS, l, r, hC, _⟩ := (hMP p).mp hp
        obtain_dep ⟨l', hl', _, _, hC'⟩ := coord (hSubset p hpS)
        exact ⟨l, (𝕀.injective hC hC').1 ▸ hl',
          (Definitional.Project.Formula.denote_orderedPairFirst_iff 𝕀 (env0 ℳ) p l).mpr ⟨r, hC⟩⟩)
      (fun p _ x₁ x₂ h₁ h₂ => by
        rw [Definitional.Project.Formula.denote_orderedPairFirst_iff 𝕀] at h₁ h₂
        obtain_dep ⟨_, hc₁⟩ := h₁
        obtain_dep ⟨_, hc₂⟩ := h₂
        exact (𝕀.injective hc₁ hc₂).1)
  letₛ firstPairs := ⟪p ∈ maximumPairs | ∃ y, pairCodes(p, leastFirst, y)⟫ using 𝕀 with hFP
  have hFPNe : ∃ p, ℳ.mem p firstPairs :=
    ⟨p₁, (hFP p₁).mpr ⟨hp₁, (Definitional.Project.Formula.denote_orderedPairFirst_iff 𝕀 (env0 ℳ) p₁ leastFirst).mp hpf₁⟩⟩
  obtain_dep ⟨leastSecond, ⟨cand, hcFP, hcs⟩, hLeastSecond⟩ :=
    least_image_of_binarySchema hZF hα (Definitional.Project.BinarySchema.orderedPairSecond 𝒞) hFPNe
      (fun p hp => by
        obtain_dep ⟨hpMP, r, hC⟩ := (hFP p).mp hp
        obtain_dep ⟨_, _, r', hr', hC'⟩ := coord (hSubset p ((hMP p).mp hpMP).1)
        exact ⟨r, (𝕀.injective hC hC').2 ▸ hr',
          (Definitional.Project.Formula.denote_orderedPairSecond_iff 𝕀 (env0 ℳ) p r).mpr ⟨leastFirst, hC⟩⟩)
      (fun p _ y₁ y₂ h₁ h₂ => by
        rw [Definitional.Project.Formula.denote_orderedPairSecond_iff 𝕀] at h₁ h₂
        obtain_dep ⟨_, hc₁⟩ := h₁
        obtain_dep ⟨_, hc₂⟩ := h₂
        exact (𝕀.injective hc₁ hc₂).2)
  obtain_dep ⟨hcMP, _, hcFC⟩ := (hFP cand).mp hcFP
  obtain_dep ⟨hcSub, cl, cr, hcMC, hcMax⟩ := (hMP cand).mp hcMP
  obtain_dep ⟨_, hcSC⟩ := (Definitional.Project.Formula.denote_orderedPairSecond_iff 𝕀 (env0 ℳ) cand leastSecond).mp hcs
  obtain_dep ⟨hFL, hFR⟩ := 𝕀.injective hcFC hcSC
  obtain_dep ⟨hML, hMR⟩ := 𝕀.injective hcMC hcSC
  have hcCode : 𝕀.Codes cand leastFirst leastSecond := hFR ▸ hcFC
  have hcMax' : ℳ.IsOrdinalMaximum leastFirst leastSecond leastMax := (hML.trans hFL.symm) ▸ hMR ▸ hcMax
  refine ⟨cand, hcSub, fun v hvS => ?_⟩
  obtain_dep ⟨vl, hvl, vr, hvr, hvC⟩ := coord (hSubset v hvS)
  obtain_dep ⟨vm, hvm⟩ := Structure.IsOrdinalMaximum.exists_of_mem hZF.1 hα hvl hvr
  rcases hLeastMax v vm hvS
      ((Definitional.Project.Formula.denote_ordinalPairMaximum_iff 𝕀 hZF.1 (env0 ℳ) v vm).mpr ⟨vl, vr, hvC, hvm⟩) with
    rfl | hmLt
  · have hvMP := (hMP v).mpr ⟨hvS, vl, vr, hvC, hvm⟩
    rcases hLeastFirst v vl hvMP
        ((Definitional.Project.Formula.denote_orderedPairFirst_iff 𝕀 (env0 ℳ) v vl).mpr ⟨vr, hvC⟩) with
      rfl | hlLt
    · have hvFP := (hFP v).mpr ⟨hvMP, vr, hvC⟩
      rcases hLeastSecond v vr hvFP
          ((Definitional.Project.Formula.denote_orderedPairSecond_iff 𝕀 (env0 ℳ) v vr).mpr ⟨leastFirst, hvC⟩) with
        rfl | hrLt
      · exact .inl (𝕀.unique hcCode hvC ▸ fun _ => Iff.rfl)
      · exact .inr ((pairMember_iff hOrder hcCode hvC (hSubset cand hcSub) (hSubset v hvS)).mpr
          ⟨leastMax, leastMax, hcMax', hvm, .inr ⟨rfl, .inr ⟨rfl, hrLt⟩⟩⟩)
    · exact .inr ((pairMember_iff hOrder hcCode hvC (hSubset cand hcSub) (hSubset v hvS)).mpr
        ⟨leastMax, leastMax, hcMax', hvm, .inr ⟨rfl, .inl hlLt⟩⟩)
  · exact .inr ((pairMember_iff hOrder hcCode hvC (hSubset cand hcSub) (hSubset v hvS)).mpr
      ⟨leastMax, vm, hcMax', hvm, .inl hmLt⟩)
/--
典范次序中一点的整个前段都落在其最大坐标后继的方块中。
-/
theoremₛ predecessorSet_boundedByMaximumSquare
    .. (hZF)
    {𝒞}
    {𝕀}
    {relation carrier α current predecessors} (hα hOrder)
    (hCurrent : ℳ.mem current carrier) (hPredecessors :
      ℳ.IsPredecessorSet 𝕀 predecessors relation carrier current) :
    ∃ left right maximum successor square,
      𝕀.Codes current left right ∧
        ℳ.mem left α ∧ ℳ.mem right α ∧
        ℳ.IsOrdinalMaximum left right maximum ∧
        ℳ.SuccessorOf successor maximum ∧
        ℳ.IsCartesianProduct 𝕀 square successor successor ∧
        ℳ.MemberSubset predecessors square := by
  obtain_dep ⟨left, hLeft, right, hRight, hCurrentCode⟩ := (hOrder.1 current).mp hCurrent
  obtain_dep ⟨maximum, hMaximum⟩ := Structure.IsOrdinalMaximum.exists_of_mem hZF.1 hα hLeft hRight
  have hMaxOrd := hα.mem (hMaximum.mem hLeft hRight)
  letₛ square := ⟪(succₛ(maximum) as successor) × successor⟫ using 𝕀
  refine_pack ⟨left, right, maximum, successor, square,
    hCurrentCode, hLeft, hRight, hMaximum, hsuccessor, hsquare, fun pred hPred => ?_⟩
  obtain_dep ⟨hPredC, hPredRel⟩ := (hPredecessors pred).mp hPred
  obtain_dep ⟨pl, _, pr, _, hPredCode⟩ := (hOrder.1 pred).mp hPredC
  obtain_dep ⟨pm, cm, hpm, hcm, hlt⟩ := (pairMember_iff hOrder hPredCode hCurrentCode hPredC hCurrent).mp hPredRel
  obtain_dep rfl := (hcm.eq hα hLeft hRight hMaximum).symm
  have hBelow : ℳ.mem pm maximum ∨ pm = maximum := hlt.elim .inl (fun ⟨h, _⟩ => .inr h)
  have mem_succ {c} (hc : ℳ.mem c pm ∨ c = pm) : ℳ.mem c successor := (hsuccessor c).mpr <| by
    rcases hBelow with hlt | rfl
    · exact .inl (hc.elim (fun h => hMaxOrd.transitive pm hlt c h) (fun h => h ▸ hlt))
    · exact hc.imp_right (fun h _ => by simp [h])
  exact (hsquare pred).mpr ⟨pl, mem_succ hpm.left_mem_or_eq, pr, mem_succ hpm.right_mem_or_eq, hPredCode⟩
end Structure.IsCanonicalOrdinalPairOrder
namespace ZF
/-- 任意序数方块都具有模型内部集合编码的典范严格线序。 -/
theoremₛ exists_canonicalOrdinalPairLinearOrder
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {α carrier : ℳ.Domain} (hα : ℳ.IsOrdinal α) (hCarrier : ℳ.IsCartesianProduct 𝕀 carrier α α) :
    ∃ relation,
      ℳ.IsCanonicalOrdinalPairOrder 𝕀 relation carrier α ∧
        ℳ.IsSetCodedLinearOrder 𝕀 relation carrier := by
  obtain_dep ⟨rel, hRelOn, hRel⟩ := exists_canonicalOrdinalPairRelation hZF 𝕀 carrier
  let hOrder : ℳ.IsCanonicalOrdinalPairOrder 𝕀 rel carrier α := ⟨hCarrier, hRelOn, hRel⟩
  exact ⟨rel, hOrder, hOrder.isSetCodedLinearOrder hZF.1 hα⟩
/-- 任意序数方块都具有模型内部集合编码的典范良序。 -/
theoremₛ exists_canonicalOrdinalPairWellOrder
    .. (hZF) (𝕀) (hα hCarrier) :
    ∃ relation,
      ℳ.IsCanonicalOrdinalPairOrder 𝕀 relation carrier α ∧
        ℳ.IsSetCodedWellOrder 𝕀 relation carrier := by
  obtain_dep ⟨rel, hRelOn, hRel⟩ := exists_canonicalOrdinalPairRelation hZF 𝕀 carrier
  let hOrder : ℳ.IsCanonicalOrdinalPairOrder 𝕀 rel carrier α := ⟨hCarrier, hRelOn, hRel⟩
  exact ⟨rel, hOrder, hOrder.isSetCodedWellOrder hZF hα⟩
end ZF
namespace Structure
/-- `ordinal` 是序数方块典范良序的规范序型。 -/
noncomputable def IsCanonicalOrdinalPairOrderType {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (ordinal α : ℳ.Domain) : Prop :=
  ∃ carrier relation,
    ℳ.IsCanonicalOrdinalPairOrder 𝕀 relation carrier α ∧
      ℳ.IsSetCodedWellOrder 𝕀 relation carrier ∧
        ℳ.IsWellOrderType 𝕀 relation carrier ordinal
end Structure
namespace Structure.IsWellOrderCollapseValue
/-- 某点的坍缩值与该点在原良序中的前驱集等势。 -/
theoremₛ predecessorSet_equinumerous
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {relation carrier current value : ℳ.Domain} (hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier) (hValue :
      ℳ.IsWellOrderCollapseValue 𝕀 relation carrier current value) :
    ∃ predecessors,
      ℳ.IsPredecessorSet 𝕀 predecessors relation carrier current ∧
        ℳ.Equinumerous 𝕀 predecessors value := by
  obtain_dep ⟨preds, fn, hPreds, hFn, hRange⟩ := hValue
  have hFnTo : ℳ.IsSetFunctionFromTo 𝕀 fn preds value := ⟨hFn.1, hFn.2.1, fun i hi =>
    let ⟨o, ho⟩ := (hFn.2.1 i).mp hi; ⟨o, (hRange o).mpr ⟨i, ho⟩, ho⟩⟩
  have hInj : ℳ.IsSetInjective 𝕀 fn := fun a b o ha hb => by
    have haD := (hFn.2.1 a).mpr ⟨o, ha⟩
    have hbD := (hFn.2.1 b).mpr ⟨o, hb⟩
    have no_lt {x y} (hxD : ℳ.mem x preds) (hyD : ℳ.mem y preds)
        (fx : ℳ.PairMember 𝕀 x o fn) (fy : ℳ.PairMember 𝕀 y o fn)
        (hxy : ℳ.PairMember 𝕀 x y relation) : False :=
      KP.mem_irrefl_d (ZF.modelsKP hZF) o ((hFn.2.2.2 y hyD o fy o).mpr ⟨x, hxD, hxy, fx⟩)
    rcases hOrder.compare (hFn.2.2.1.1 a haD) (hFn.2.2.1.1 b hbD) with hSame | hlt | hgt
    · exact hZF.1.eq_of_same_members a b hSame
    · exact (no_lt haD hbD ha hb hlt).elim
    · exact (no_lt hbD haD hb ha hgt).elim
  have hSurj : ℳ.IsSetSurjectiveOnto 𝕀 fn preds value := fun o ho =>
    let ⟨i, hi⟩ := (hRange o).mp ho; ⟨i, (hFn.2.1 i).mpr ⟨o, hi⟩, hi⟩
  exact ⟨preds, hPreds, fn, ⟨⟨hFnTo, hInj⟩, hSurj⟩⟩
end Structure.IsWellOrderCollapseValue
namespace ZF
/-- 每个序数方块的典范良序都有唯一规范序型。 -/
theoremₛ canonicalOrdinalPairOrderType_existsUnique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {α : ℳ.Domain} (hα : ℳ.IsOrdinal α) :
    ∃ ordinal,
      ℳ.IsCanonicalOrdinalPairOrderType 𝕀 ordinal α ∧
        ∀ other,
          ℳ.IsCanonicalOrdinalPairOrderType 𝕀 other α →
            other = ordinal := by
  letₛ carrier := ⟪α × α⟫ using 𝕀 with hCarrier
  obtain_dep ⟨rel, hOrder, hWO⟩ := exists_canonicalOrdinalPairWellOrder hZF 𝕀 hα hCarrier
  obtain_dep ⟨ord, hType, hU⟩ := wellOrderType_existsUnique hZF 𝕀 hWO
  refine ⟨ord, ⟨carrier, rel, hOrder, hWO, hType⟩, fun other ⟨oc, or, hoO, _, hoT⟩ => ?_⟩
  obtain_dep rfl := hZF.1.eq_of_spec_l hoO.1 hCarrier
  have hREq : or = rel := Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hoO.2.1.1 hOrder.2.1.1
    fun a b => (hoO.2.2 a b).trans (hOrder.2.2 a b).symm
  subst or
  exact hU other hoT
end ZF
namespace Structure.IsCanonicalOrdinalPairOrderType
/-- 典范方块序型是序数。 -/
theoremₛ isOrdinal
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {ordinal α : ℳ.Domain} (hType : ℳ.IsCanonicalOrdinalPairOrderType 𝕀 ordinal α) :
    ℳ.IsOrdinal ordinal :=
  let ⟨_, _, _, hWO, hT⟩ := hType; hT.isOrdinal hZF 𝕀 hWO
/-- 序数方块与其典范规范序型等势。 -/
theoremₛ equinumerous
    .. (hZF) (𝕀) (hType) :
    ∃ carrier,
      ℳ.IsCartesianProduct 𝕀 carrier α α ∧
        ℳ.Equinumerous 𝕀 carrier ordinal :=
  let ⟨c, _, hC, hWO, hT⟩ := hType; ⟨c, hC.1, hT.equinumerous hZF 𝕀 hWO⟩
/--
典范方块序型的每个成员都与某个前驱集等势，而此前驱集受当前点最大坐标的后继方块
控制。
-/
theoremₛ member_equinumerous_predecessorSet_boundedByMaximumSquare
    .. (hZF)
    {𝒞} (𝕀)
    {ordinal α member} (hα : ℳ.IsOrdinal α) (hType) (hMember : ℳ.mem member ordinal) :
    ∃ maximum successor square predecessors,
      ℳ.mem maximum α ∧
        ℳ.SuccessorOf successor maximum ∧
        ℳ.IsCartesianProduct 𝕀 square successor successor ∧
        ℳ.MemberSubset predecessors square ∧
        ℳ.Equinumerous 𝕀 predecessors member := by
  obtain_dep ⟨c, r, hCan, hWO, fn, hFn, hRange⟩ := hType
  obtain_dep ⟨cur, hCurV⟩ := (hRange member).mp hMember
  have hCur := (hFn.2.1 cur).mpr ⟨member, hCurV⟩
  obtain_dep ⟨preds, hPreds, hEq⟩ :=
    (hFn.collapseValue_of_pairMember hZF 𝕀 hWO hCur hCurV).predecessorSet_equinumerous hZF 𝕀 hWO
  obtain_dep ⟨_, _, max, succ, sq, _, hl, hr, hMax, hSucc, hSq, hSub⟩ :=
    hCan.predecessorSet_boundedByMaximumSquare hZF hα hCur hPreds
  exact_pack ⟨max, succ, sq, preds, hMax.mem hl hr, hSucc, hSq, hSub, hEq⟩
end Structure.IsCanonicalOrdinalPairOrderType
end SetTheory
end YesMetaZFC
