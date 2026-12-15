import YesMetaZFC.SetTheory.Card.Cofinality.Composition
import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.Tactic.Witness.Let
/-!
# 共尾子集的序型
本层把序数子集上的成员关系集合化为模型内部良序，并证明共尾子集的成员关系序型
给出一条严格递增共尾枚举。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace ZF
/-- 序数子集上的成员关系可集合化为良序，并具有规范序型。 -/
theoremₛ exists_membershipWellOrderType_of_subsetOrdinal
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {carrier α : ℳ.Domain} (hα : ℳ.IsOrdinal α) (hCarrierSubset : ℳ.MemberSubset carrier α) :
    ∃ relation orderType, (∀ left right,
        ℳ.PairMember 𝕀 left right relation ↔
          ℳ.mem left carrier ∧
            ℳ.mem right carrier ∧
              ℳ.mem left right) ∧
        ℳ.IsSetCodedWellOrder 𝕀 relation carrier ∧
          ℳ.IsWellOrderType 𝕀
            relation carrier orderType := by
  letₛ relation := ⟪x, y ∈ carrier | x ∈ y⟫ using 𝕀 with hRelationOn, hRelation
  have hOrder : ℳ.IsSetCodedWellOrder 𝕀 relation carrier := by
    refine ⟨⟨hRelationOn.1, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    · intro value hValue hSelf
      balance [hα.wellOrder.linear.irrefl, hCarrierSubset, ((hRelation value value).mp hSelf).2.2]
    · intro left hLeft middle hMiddle right hRight hLM hMR
      exact (hRelation left right).mpr ⟨hLeft, hRight, hα.wellOrder.linear.trans
        left (hCarrierSubset left hLeft) middle (hCarrierSubset middle hMiddle)
        right (hCarrierSubset right hRight) ((hRelation left middle).mp hLM).2.2 ((hRelation middle right).mp hMR).2.2⟩
    · intro left hLeft right hRight
      rcases hα.wellOrder.linear.compare left (hCarrierSubset left hLeft) right (hCarrierSubset right hRight) with
        hSame | hLR | hRL
      · exact Or.inl hSame
      · exact Or.inr <| Or.inl <| (hRelation left right).mpr ⟨hLeft, hRight, hLR⟩
      · exact Or.inr <| Or.inr <| (hRelation right left).mpr ⟨hRight, hLeft, hRL⟩
    · intro subset hSubset hNonempty
      obtain_dep ⟨least, hLeastSub, hLeast⟩ :=
        hα.wellOrder.least subset (fun v hv => hCarrierSubset v (hSubset v hv)) hNonempty
      refine ⟨least, hLeastSub, fun value hValue => ?_⟩
      rcases hLeast value hValue with hSame | hLV
      · exact Or.inl hSame
      · exact Or.inr <| (hRelation least value).mpr ⟨by balance [hSubset], hSubset value hValue, hLV⟩
  obtain_dep ⟨orderType, hOrderType, _⟩ := wellOrderType_existsUnique hZF 𝕀 hOrder
  exact ⟨relation, orderType, hRelation, hOrder, hOrderType⟩
end ZF
namespace Structure.IsCofinalSubset
/--
共尾子集的成员关系规范序型给出其严格递增枚举，因此也是目标序数的共尾序列长度。
-/
theoremₛ orderType_hasCofinalSequence
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {set α relation orderType : ℳ.Domain} (hCofinal : ℳ.IsCofinalSubset set α) (hRelation : ∀ left right,
      ℳ.PairMember 𝕀 left right relation ↔
        ℳ.mem left set ∧
          ℳ.mem right set ∧
            ℳ.mem left right) (hOrder :
      ℳ.IsSetCodedWellOrder 𝕀 relation set) (hOrderType :
      ℳ.IsWellOrderType 𝕀 relation set orderType) :
    ℳ.HasCofinalOrdinalSequence 𝕀 orderType α := by
  have hOrderTypeOrdinal := hOrderType.isOrdinal hZF 𝕀 hOrder
  obtain_dep ⟨collapse, hCollapse, hCollapseRange⟩ := hOrderType
  have hCollapseFun : ℳ.IsSetFunctionFromTo 𝕀 collapse set orderType := by
    refine ⟨hCollapse.1, hCollapse.2.1, fun x hx => ?_⟩
    obtain_dep ⟨y, hy⟩ := (hCollapse.2.1 x).mp hx
    exact ⟨y, (hCollapseRange y).mpr ⟨x, hy⟩, hy⟩
  have hCollapseBij : ℳ.IsSetBijectionFromTo 𝕀 collapse set orderType :=
    ⟨⟨hCollapseFun, hCollapse.isSetInjective hZF 𝕀 hOrder⟩, fun y hy => by
      obtain_dep ⟨x, hx⟩ := (hCollapseRange y).mp hy
      exact ⟨x, hCollapseFun.input_mem_of_pairMember hx, hx⟩⟩
  obtain_dep ⟨sequence, hSequenceBij, hSequencePairs⟩ :=
    ZF.exists_inverseBijectionWithPairs hZF 𝕀 hCollapseBij
  have hSeqFun := hSequenceBij.1.1
  have hSeqOrd : ℳ.IsOrdinalValuedSequence 𝕀 sequence orderType :=
    ⟨⟨hOrderTypeOrdinal, hSeqFun.1, hSeqFun.2.1⟩,
      fun _ _ v hv => hCofinal.1.1.mem <| hCofinal.2.1 v <| hSeqFun.output_mem_of_pairMember hv⟩
  have hSeqRange : ℳ.IsRangeOf 𝕀 set sequence := fun v =>
    ⟨fun hv => (hSequenceBij.2 v hv).imp fun _ hi => hi.2,
     fun ⟨_, hi⟩ => hSeqFun.output_mem_of_pairMember hi⟩
  refine ⟨sequence, hCofinal.1,
    ⟨hSeqOrd, fun l _ r _ hlr lv rv hlv hrv =>
      ((hRelation lv rv).mp ((hCollapse.relation_iff_mem hZF 𝕀 hOrder
        ((hSequencePairs l lv).mp hlv) ((hSequencePairs r rv).mp hrv)).mpr hlr)).2.2⟩,
    ⟨hCofinal.1.1, hSeqOrd, set, hSeqRange, hCofinal.2.2⟩,
    fun _ _ v hv => hCofinal.2.1 v <| hSeqFun.output_mem_of_pairMember hv⟩
/-- 引理 3.7(i)：共尾子集的成员关系序型至少为目标序数的共尾度。 -/
theoremₛ cofinality_le_orderType
    .. (hZF)
    {𝒞} (𝕀)
    {set α relation orderType κ} (hCofinal hRelation hOrder hOrderType) (hCofinality : ℳ.IsCofinality 𝕀 κ α) :
    κ = orderType ∨ ℳ.mem κ orderType :=
  hCofinality.minimal <|
    hCofinal.orderType_hasCofinalSequence
      hZF 𝕀 hRelation hOrder hOrderType
end Structure.IsCofinalSubset
end SetTheory
end YesMetaZFC
