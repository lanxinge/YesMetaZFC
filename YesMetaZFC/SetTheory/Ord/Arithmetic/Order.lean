import YesMetaZFC.SetTheory.Ord.Arithmetic.Semantics
/-!
# 线性序的序和与右字典序积
本文件证明定义 2.22、2.23 的结构性内容：不相交线性序的序和仍是线性序，
两个线性序的右字典序积仍是线性序。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsLinearOrderSum
/-- 不相交线性序的序和关系在并载体上仍是严格线序。 -/
theoremₛ isSetCodedLinearOrder
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {sumCarrier sumRelation leftCarrier leftRelation
      rightCarrier rightRelation : ℳ.Domain} (hSum : ℳ.IsLinearOrderSum 𝕀
      sumCarrier sumRelation leftCarrier leftRelation
      rightCarrier rightRelation) :
    ℳ.IsSetCodedLinearOrder 𝕀 sumRelation sumCarrier := by
  obtain_dep ⟨hLeft, hRight, hDisjoint, hCarrier, hSetRelation, hRelation⟩ := hSum
  refine ⟨hSetRelation, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro value _ hSelf
    rcases (hRelation value value).mp hSelf with ⟨hl, _, h⟩ | ⟨hr, _, h⟩ | hCross
    · exact hLeft.2.1.1 value hl h
    · exact hRight.2.1.1 value hr h
    · exact hDisjoint value hCross
  · intro left _ middle _ right _ hLM hMR
    rcases (hRelation left middle).mp hLM with ⟨hl, hm, hL⟩ | ⟨hl, hm, hR⟩ | ⟨hl, hm⟩
    · rcases (hRelation middle right).mp hMR with ⟨hm', hr, hL'⟩ | ⟨hm', _⟩ | ⟨_, hr⟩
      · exact (hRelation left right).mpr <| Or.inl
          ⟨hl, hr, hLeft.2.1.2 left hl middle hm right hr hL hL'⟩
      · exact False.elim <| hDisjoint middle ⟨hm, hm'⟩
      · exact (hRelation left right).mpr <| Or.inr <| Or.inr ⟨hl, hr⟩
    · rcases (hRelation middle right).mp hMR with ⟨hm', _⟩ | ⟨hm', hr, hR'⟩ | ⟨hm', _⟩
      · exact False.elim <| hDisjoint middle ⟨hm', hm⟩
      · exact (hRelation left right).mpr <| Or.inr <| Or.inl
          ⟨hl, hr, hRight.2.1.2 left hl middle hm right hr hR hR'⟩
      · exact False.elim <| hDisjoint middle ⟨hm', hm⟩
    · rcases (hRelation middle right).mp hMR with ⟨hm', _⟩ | ⟨hm', hr, _⟩ | ⟨hm', _⟩
      · exact False.elim <| hDisjoint middle ⟨hm', hm⟩
      · exact (hRelation left right).mpr <| Or.inr <| Or.inr ⟨hl, hr⟩
      · exact False.elim <| hDisjoint middle ⟨hm', hm⟩
  · intro left hL right hR
    rcases (hCarrier left).mp hL with hLL | hLR
    · rcases (hCarrier right).mp hR with hRL | hRR
      · rcases hLeft.2.2 left hLL right hRL with hSame | hLess | hGreater
        · exact Or.inl hSame
        · exact Or.inr <| Or.inl <| (hRelation left right).mpr <| Or.inl ⟨hLL, hRL, hLess⟩
        · exact Or.inr <| Or.inr <| (hRelation right left).mpr <| Or.inl ⟨hRL, hLL, hGreater⟩
      · exact Or.inr <| Or.inl <| (hRelation left right).mpr <| Or.inr <| Or.inr ⟨hLL, hRR⟩
    · rcases (hCarrier right).mp hR with hRL | hRR
      · exact Or.inr <| Or.inr <| (hRelation right left).mpr <| Or.inr <| Or.inr ⟨hRL, hLR⟩
      · rcases hRight.2.2 left hLR right hRR with hSame | hLess | hGreater
        · exact Or.inl hSame
        · exact Or.inr <| Or.inl <| (hRelation left right).mpr <| Or.inr <| Or.inl ⟨hLR, hRR, hLess⟩
        · exact Or.inr <| Or.inr <| (hRelation right left).mpr <| Or.inr <| Or.inl ⟨hRR, hLR, hGreater⟩
end Structure.IsLinearOrderSum
namespace Structure.IsLinearOrderProduct
/-- 右字典序积关系在笛卡尔积载体上仍是严格线序。 -/
theoremₛ isSetCodedLinearOrder
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {productCarrier productRelation leftCarrier leftRelation
      rightCarrier rightRelation : ℳ.Domain} (hProduct : ℳ.IsLinearOrderProduct 𝕀
      productCarrier productRelation leftCarrier leftRelation
      rightCarrier rightRelation) :
    ℳ.IsSetCodedLinearOrder 𝕀
      productRelation productCarrier := by
  obtain_dep ⟨hLeft, hRight, hCarrier, hSetRelation, hRelation⟩ := hProduct
  have lex_iff {p q l₁ r₁ l₂ r₂ : ℳ.Domain} (hp : 𝕀.Codes p l₁ r₁) (hq : 𝕀.Codes q l₂ r₂)
      (hl₁ : ℳ.mem l₁ leftCarrier) (hr₁ : ℳ.mem r₁ rightCarrier)
      (hl₂ : ℳ.mem l₂ leftCarrier) (hr₂ : ℳ.mem r₂ rightCarrier) :
      ℳ.PairMember 𝕀 p q productRelation ↔
        ℳ.PairMember 𝕀 r₁ r₂ rightRelation ∨
          (ℳ.SameMembers r₁ r₂ ∧ ℳ.PairMember 𝕀 l₁ l₂ leftRelation) := by
    refine ⟨fun h => ?_, fun h => (hRelation p q).mpr ⟨l₁, hl₁, r₁, hr₁, l₂, hl₂, r₂, hr₂, hp, hq, h⟩⟩
    obtain_dep ⟨_, _, _, _, _, _, _, _, ha, hc, ho⟩ := (hRelation p q).mp h
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hp ha
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hq hc
    exact ho
  refine ⟨hSetRelation, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro pair hPair hSelf
    obtain_dep ⟨l, hl, r, hr, hCode⟩ := (hCarrier pair).mp hPair
    rcases (lex_iff hCode hCode hl hr hl hr).mp hSelf with hR | ⟨_, hL⟩
    · balance [hRight.2.1.1]
    · balance [hLeft.2.1.1]
  · intro p hp q hq s hs hPQ hQS
    obtain_dep ⟨l₁, hl₁, r₁, hr₁, hc₁⟩ := (hCarrier p).mp hp
    obtain_dep ⟨l₂, hl₂, r₂, hr₂, hc₂⟩ := (hCarrier q).mp hq
    obtain_dep ⟨l₃, hl₃, r₃, hr₃, hc₃⟩ := (hCarrier s).mp hs
    rcases (lex_iff hc₁ hc₂ hl₁ hr₁ hl₂ hr₂).mp hPQ with hR₁₂ | ⟨hEq₁₂, hL₁₂⟩
    · rcases (lex_iff hc₂ hc₃ hl₂ hr₂ hl₃ hr₃).mp hQS with hR₂₃ | ⟨hEq₂₃, _⟩
      · exact (lex_iff hc₁ hc₃ hl₁ hr₁ hl₃ hr₃).mpr <| Or.inl <|
          hRight.2.1.2 r₁ hr₁ r₂ hr₂ r₃ hr₃ hR₁₂ hR₂₃
      · obtain rfl := hExt.eq_of_same_members r₂ r₃ hEq₂₃
        exact (lex_iff hc₁ hc₃ hl₁ hr₁ hl₃ hr₃).mpr <| Or.inl hR₁₂
    · rcases (lex_iff hc₂ hc₃ hl₂ hr₂ hl₃ hr₃).mp hQS with hR₂₃ | ⟨hEq₂₃, hL₂₃⟩
      · obtain rfl := hExt.eq_of_same_members r₁ r₂ hEq₁₂
        exact (lex_iff hc₁ hc₃ hl₁ hr₁ hl₃ hr₃).mpr <| Or.inl hR₂₃
      · obtain rfl := hExt.eq_of_same_members r₁ r₂ hEq₁₂
        obtain rfl := hExt.eq_of_same_members r₁ r₃ hEq₂₃
        exact (lex_iff hc₁ hc₃ hl₁ hr₁ hl₃ hr₃).mpr <| Or.inr
          ⟨fun _ => Iff.rfl, hLeft.2.1.2 l₁ hl₁ l₂ hl₂ l₃ hl₃ hL₁₂ hL₂₃⟩
  · intro p hp q hq
    obtain_dep ⟨l₁, hl₁, r₁, hr₁, hc₁⟩ := (hCarrier p).mp hp
    obtain_dep ⟨l₂, hl₂, r₂, hr₂, hc₂⟩ := (hCarrier q).mp hq
    rcases hRight.2.2 r₁ hr₁ r₂ hr₂ with hSameR | hRLess | hRGreater
    · obtain rfl := hExt.eq_of_same_members r₁ r₂ hSameR
      rcases hLeft.2.2 l₁ hl₁ l₂ hl₂ with hSameL | hLLess | hLGreater
      · obtain rfl := hExt.eq_of_same_members l₁ l₂ hSameL
        obtain rfl := 𝕀.unique hc₁ hc₂
        exact Or.inl fun _ => Iff.rfl
      · exact Or.inr <| Or.inl <| (lex_iff hc₁ hc₂ hl₁ hr₁ hl₂ hr₂).mpr <| Or.inr ⟨fun _ => Iff.rfl, hLLess⟩
      · exact Or.inr <| Or.inr <| (lex_iff hc₂ hc₁ hl₂ hr₂ hl₁ hr₁).mpr <| Or.inr ⟨fun _ => Iff.rfl, hLGreater⟩
    · exact Or.inr <| Or.inl <| (lex_iff hc₁ hc₂ hl₁ hr₁ hl₂ hr₂).mpr <| Or.inl hRLess
    · exact Or.inr <| Or.inr <| (lex_iff hc₂ hc₁ hl₂ hr₂ hl₁ hr₁).mpr <| Or.inl hRGreater
end Structure.IsLinearOrderProduct
end SetTheory
end YesMetaZFC
