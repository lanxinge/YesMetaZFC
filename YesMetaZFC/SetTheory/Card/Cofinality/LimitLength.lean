import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.Tactic.Witness.Let
/-!
# 共尾序列长度
本层证明严格递增共尾序列的长度必为非零极限序数，并构造任意极限序数上的恒等共尾
序列。这两个结论只依赖共尾序列本身，供正则性与有界性共同复用。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsCofinalOrdinalSequence
/-- 极限序数中的严格递增共尾序列，其长度必为非零极限序数。 -/
theoremₛ length_isLimitOrdinal
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {sequence length α : ℳ.Domain} (hCofinal :
      ℳ.IsCofinalOrdinalSequence 𝕀 sequence length α) :
    ℳ.IsLimitOrdinal length := by
  obtain_dep ⟨range, hRange, hUnion⟩ := hCofinal.isLimit.2.2
  have pick {y} (hy : ℳ.mem y α) :
      ∃ idx val, ℳ.mem idx length ∧ ℳ.PairMember 𝕀 idx val sequence ∧ ℳ.mem y val := by
    obtain_dep ⟨val, hVal, hyVal⟩ := (hUnion y).mp hy
    obtain_dep ⟨idx, hPair⟩ := (hRange val).mp hVal
    exact ⟨idx, val, (hCofinal.isIncreasing.1.1.2.2 idx).mpr ⟨val, hPair⟩, hPair, hyVal⟩
  rcases Structure.IsOrdinal.classify hZF.1 hCofinal.isIncreasing.1.1.1 with
    hEmpty | hSuccessor | hLimit
  · obtain_dep ⟨value, hValue⟩ := hCofinal.isLimitOrdinal.2.1
    obtain_dep ⟨idx, _, hIdx, _⟩ := pick hValue
    exact (hEmpty idx hIdx).elim
  · obtain_dep ⟨p, _, hSucc⟩ := hSuccessor
    have hp : ℳ.mem p length := hSucc.predecessor_mem
    obtain_dep ⟨last, hLastPair⟩ := (hCofinal.isIncreasing.1.1.2.2 p).mp hp
    have hLast : ℳ.mem last α := hCofinal.value_mem hp hLastPair
    obtain_dep ⟨larger, hLarger, hLastLarger⟩ := hCofinal.isLimitOrdinal.2.2 last hLast
    obtain_dep ⟨idx, val, hIdx, hPair, hLargerVal⟩ := pick hLarger
    have hVal : ℳ.mem val α := hCofinal.value_mem hIdx hPair
    have hLastVal : ℳ.mem last val :=
      (hCofinal.isLimitOrdinal.1.mem hVal).transitive larger hLargerVal last hLastLarger
    rcases (hSucc idx).mp hIdx with hIdxP | hIdxEq
    · have hValLast := hCofinal.isIncreasing.2 idx hIdx p hp hIdxP val last hPair hLastPair
      have hSelf : ℳ.mem last last :=
        (hCofinal.isLimitOrdinal.1.mem hLast).transitive val hValLast last hLastVal
      exact (hCofinal.isLimitOrdinal.1.wellOrder.linear.irrefl last hLast hSelf).elim
    · obtain rfl := hZF.1.eq_of_same_members idx p hIdxEq
      obtain rfl := hCofinal.isIncreasing.1.1.2.1.2 idx val last hPair hLastPair
      exact (hCofinal.isLimitOrdinal.1.wellOrder.linear.irrefl val hVal hLastVal).elim
  · exact hLimit
end Structure.IsCofinalOrdinalSequence
namespace Structure.IsLimitOrdinal
/-- 极限序数上的恒等函数图给出以该序数自身为长度的严格递增共尾序列。 -/
theoremₛ hasCofinalOrdinalSequence_self
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {α : ℳ.Domain} (hα : ℳ.IsLimitOrdinal α) :
    ℳ.HasCofinalOrdinalSequence 𝕀 α α := by
  letₛ idG := ⟪i ∈ α ↦ j ∈ α | i = j⟫ using 𝕀 with hFn, hEdge
  have hOrd : ℳ.IsOrdinalValuedSequence 𝕀 idG α := ⟨⟨hα.1, hFn.1, hFn.2.1⟩, fun i _ v hiv => by
    obtain_dep ⟨hi, rfl⟩ := (hEdge i v).mp hiv
    exact hα.1.mem hi⟩
  have hInc : ℳ.IsIncreasingOrdinalSequence 𝕀 idG α := ⟨hOrd, fun l _ r _ hlr lv rv hlv hrv => by
    obtain_dep ⟨_, rfl⟩ := (hEdge l lv).mp hlv
    obtain_dep ⟨_, rfl⟩ := (hEdge r rv).mp hrv
    exact hlr⟩
  have hRange : ℳ.IsRangeOf 𝕀 α idG := fun x =>
    ⟨fun hx => ⟨x, (hEdge x x).mpr ⟨hx, rfl⟩⟩, fun ⟨i, hiv⟩ => by
      obtain_dep ⟨hi, rfl⟩ := (hEdge i x).mp hiv
      exact hi⟩
  have hUnion : ℳ.IsUnionOf α α := fun x =>
    ⟨fun hx => hα.2.2 x hx, fun ⟨y, hy, hxy⟩ => hα.1.transitive y hy x hxy⟩
  refine ⟨idG, hα, hInc, ⟨hα.1, hOrd, α, hRange, hUnion⟩, fun i _ v hiv => ?_⟩
  obtain_dep ⟨hi, rfl⟩ := (hEdge i v).mp hiv
  exact hi
end Structure.IsLimitOrdinal
end SetTheory
end YesMetaZFC
