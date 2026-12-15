import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Ord.Induction
import YesMetaZFC.SetTheory.Replacement
import YesMetaZFC.SetTheory.SetConstruction
/-!
# 超限递归
本文件先把集合编码递归序列整理成纸面语义，再沿序数归纳证明递归序列的唯一性与
存在性。数学构造、见证、归纳阶段及简单结构组装均保持显式。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `sequence` 是定义域恰为序数 `length` 的集合编码函数。 -/

noncomputable def IsSequenceOfLength {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal length ∧
    ℳ.IsSetFunction 𝕀 sequence ∧
      ℳ.IsDomainOf 𝕀 length sequence
/-- `sequence` 是长度为 `length`、取值于 `target` 的集合编码函数。 -/

noncomputable def IsSequenceIn {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length target : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal length ∧
    ℳ.IsSetFunctionFromTo 𝕀 sequence length target
/-- `sequence` 取值于 `target`，且长度严格小于序数 `bound`。 -/
noncomputable def IsSequenceInBelow {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence bound target : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal bound ∧
    ∃ length, ℳ.mem length bound ∧
      ℳ.IsSequenceIn 𝕀 sequence length target
/-- `sequence` 是某个序数长度的集合编码函数。 -/
noncomputable def IsTransfiniteSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence : ℳ.Domain) : Prop :=
  ∃ length, ℳ.IsSequenceOfLength 𝕀 sequence length
/-- `sequence` 在每个位置都由其此前限制经 `operator` 给出。 -/
noncomputable def ObeysRecursion {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (sequence length : ℳ.Domain) : Prop :=
  ∀ index, ℳ.mem index length →
    ∀ value, ℳ.PairMember 𝕀 index value sequence →
      ∃ restriction,
        ℳ.IsRestrictionOf 𝕀 restriction sequence index ∧
          operator restriction value
/-- `sequence` 是长度为 `length`、服从 `operator` 的递归序列。 -/

noncomputable def IsRecursiveSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsSequenceOfLength 𝕀 sequence length ∧
    ℳ.ObeysRecursion 𝕀 operator sequence length
/-- `sequence` 是长度为 `length`、取值于 `target` 的递归序列。 -/

noncomputable def IsRecursiveSequenceIn {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop)
    (sequence length target : ℳ.Domain) : Prop :=
  ℳ.IsSequenceIn 𝕀 sequence length target ∧
    ℳ.ObeysRecursion 𝕀 operator sequence length
/-- `value` 是由 `target` 值递归序列产生且仍属于 `target` 的递归值。 -/
noncomputable def IsRecursionValueIn {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (α value target : ℳ.Domain) : Prop :=
  ∃ sequence,
    ℳ.IsRecursiveSequenceIn 𝕀
        operator sequence α target ∧
      operator sequence value ∧
        ℳ.mem value target
/-- `value` 是在 `α` 处由超限递归算子给出的值。 -/
noncomputable def IsRecursionValue {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (α value : ℳ.Domain) : Prop :=
  ∃ sequence,
    ℳ.IsRecursiveSequence 𝕀 operator sequence α ∧
      operator sequence value
/-- `operator` 在所有超限序列上全定义且单值。 -/
noncomputable def IsClassFunctionOnTransfiniteSequences {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ∀ sequence, ℳ.IsTransfiniteSequence 𝕀 sequence →
    ∃ value, operator sequence value ∧
      ∀ other, operator sequence other → other = value
/-- `operator` 在所有长度小于 `bound` 的 `target` 值序列上全定义且单值。 -/
noncomputable def IsClassFunctionOnSequencesInBelow {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (bound target : ℳ.Domain) : Prop :=
  ∀ sequence,
    ℳ.IsSequenceInBelow 𝕀 sequence bound target →
      ∃ value, operator sequence value ∧
        ∀ other, operator sequence other → other = value
/-- `operator` 把长度小于 `bound` 的 `target` 值序列仍映入 `target`。 -/
noncomputable def MapsSequencesInBelowInto {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (operator : ℳ.Domain → ℳ.Domain → Prop) (bound target : ℳ.Domain) : Prop :=
  ∀ sequence value,
    ℳ.IsSequenceInBelow 𝕀 sequence bound target →
      operator sequence value →
        ℳ.mem value target
/-- `function` 在所有序数上全定义且单值。 -/
noncomputable def IsClassFunctionOnOrdinals (ℳ : Structure.{u}) (function : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ∀ α, ℳ.IsOrdinal α →
    ∃ value, function α value ∧
      ∀ other, function α other → other = value
namespace IsSequenceOfLength
/-- 空对象同时作为空函数图与空定义域时给出零长度序列。 -/
theoremₛ empty {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {empty : ℳ.Domain} (hEmpty : ∀ value, ¬ ℳ.mem value empty) :
    ℳ.IsSequenceOfLength 𝕀 empty empty :=
  ⟨Structure.IsOrdinal.of_no_members hEmpty,
   ⟨fun _ h => (hEmpty _ h).elim, fun _ _ _ ⟨p, _, hp⟩ => (hEmpty p hp).elim⟩,
   fun i => ⟨fun h => (hEmpty i h).elim, fun ⟨_, p, _, hp⟩ => (hEmpty p hp).elim⟩⟩
/--
向长度为 `length` 的序列末尾追加一个值。
结果序列的定义域是 `length` 的给定后继；其坐标恰为旧坐标，或新末坐标
`(length, value)`。
-/
theoremₛ exists_append {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sequence length successor value : ℳ.Domain}
    (hSequence : ℳ.IsSequenceOfLength 𝕀 sequence length)
    (hSuccessorOrdinal : ℳ.IsOrdinal successor) (hSuccessor : ℳ.SuccessorOf successor length) :
    ∃ appended,
      ℳ.IsSequenceOfLength 𝕀 appended successor ∧
        ∀ input output,
          ℳ.PairMember 𝕀 input output appended ↔
            ℳ.PairMember 𝕀 input output sequence ∨ (input = length ∧ output = value) := by
  obtain_dep ⟨lastPair, hLastPair⟩ := 𝕀.total length value
  obtain_dep ⟨appended, hAppended⟩ := KP.exists_insert hKP sequence lastPair
  have hPairMember (input output : ℳ.Domain) :
      ℳ.PairMember 𝕀 input output appended ↔
        ℳ.PairMember 𝕀 input output sequence ∨ (input = length ∧ output = value) :=
    ⟨fun ⟨p, hpc, hpa⟩ => ((hAppended p).mp hpa).elim (fun hps => Or.inl ⟨p, hpc, hps⟩)
       (fun hpe => Or.inr (𝕀.injective hpc (hpe ▸ hLastPair))),
     fun h => h.elim (fun ⟨p, hpc, hps⟩ => ⟨p, hpc, (hAppended p).mpr (Or.inl hps)⟩)
       fun ⟨hi, ho⟩ => hi ▸ ho ▸ ⟨lastPair, hLastPair, (hAppended lastPair).mpr (Or.inr rfl)⟩⟩
  have hRelation : ℳ.IsSetRelation 𝕀 appended := fun p hp =>
    ((hAppended p).mp hp).elim (hSequence.2.1.1 p) fun he => he ▸ ⟨length, value, hLastPair⟩
  have noSelf {x} (hx : ℳ.PairMember 𝕀 length x sequence) : False :=
    let h := (hSequence.2.2 length).mpr ⟨x, hx⟩
    hSequence.1.wellOrder.linear.irrefl length h h
  have hFunction : ℳ.IsSetFunction 𝕀 appended := ⟨hRelation, fun i a b ha hb => by
    rcases (hPairMember i a).mp ha with haO | ⟨rfl, rfl⟩ <;> rcases (hPairMember i b).mp hb with hbO | ⟨hi, rfl⟩
    · exact hSequence.2.1.2 i a b haO hbO
    · exact (noSelf (hi ▸ haO)).elim
    · exact (noSelf hbO).elim
    · rfl⟩
  have hDomain : ℳ.IsDomainOf 𝕀 successor appended := fun input =>
    ⟨fun hIn => ((hSuccessor input).mp hIn).elim
       (fun hInL => let ⟨o, ho⟩ := (hSequence.2.2 input).mp hInL
         ⟨o, (hPairMember input o).mpr (Or.inl ho)⟩)
       (fun hSame => hKP.1.eq_of_same_members input length hSame ▸
         ⟨value, (hPairMember length value).mpr (Or.inr ⟨rfl, rfl⟩)⟩),
     fun ⟨o, ho⟩ => ((hPairMember input o).mp ho).elim
       (fun hoO => (hSuccessor input).mpr (Or.inl ((hSequence.2.2 input).mpr ⟨o, hoO⟩)))
       (fun ⟨hi, _⟩ => hi ▸ (hSuccessor length).mpr (Or.inr fun _ => Iff.rfl))⟩
  exact ⟨appended, ⟨hSuccessorOrdinal, hFunction, hDomain⟩, hPairMember⟩
/-- 序列限制到任意较小索引后，定义域恰为该索引。 -/
theoremₛ restriction {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {sequence length index restricted : ℳ.Domain} (hSequence :
      ℳ.IsSequenceOfLength 𝕀 sequence length) (hIndex : ℳ.mem index length) (hRestriction :
      ℳ.IsRestrictionOf 𝕀 restricted sequence index) :
    ℳ.IsSequenceOfLength 𝕀 restricted index :=
  ⟨hSequence.1.mem hIndex,
   hRestriction.isSetFunction hSequence.2.1,
   hRestriction.isDomainOf hSequence.2.2 (hSequence.1.transitive index hIndex)⟩
/--
两个后继长度序列若前缀限制相等且最后一项相同，则整个函数图相等。
-/
theoremₛ eq_of_restriction_eq_of_last
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {first second firstLength secondLength previous
      firstRestriction secondRestriction lastValue : ℳ.Domain}
    (hFirst : ℳ.IsSequenceOfLength 𝕀 first firstLength)
    (hSecond : ℳ.IsSequenceOfLength 𝕀 second secondLength)
    (hFirstLength : ℳ.SuccessorOf firstLength previous)
    (hSecondLength : ℳ.SuccessorOf secondLength previous)
    (hFirstRestriction : ℳ.IsRestrictionOf 𝕀 firstRestriction first previous)
    (hSecondRestriction : ℳ.IsRestrictionOf 𝕀 secondRestriction second previous)
    (hRestrictionEq : firstRestriction = secondRestriction)
    (hFirstLast : ℳ.PairMember 𝕀 previous lastValue first)
    (hSecondLast : ℳ.PairMember 𝕀 previous lastValue second) :
    first = second := by
  have hLengthEq : firstLength = secondLength := hExt.eq_of_spec_l hFirstLength hSecondLength
  subst secondLength
  apply hFirst.2.1.1.eq_of_pairMember_iff hExt hSecond.2.1.1
  have transfer {left right leftR rightR : ℳ.Domain}
      (hL : ℳ.IsSequenceOfLength 𝕀 left firstLength)
      (hLR : ℳ.IsRestrictionOf 𝕀 leftR left previous)
      (hRR : ℳ.IsRestrictionOf 𝕀 rightR right previous)
      (hREq : leftR = rightR)
      (hLL : ℳ.PairMember 𝕀 previous lastValue left)
      (hRL : ℳ.PairMember 𝕀 previous lastValue right)
      {input output : ℳ.Domain} (hVal : ℳ.PairMember 𝕀 input output left) :
      ℳ.PairMember 𝕀 input output right := by
    rcases (hFirstLength input).mp ((hL.2.2 input).mpr ⟨output, hVal⟩) with hPrev | hSame
    · exact ((hRR.2 input output).mp (hREq ▸ (hLR.2 input output).mpr ⟨hPrev, hVal⟩)).2
    · have hIn := hExt.eq_of_same_members input previous hSame
      subst input
      exact hL.2.1.2 previous output lastValue hVal hLL ▸ hRL
  exact fun i o =>
    ⟨transfer hFirst hFirstRestriction hSecondRestriction hRestrictionEq hFirstLast hSecondLast,
     transfer hSecond hSecondRestriction hFirstRestriction hRestrictionEq.symm hSecondLast hFirstLast⟩
end IsSequenceOfLength

private theoremₛ seq_eq_core {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop} (hExt : Extensional ℳ)
    (S : ℳ.Domain → ℳ.Domain → Prop)
    {α : ℳ.Domain}
    (hSeq : ∀ {s α}, S s α → ℳ.IsSequenceOfLength 𝕀 s α)
    (hObey : ∀ {s α}, S s α → ℳ.ObeysRecursion 𝕀 operator s α)
    (hRestr : ∀ {s α i r}, S s α → ℳ.mem i α → ℳ.IsRestrictionOf 𝕀 r s i → S r i)
    (hOp : ∀ {r i}, ℳ.mem i α → S r i → ∀ x y, operator r x → operator r y → x = y)
    {left right : ℳ.Domain} (hL : S left α) (hR : S right α)
    (hPrev : ∀ i, ℳ.mem i α → ∀ a b, S a i → S b i → a = b) :
    left = right := by
  apply (hSeq hL).2.1.1.eq_of_pairMember_iff hExt (hSeq hR).2.1.1
  have tr {a b} (ha : S a α) (hb : S b α) i v (hv : ℳ.PairMember 𝕀 i v a) :
      ℳ.PairMember 𝕀 i v b := by
    have hi : ℳ.mem i α := ((hSeq ha).2.2 i).mpr ⟨v, hv⟩
    obtain_dep ⟨w, hw⟩ := ((hSeq hb).2.2 i).mp hi
    obtain_dep ⟨ra, hra, hoa⟩ := hObey ha i hi v hv
    obtain_dep ⟨rb, hrb, hob⟩ := hObey hb i hi w hw
    have hRa := hRestr ha hi hra
    have hRb := hRestr hb hi hrb
    have hEq := hPrev i hi ra rb hRa hRb
    subst rb
    exact hOp hi hRa v w hoa hob ▸ hw
  exact fun i v => ⟨tr hL hR i v, tr hR hL i v⟩

namespace IsRecursiveSequence
/-- 递归序列限制到任意较小序数后仍是递归序列。 -/
theoremₛ restriction {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length index restricted : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequence 𝕀 operator sequence length)
    (hIndex : ℳ.mem index length)
    (hRestriction : ℳ.IsRestrictionOf 𝕀 restricted sequence index) :
    ℳ.IsRecursiveSequence 𝕀 operator restricted index :=
  ⟨IsSequenceOfLength.restriction hSequence.1 hIndex hRestriction,
   fun p hp v hv =>
     let ⟨prior, hP, hOp⟩ := hSequence.2 p (hSequence.1.1.transitive index hIndex p hp) v
       ((hRestriction.2 p v).mp hv).2
     ⟨prior, by balance [hRestriction.trans, hSequence.1.1.mem hIndex |>.transitive p hp], hOp⟩⟩
/-- 递归序列在某位置的函数值正是该位置的超限递归值。 -/
theoremₛ recursionValue_of_pairMember {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length index value : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequence 𝕀 operator sequence length)
    (hIndex : ℳ.mem index length)
    (hValue : ℳ.PairMember 𝕀 index value sequence) :
    ℳ.IsRecursionValue 𝕀 operator index value :=
  let ⟨r, hR, hOp⟩ := hSequence.2 index hIndex value hValue
  ⟨r, hSequence.restriction hIndex hR, hOp⟩
/--
若当前长度以下的递归序列都唯一，则当前长度的递归序列也唯一。
证明逐点比较两个函数图；每个位置的两个前段限制由归纳假设相等，再由递归算子的
单值性得到该位置的值相等。
-/
theoremₛ eq_of_predecessor_uniqueness {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop} (hExt : Extensional ℳ)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 operator)
    {α left right : ℳ.Domain}
    (hLeft : ℳ.IsRecursiveSequence 𝕀 operator left α)
    (hRight : ℳ.IsRecursiveSequence 𝕀 operator right α)
    (hPrevious : ∀ index, ℳ.mem index α →
      ∀ first second,
        ℳ.IsRecursiveSequence 𝕀 operator first index →
        ℳ.IsRecursiveSequence 𝕀 operator second index →
        first = second) :
    left = right :=
  seq_eq_core hExt (ℳ.IsRecursiveSequence 𝕀 operator)
    (fun h => h.1) (fun h => h.2) (fun h hi hr => h.restriction hi hr)
    (fun _ hr x y hx hy =>
      let ⟨_, _, hu⟩ := hOperator _ ⟨_, hr.1⟩
      (hu x hx).trans (hu y hy).symm)
    hLeft hRight hPrevious
end IsRecursiveSequence
namespace IsRecursiveSequenceIn
/-- 忘掉目标集约束后，仍得到普通递归序列。 -/
theoremₛ toRecursiveSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length target : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequenceIn 𝕀 operator sequence length target) :
    ℳ.IsRecursiveSequence 𝕀 operator sequence length :=
  ⟨⟨hSequence.1.1, hSequence.1.2.1, hSequence.1.2.2.1⟩, hSequence.2⟩
/-- 固定目标集值递归序列限制到较小序数后仍取值于同一目标集。 -/
theoremₛ restriction {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length target index restricted : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequenceIn 𝕀 operator sequence length target)
    (hIndex : ℳ.mem index length)
    (hRestriction : ℳ.IsRestrictionOf 𝕀 restricted sequence index) :
    ℳ.IsRecursiveSequenceIn 𝕀 operator restricted index target :=
  let hRec := hSequence.toRecursiveSequence.restriction hIndex hRestriction
  ⟨⟨hRec.1.1, hRec.1.2.1, hRec.1.2.2, fun i hi =>
      let ⟨o, hoT, hoS⟩ := hSequence.1.2.2.2 i (hSequence.1.1.transitive index hIndex i hi)
      ⟨o, hoT, (hRestriction.2 i o).mpr ⟨hi, hoS⟩⟩⟩,
   hRec.2⟩
/-- 固定目标集值递归序列在某位置的值是同一目标集内的递归值。 -/
theoremₛ recursionValue_of_pairMember {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length target index value : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequenceIn 𝕀 operator sequence length target)
    (hIndex : ℳ.mem index length)
    (hValue : ℳ.PairMember 𝕀 index value sequence) :
    ℳ.IsRecursionValueIn 𝕀 operator index value target := by
  obtain_dep ⟨restricted, hRestriction, hOperator⟩ := hSequence.2 index hIndex value hValue
  obtain_dep ⟨selected, hSelectedTarget, hSelected⟩ := hSequence.1.2.2.2 index hIndex
  have hValueEq := hSequence.1.2.1.2 index value selected hValue hSelected
  subst selected
  exact ⟨restricted, hSequence.restriction hIndex hRestriction, hOperator, hSelectedTarget⟩
/--
在固定上界与目标集内，若所有真前段递归序列唯一，则当前长度的递归序列也唯一。
-/
theoremₛ eq_of_predecessor_uniqueness {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop} (hExt : Extensional ℳ)
    {bound target current left right : ℳ.Domain} (hBound : ℳ.IsOrdinal bound)
    (hCurrentWithin : current = bound ∨ ℳ.mem current bound)
    (hOperator : ∀ sequence, ℳ.IsSequenceInBelow 𝕀 sequence bound target →
      ∀ x y, operator sequence x → operator sequence y → x = y)
    (hLeft : ℳ.IsRecursiveSequenceIn 𝕀 operator left current target)
    (hRight : ℳ.IsRecursiveSequenceIn 𝕀 operator right current target)
    (hPrevious : ∀ index, ℳ.mem index current →
      ∀ first second,
        ℳ.IsRecursiveSequenceIn 𝕀 operator first index target →
        ℳ.IsRecursiveSequenceIn 𝕀 operator second index target →
        first = second) :
    left = right :=
  seq_eq_core hExt (fun s i => ℳ.IsRecursiveSequenceIn 𝕀 operator s i target)
    (fun h => h.toRecursiveSequence.1) (fun h => h.2) (fun h hi hr => h.restriction hi hr)
    (fun hi hr x y hx hy => hOperator _ ⟨hBound, _,
      hCurrentWithin.elim (fun e => e ▸ hi) (fun hc => hBound.transitive current hc _ hi), hr.1⟩ x y hx hy)
    hLeft hRight hPrevious
end IsRecursiveSequenceIn
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- 长度固定的序列公式与纸面语义一致。 -/
theoremₛ satisfies_isSequenceOfLength_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (sequence length : Term depth) :
    satisfies env (isSequenceOfLength 𝒞 sequence length) ↔
      ℳ.IsSequenceOfLength 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isSequenceOfLength, Structure.IsSequenceOfLength,
    satisfies_conj_iff, satisfies_isOrdinal_iff,
    satisfies_isFunction_iff 𝕀 hExt,
    satisfies_isDomain_iff 𝕀]

set_predicate_rule isSequenceOfLength := satisfies_isSequenceOfLength_iff

/-- 固定目标集值序列公式与纸面语义一致。 -/
theoremₛ satisfies_isSequenceIn_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (sequence length target : Term depth) :
    satisfies env (isSequenceIn 𝒞 sequence length target) ↔
      ℳ.IsSequenceIn 𝕀 (sequence.eval env) (length.eval env) (target.eval env) := by
  simp only [isSequenceIn, Structure.IsSequenceIn,
    satisfies_conj_iff, satisfies_isOrdinal_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt]

set_predicate_rule isSequenceIn := satisfies_isSequenceIn_iff

/-- 有界固定目标集值序列公式与纸面语义一致。 -/
theoremₛ satisfies_isSequenceInBelow_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (sequence bound target : Term depth) :
    satisfies env (isSequenceInBelow 𝒞 sequence bound target) ↔
      ℳ.IsSequenceInBelow 𝕀 (sequence.eval env) (bound.eval env) (target.eval env) := by
  simp only [isSequenceInBelow, Structure.IsSequenceInBelow,
    satisfies_conj_iff, satisfies_isOrdinal_iff, satisfies_existsMem_iff,
    satisfies_isSequenceIn_iff 𝕀 hExt, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]

set_predicate_rule isSequenceInBelow := satisfies_isSequenceInBelow_iff

/-- 超限序列公式与纸面语义一致。 -/
theoremₛ satisfies_isTransfiniteSequence_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (sequence : Term depth) :
    satisfies env (isTransfiniteSequence 𝒞 sequence) ↔
      ℳ.IsTransfiniteSequence 𝕀 (sequence.eval env) := by
  simp only [isTransfiniteSequence, Structure.IsTransfiniteSequence,
    satisfies_exists_iff, satisfies_isSequenceOfLength_iff 𝕀 hExt,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

set_predicate_rule isTransfiniteSequence := satisfies_isTransfiniteSequence_iff

/-- 递归方程公式与纸面逐位置语义一致。 -/
theoremₛ satisfies_obeysRecursion_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (sequence length : Term depth) :
    satisfies env (obeysRecursion 𝒞 operator parameters sequence length) ↔
      ℳ.ObeysRecursion 𝕀 (operator.denote (parameters.evalEnv env)) (sequence.eval env) (length.eval env) := by
  simp only [obeysRecursion, Structure.ObeysRecursion, satisfies_forallMem_iff,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_exists_iff, satisfies_conj_iff,
    satisfies_orderedPairMem_iff 𝕀, satisfies_isRestriction_iff 𝕀, satisfies_related_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, TermVector.evalEnv_weaken]
  rfl

set_predicate_rule obeysRecursion := satisfies_obeysRecursion_iff

/-- 递归序列公式与纸面语义一致。 -/
theoremₛ satisfies_isRecursiveSequence_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (sequence length : Term depth) :
    satisfies env (isRecursiveSequence 𝒞 operator parameters sequence length) ↔
      ℳ.IsRecursiveSequence 𝕀 (operator.denote (parameters.evalEnv env)) (sequence.eval env) (length.eval env) := by
  simp only [schema_read, isRecursiveSequence, Structure.IsRecursiveSequence,
    satisfies_conj_iff, satisfies_isSequenceOfLength_iff 𝕀 hExt,
    satisfies_obeysRecursion_iff 𝕀]

set_predicate_rule isRecursiveSequence := satisfies_isRecursiveSequence_iff

/-- 固定目标集值递归序列公式与纸面语义一致。 -/
theoremₛ satisfies_isRecursiveSequenceIn_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (sequence length target : Term depth) :
    satisfies env (isRecursiveSequenceIn 𝒞 operator parameters sequence length target) ↔
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote (parameters.evalEnv env)) (sequence.eval env) (length.eval env) (target.eval env) := by
  simp only [schema_read, isRecursiveSequenceIn, Structure.IsRecursiveSequenceIn,
    satisfies_conj_iff, satisfies_isSequenceIn_iff 𝕀 hExt,
    satisfies_obeysRecursion_iff 𝕀]

set_predicate_rule isRecursiveSequenceIn := satisfies_isRecursiveSequenceIn_iff

/-- 固定目标集内递归值公式与纸面语义一致。 -/
theoremₛ satisfies_isRecursionValueIn_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (α value target : Term depth) :
    satisfies env (isRecursionValueIn 𝒞 operator parameters α value target) ↔
      ℳ.IsRecursionValueIn 𝕀 (operator.denote (parameters.evalEnv env)) (α.eval env) (value.eval env) (target.eval env) := by
  simp only [schema_read, isRecursionValueIn, Structure.IsRecursionValueIn,
    satisfies_exists_iff, satisfies_conj_iff, satisfies_mem_iff,
    satisfies_isRecursiveSequenceIn_iff 𝕀 hExt,
    satisfies_related_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, TermVector.evalEnv_weaken]

set_predicate_rule isRecursionValueIn := satisfies_isRecursionValueIn_iff

/-- 超限递归值公式与纸面语义一致。 -/
theoremₛ satisfies_isRecursionValue_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (α value : Term depth) :
    satisfies env (isRecursionValue 𝒞 operator parameters α value) ↔
      ℳ.IsRecursionValue 𝕀 (operator.denote (parameters.evalEnv env)) (α.eval env) (value.eval env) := by
  simp only [schema_read, isRecursionValue, Structure.IsRecursionValue,
    satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isRecursiveSequence_iff 𝕀 hExt,
    satisfies_related_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, TermVector.evalEnv_weaken]

set_predicate_rule isRecursionValue := satisfies_isRecursionValue_iff

/-- 参数行决定递归算子时，直接以该算子读取递归值。 -/
theoremₛ satisfies_recursion_read_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hE : Extensional M) {k d} (op : BinarySchema k)
    (P : (Fin k → M.Domain) → M.Domain → M.Domain → Prop)
    (read : ∀ η : Env M k, op.denote η = P η.bound) (ρ : Env M d) (e : Fin k → Term d) (a x : Term d) :
    satisfies ρ (isRecursionValue 𝒞 op (TermVector.ofFn e) a x) ↔
      M.IsRecursionValue I (P (fun i => (e i).eval ρ)) (a.eval ρ) (x.eval ρ) := by
  have h : ((TermVector.ofFn e).evalEnv ρ).bound = fun i => (e i).eval ρ :=
    funext fun i => congrArg (Definitional.Term.eval ρ) (TermVector.get_ofFn e i)
  rw [satisfies_isRecursionValue_iff I hE, read, h]

/-- 固定目标集值递归序列存在性模式的纸面语义。 -/
theoremₛ satisfies_recursiveSequenceInExistence_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (target α : ℳ.Domain) :
    (operator.recursiveSequenceInExistence 𝒞).denote (env.push target) α ↔
      ∃ sequence,
        ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) sequence α target := by
  simp only [schema_read, BinarySchema.recursiveSequenceInExistence,
    satisfies_exists_iff, satisfies_isRecursiveSequenceIn_iff 𝕀 hExt,
    TermVector.evalEnv_boundParameters_three, Definitional.Term.eval_newest]
  rfl
/-- 固定目标集值递归序列唯一性模式的纸面语义。 -/
theoremₛ satisfies_recursiveSequenceInUniqueness_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (target α : ℳ.Domain) :
    (operator.recursiveSequenceInUniqueness 𝒞).denote (env.push target) α ↔
      ∀ left right,
        ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) left α target →
          ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) right α target →
          left = right := by
  simp only [schema_read, BinarySchema.recursiveSequenceInUniqueness,
    satisfies_forall_iff, satisfies_imp_iff,
    satisfies_isRecursiveSequenceIn_iff 𝕀 hExt,
    satisfies_extensionalEq_iff_eq hExt,
    TermVector.evalEnv_boundParameters_four, Definitional.Term.eval_newest]
  rfl
/-- 固定目标集递归图有序对模式的纸面语义。 -/
theoremₛ denote_recursionGraphPairIn_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (target α pair : ℳ.Domain) :
    (operator.recursionGraphPairIn 𝒞).denote (env.push target) α pair ↔
      ∃ value,
        ℳ.IsRecursionValueIn 𝕀 (operator.denote env) α value target ∧
          𝕀.Codes pair α value := by
  simp only [BinarySchema.recursionGraphPairIn,
    schema_eval, satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isRecursionValueIn_iff 𝕀 hExt,
    𝕀.satisfies_code_iff,
    TermVector.evalEnv_boundParameters_four, Definitional.Term.eval_newest]
  rfl
/-- 递归序列存在性模式与纸面存在命题一致。 -/
theoremₛ satisfies_recursiveSequenceExistence_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (α : ℳ.Domain) :
    (operator.recursiveSequenceExistence 𝒞).denote env α ↔
      ∃ sequence,
        ℳ.IsRecursiveSequence 𝕀 (operator.denote env) sequence α := by
  simp only [schema_read, BinarySchema.recursiveSequenceExistence,
    satisfies_exists_iff, satisfies_isRecursiveSequence_iff 𝕀 hExt,
    TermVector.evalEnv_boundParameters_two, Definitional.Term.eval_newest]
  rfl
/-- 递归序列唯一性模式与纸面唯一命题一致。 -/
theoremₛ satisfies_recursiveSequenceUniqueness_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (α : ℳ.Domain) :
    (operator.recursiveSequenceUniqueness 𝒞).denote env α ↔
      ∀ left right,
        ℳ.IsRecursiveSequence 𝕀 (operator.denote env) left α →
          ℳ.IsRecursiveSequence 𝕀 (operator.denote env) right α →
          left = right := by
  simp only [schema_read, BinarySchema.recursiveSequenceUniqueness,
    satisfies_forall_iff, satisfies_imp_iff,
    satisfies_isRecursiveSequence_iff 𝕀 hExt,
    satisfies_extensionalEq_iff_eq hExt,
    TermVector.evalEnv_boundParameters_three, Definitional.Term.eval_newest]
  rfl
/-- 递归图有序对模式恰好编码“索引及其递归值”。 -/
theoremₛ denote_recursionGraphPair_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (α pair : ℳ.Domain) :
    (operator.recursionGraphPair 𝒞).denote env α pair ↔
      ∃ value,
        ℳ.IsRecursionValue 𝕀 (operator.denote env) α value ∧
          𝕀.Codes pair α value := by
  simp only [BinarySchema.recursionGraphPair,
    schema_eval, satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isRecursionValue_iff 𝕀 hExt,
    𝕀.satisfies_code_iff,
    TermVector.evalEnv_boundParameters_three, Definitional.Term.eval_newest]
  rfl
/-- `transfiniteRecursion` 的 schema 解释正是纸面递归值关系。 -/
theoremₛ denote_transfiniteRecursion_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : BinarySchema parameterCount) (α value : ℳ.Domain) :
    (operator.transfiniteRecursion 𝒞).denote env α value ↔
      ℳ.IsRecursionValue 𝕀 (operator.denote env) α value := by
  simp only [BinarySchema.transfiniteRecursion,
    schema_eval, satisfies_isRecursionValue_iff 𝕀 hExt,
    TermVector.evalEnv_boundParameters_two]
  rfl
/-- 局部序列类函数公式与纸面语义一致。 -/
theoremₛ satisfies_isClassFunctionOnSequencesInBelow_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (bound target : Term depth) :
    satisfies env (isClassFunctionOnSequencesInBelow 𝒞 operator parameters bound target) ↔
      ℳ.IsClassFunctionOnSequencesInBelow 𝕀 (operator.denote (parameters.evalEnv env)) (bound.eval env) (target.eval env) := by
  simp only [schema_read, isClassFunctionOnSequencesInBelow,
    Structure.IsClassFunctionOnSequencesInBelow,
    satisfies_forall_iff, satisfies_imp_iff,
    satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isSequenceInBelow_iff 𝕀 hExt,
    satisfies_related_iff, satisfies_extensionalEq_iff_eq hExt,
    Term.eval_weaken, Term.eval_newest, TermVector.evalEnv_weaken]
  constructor <;> intro h s hs <;> obtain_dep ⟨v, hv, hu⟩ := h s hs <;>
    exact ⟨v, hv, fun o ho => (hu o ho).symm⟩

set_predicate_rule isClassFunctionOnSequencesInBelow := satisfies_isClassFunctionOnSequencesInBelow_iff

/-- 局部递归算子闭包公式与纸面映入关系一致。 -/
theoremₛ satisfies_mapsSequencesInBelowInto_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (operator : BinarySchema parameterCount)
    (parameters : TermVector parameterCount depth) (bound target : Term depth) :
    satisfies env (mapsSequencesInBelowInto 𝒞 operator parameters bound target) ↔
      ℳ.MapsSequencesInBelowInto 𝕀 (operator.denote (parameters.evalEnv env)) (bound.eval env) (target.eval env) := by
  simp only [schema_read, mapsSequencesInBelowInto,
    Structure.MapsSequencesInBelowInto,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff,
    satisfies_mem_iff, satisfies_isSequenceInBelow_iff 𝕀 hExt,
    satisfies_related_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, TermVector.evalEnv_weaken, and_imp]
  rfl

set_predicate_rule mapsSequencesInBelowInto := satisfies_mapsSequencesInBelowInto_iff
end Formula
end Project
end Definitional
namespace ZF
/--
ZF 中，固定目标集值递归序列在给定上界以内的任意序数长度上唯一。
-/
theoremₛ recursiveSequenceIn_unique {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : Definitional.Project.BinarySchema parameterCount)
    {bound target α left right : ℳ.Domain} (hBound : ℳ.IsOrdinal bound)
    (hOrdinalWithin : α = bound ∨ ℳ.mem α bound)
    (hOperator : ∀ sequence, ℳ.IsSequenceInBelow 𝕀 sequence bound target →
      ∀ x y, operator.denote env sequence x → operator.denote env sequence y → x = y)
    (hLeft : ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) left α target)
    (hRight : ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) right α target) :
    left = right := by
  refine hLeft.1.1.inductionWithin (fun c => ∀ f s,
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) f c target →
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) s c target → f = s)
    ?_ (fun c _ hW hPrev f s hf hs =>
      Structure.IsRecursiveSequenceIn.eq_of_predecessor_uniqueness hZF.1 hBound
        (hOrdinalWithin.elim (fun e => e ▸ hW) fun ha =>
          hW.elim (fun e => Or.inr (e ▸ ha)) fun hc' => Or.inr (hBound.transitive α ha c hc'))
        hOperator hf hs hPrev)
    left right hLeft hRight
  obtain_dep ⟨C, hC⟩ := separation_exists_d hZF (operator.recursiveSequenceInUniqueness 𝒞).neg (env.push target) α
  exact ⟨C, fun v => (hC v).trans <| and_congr_right fun _ => not_congr <|
    Definitional.Project.Formula.satisfies_recursiveSequenceInUniqueness_iff 𝕀 hZF.1 env operator target v⟩
/-- ZF 中，固定目标集内的递归值在每个严格小于上界的序数处唯一。 -/
theoremₛ recursionValueIn_unique .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    {bound target α first second} (hBound) (hOrdinalBound : ℳ.mem α bound)
    (hOperator : ℳ.IsClassFunctionOnSequencesInBelow 𝕀 (operator.denote env) bound target)
    (hFirst : ℳ.IsRecursionValueIn 𝕀 (operator.denote env) α first target)
    (hSecond : ℳ.IsRecursionValueIn 𝕀 (operator.denote env) α second target) :
    first = second := by
  obtain_dep ⟨s₁, hs₁, ho₁, _⟩ := hFirst
  obtain_dep ⟨s₂, hs₂, ho₂, _⟩ := hSecond
  have hSeqEq := recursiveSequenceIn_unique hZF 𝕀 env operator hBound (Or.inr hOrdinalBound)
    (fun H hH x y hx hy => (hOperator H hH).elim fun _ hh => (hh.2 x hx).trans (hh.2 y hy).symm)
    hs₁ hs₂
  subst s₂
  obtain_dep ⟨_, _, hu⟩ := hOperator s₁ ⟨hBound, α, hOrdinalBound, hs₁.1⟩
  exact (hu first ho₁).trans (hu second ho₂).symm
/-- ZF 中，函数式递归算子在任意给定序数长度上的递归序列唯一。 -/
theoremₛ recursiveSequence_unique .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env))
    {α left right}
    (hLeft : ℳ.IsRecursiveSequence 𝕀 (operator.denote env) left α)
    (hRight : ℳ.IsRecursiveSequence 𝕀 (operator.denote env) right α) :
    left = right := by
  refine hLeft.1.1.induction (fun c => ∀ f s,
      ℳ.IsRecursiveSequence 𝕀 (operator.denote env) f c →
      ℳ.IsRecursiveSequence 𝕀 (operator.denote env) s c → f = s)
    ?_ (fun c _ hPrev f s hf hs =>
      Structure.IsRecursiveSequence.eq_of_predecessor_uniqueness hZF.1 hOperator hf hs hPrev)
    left right hLeft hRight
  obtain_dep ⟨C, hC⟩ := separation_exists_d hZF (operator.recursiveSequenceUniqueness 𝒞).neg env α
  exact ⟨C, fun v => (hC v).trans <| and_congr_right fun _ => not_congr <|
    Definitional.Project.Formula.satisfies_recursiveSequenceUniqueness_iff 𝕀 hZF.1 env operator v⟩
/-- ZF 中，超限递归关系在每个序数处至多有一个值。 -/
theoremₛ recursionValue_unique .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env)) {α first second}
    (hFirst : ℳ.IsRecursionValue 𝕀 (operator.denote env) α first)
    (hSecond : ℳ.IsRecursionValue 𝕀 (operator.denote env) α second) :
    first = second := by
  obtain_dep ⟨s₁, hs₁, ho₁⟩ := hFirst
  obtain_dep ⟨s₂, hs₂, ho₂⟩ := hSecond
  have hSeqEq := recursiveSequence_unique hZF 𝕀 env operator hOperator hs₁ hs₂
  subst s₂
  obtain_dep ⟨_, _, hu⟩ := hOperator s₁ ⟨α, hs₁.1⟩
  exact (hu first ho₁).trans (hu second ho₂).symm

/-- 按既定唯一递归值构造当前长度的递归序列并导出其成员读法。 -/
private theoremₛ recursiveSequence_build_core {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {k : Nat} (G : Definitional.Project.BinarySchema k) (η : Env ℳ k)
    (op : ℳ.Domain → ℳ.Domain → Prop)
    (P V : ℳ.Domain → ℳ.Domain → Prop)
    {α : ℳ.Domain} (hα : ℳ.IsOrdinal α)
    (hG : ∀ i p, G.denote η i p ↔ ∃ v, V i v ∧ 𝕀.Codes p i v)
    (hV_total : ∀ i, ℳ.mem i α → ∃ v, V i v)
    (hV_unique : ∀ i, ℳ.mem i α → ∀ a b, V i a → V i b → a = b)
    (hV_elim : ∀ i v, V i v → ∃ s, P s i ∧ op s v)
    (hP_seq : ∀ s i, P s i → ℳ.IsSequenceOfLength 𝕀 s i)
    (hP_val : ∀ s i x y, P s i → ℳ.mem x i → ℳ.PairMember 𝕀 x y s → V x y) :
    ∃ sequence, ℳ.IsRecursiveSequence 𝕀 op sequence α ∧
      ∀ i v, ℳ.PairMember 𝕀 i v sequence ↔ ℳ.mem i α ∧ V i v := by
  have hTotal : ∀ i, ℳ.mem i α → ∃ p, G.denote η i p := fun i hi =>
    let ⟨v, hv⟩ := hV_total i hi
    let ⟨p, hp⟩ := 𝕀.total i v
    ⟨p, (hG i p).mpr ⟨v, hv, hp⟩⟩
  have hUnique : ∀ i, ℳ.mem i α → ∀ a b, G.denote η i a → G.denote η i b → a = b :=
    fun i hi a b ha hb => by
      obtain_dep ⟨va, hva, hca⟩ := (hG i a).mp ha
      obtain_dep ⟨vb, hvb, hcb⟩ := (hG i b).mp hb
      have hEq := hV_unique i hi va vb hva hvb
      subst vb
      exact 𝕀.unique hca hcb
  obtain_dep ⟨seq, hSeqMem⟩ := exists_functionalImageOn hZF G η α hTotal hUnique
  have hPM (i v : ℳ.Domain) : ℳ.PairMember 𝕀 i v seq ↔ ℳ.mem i α ∧ V i v :=
    ⟨fun ⟨p, hpc, hpm⟩ => by
       obtain_dep ⟨s, hs, hg⟩ := (hSeqMem p).mp hpm
       obtain_dep ⟨o, ho, hgc⟩ := (hG s p).mp hg
       obtain_dep ⟨rfl, rfl⟩ := 𝕀.injective hpc hgc
       exact ⟨hs, ho⟩,
     fun ⟨hi, hv⟩ =>
       let ⟨p, hp⟩ := 𝕀.total i v
       ⟨p, hp, (hSeqMem p).mpr ⟨i, hi, (hG i p).mpr ⟨v, hv, hp⟩⟩⟩⟩
  have hRel : ℳ.IsSetRelation 𝕀 seq := fun p hp =>
    let ⟨i, _, hg⟩ := (hSeqMem p).mp hp
    let ⟨v, _, hc⟩ := (hG i p).mp hg
    ⟨i, v, hc⟩
  have hFun : ℳ.IsSetFunction 𝕀 seq := ⟨hRel, fun i a b ha hb =>
    let ⟨hi, ha'⟩ := (hPM i a).mp ha
    hV_unique i hi a b ha' ((hPM i b).mp hb).2⟩
  have hDom : ℳ.IsDomainOf 𝕀 α seq := fun i =>
    ⟨fun hi => let ⟨v, hv⟩ := hV_total i hi; ⟨v, (hPM i v).mpr ⟨hi, hv⟩⟩,
     fun ⟨v, hv⟩ => ((hPM i v).mp hv).1⟩
  have hRec : ℳ.ObeysRecursion 𝕀 op seq α := fun i hi v hv => by
    obtain_dep ⟨prior, hP, hOp⟩ := hV_elim i v ((hPM i v).mp hv).2
    have hPS := hP_seq prior i hP
    refine ⟨prior, ⟨hPS.2.1.1, fun x y => ⟨fun hxy => ?_, fun ⟨hx, hxy⟩ => ?_⟩⟩, hOp⟩
    · have hx : ℳ.mem x i := (hPS.2.2 x).mpr ⟨y, hxy⟩
      exact ⟨hx, (hPM x y).mpr ⟨hα.transitive i hi x hx, hP_val prior i x y hP hx hxy⟩⟩
    · obtain_dep ⟨py, hpy⟩ := (hPS.2.2 x).mp hx
      have hEq := hV_unique x (hα.transitive i hi x hx) py y
        (hP_val prior i x py hP hx hpy) ((hPM x y).mp hxy).2
      exact hEq ▸ hpy
  exact ⟨seq, ⟨⟨hα, hFun, hDom⟩, hRec⟩, hPM⟩

/--
若当前长度的每个真前段都有固定目标集值递归序列，则可构造当前长度的同类序列。
-/
theoremₛ recursiveSequenceIn_of_predecessors {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {parameterCount : Nat} (env : Env ℳ parameterCount) (operator : Definitional.Project.BinarySchema parameterCount)
    {bound target current : ℳ.Domain} (hBound : ℳ.IsOrdinal bound) (hCurrent : ℳ.IsOrdinal current)
    (hCurrentWithin : current = bound ∨ ℳ.mem current bound)
    (hOperator : ℳ.IsClassFunctionOnSequencesInBelow 𝕀 (operator.denote env) bound target)
    (hMaps : ℳ.MapsSequencesInBelowInto 𝕀 (operator.denote env) bound target)
    (hPrevious : ∀ index, ℳ.mem index current →
      ∃ sequence, ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) sequence index target) :
    ∃ sequence,
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) sequence current target := by
  have hIB {i : ℳ.Domain} (hi : ℳ.mem i current) : ℳ.mem i bound :=
    hCurrentWithin.elim (fun e => e ▸ hi) fun h => hBound.transitive current h i hi
  obtain_dep ⟨seq, hRec, hPM⟩ := recursiveSequence_build_core hZF 𝕀
    (operator.recursionGraphPairIn 𝒞) (env.push target) (operator.denote env)
    (fun s i => ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) s i target)
    (fun i v => ℳ.IsRecursionValueIn 𝕀 (operator.denote env) i v target) hCurrent
    (fun i p => Definitional.Project.Formula.denote_recursionGraphPairIn_iff 𝕀 hZF.1 env operator target i p)
    (fun i hi => by
      obtain_dep ⟨p, hp⟩ := hPrevious i hi
      have hBelow : ℳ.IsSequenceInBelow 𝕀 p bound target := ⟨hBound, i, hIB hi, hp.1⟩
      obtain_dep ⟨v, hv, _⟩ := hOperator p hBelow
      exact ⟨v, p, hp, hv, hMaps p v hBelow hv⟩)
    (fun i hi a b ha hb => recursionValueIn_unique hZF 𝕀 env operator hBound (hIB hi) hOperator ha hb)
    (fun _ _ ⟨p, hp, ho, _⟩ => ⟨p, hp, ho⟩)
    (fun _ _ hp => hp.toRecursiveSequence.1)
    (fun _ _ _ _ hp hx hxy => hp.recursionValue_of_pairMember hx hxy)
  exact ⟨seq, ⟨⟨hRec.1.1, hRec.1.2.1, hRec.1.2.2, fun i hi =>
    let ⟨v, hv⟩ := (hRec.1.2.2 i).mp hi
    let ⟨_, _, _, hvT⟩ := ((hPM i v).mp hv).2
    ⟨v, hvT, hv⟩⟩, hRec.2⟩⟩
/--
ZF 中，上界以内的每个序数长度上都存在固定目标集值递归序列。
-/
theoremₛ recursiveSequenceIn_exists .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    {bound target α} (hBound) (hα : ℳ.IsOrdinal α)
    (hOrdinalWithin : α = bound ∨ ℳ.mem α bound)
    (hOperator : ℳ.IsClassFunctionOnSequencesInBelow 𝕀 (operator.denote env) bound target) (hMaps) :
    ∃ sequence,
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) sequence α target := by
  refine hα.inductionWithin (fun c => ∃ s, ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) s c target)
    ?_ (fun c hc hW hPrev => recursiveSequenceIn_of_predecessors hZF 𝕀 env operator hBound hc
      (hOrdinalWithin.elim (fun e => e ▸ hW) fun ha =>
        hW.elim (fun e => Or.inr (e ▸ ha)) fun hc' => Or.inr (hBound.transitive α ha c hc'))
      hOperator hMaps hPrev)
  obtain_dep ⟨C, hC⟩ := separation_exists_d hZF (operator.recursiveSequenceInExistence 𝒞).neg (env.push target) α
  exact ⟨C, fun v => (hC v).trans <| and_congr_right fun _ => not_congr <|
    Definitional.Project.Formula.satisfies_recursiveSequenceInExistence_iff 𝕀 hZF.1 env operator target v⟩
/--
推论 2.16：局部函数式且保持 `target` 的算子在长度 `bound` 上产生唯一的
`target` 值递归序列。
-/
theoremₛ recursiveSequenceIn_existsUnique .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    {bound target} (hBound)
    (hOperator : ℳ.IsClassFunctionOnSequencesInBelow 𝕀 (operator.denote env) bound target) (hMaps) :
    ∃ sequence,
      ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) sequence bound target ∧
        ∀ other,
          ℳ.IsRecursiveSequenceIn 𝕀 (operator.denote env) other bound target →
            other = sequence :=
  let ⟨s, hs⟩ := recursiveSequenceIn_exists hZF 𝕀 env operator hBound hBound (Or.inl rfl) hOperator hMaps
  ⟨s, hs, fun _ ho => recursiveSequenceIn_unique hZF 𝕀 env operator hBound (Or.inl rfl)
    (fun H hH x y hx hy => (hOperator H hH).elim fun _ hh => (hh.2 x hx).trans (hh.2 y hy).symm) ho hs⟩
/--
若每个真前段长度上都已有递归序列，则可由函数式替换构造当前长度的递归序列。
-/
theoremₛ recursiveSequence_of_predecessors .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env))
    {α} (hα : ℳ.IsOrdinal α)
    (hPrevious : ∀ index, ℳ.mem index α →
      ∃ sequence, ℳ.IsRecursiveSequence 𝕀 (operator.denote env) sequence index) :
    ∃ sequence,
      ℳ.IsRecursiveSequence 𝕀 (operator.denote env) sequence α :=
  let ⟨seq, hRec, _⟩ := recursiveSequence_build_core hZF 𝕀
    (operator.recursionGraphPair 𝒞) env (operator.denote env)
    (ℳ.IsRecursiveSequence 𝕀 (operator.denote env))
    (ℳ.IsRecursionValue 𝕀 (operator.denote env)) hα
    (fun i p => Definitional.Project.Formula.denote_recursionGraphPair_iff 𝕀 hZF.1 env operator i p)
    (fun i hi => by
      obtain_dep ⟨p, hp⟩ := hPrevious i hi
      obtain_dep ⟨v, hv, _⟩ := hOperator p ⟨i, hp.1⟩
      exact ⟨v, p, hp, hv⟩)
    (fun _ _ _ _ => recursionValue_unique hZF 𝕀 env operator hOperator)
    (fun _ _ hv => hv) (fun _ _ hp => hp.1)
    (fun _ _ _ _ hp hx hxy => hp.recursionValue_of_pairMember hx hxy)
  ⟨seq, hRec⟩
/-- ZF 中，每个序数长度上都存在服从函数式算子的递归序列。 -/
theoremₛ recursiveSequence_exists .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env)) {α} (hα) :
    ∃ sequence,
      ℳ.IsRecursiveSequence 𝕀 (operator.denote env) sequence α := by
  refine hα.induction (fun c => ∃ s, ℳ.IsRecursiveSequence 𝕀 (operator.denote env) s c)
    ?_ (fun c hc hPrev => recursiveSequence_of_predecessors hZF 𝕀 env operator hOperator hc hPrev)
  obtain_dep ⟨C, hC⟩ := separation_exists_d hZF (operator.recursiveSequenceExistence 𝒞).neg env α
  exact ⟨C, fun v => (hC v).trans <| and_congr_right fun _ => not_congr <|
    Definitional.Project.Formula.satisfies_recursiveSequenceExistence_iff 𝕀 hZF.1 env operator v⟩
/-- ZF 中，超限递归关系在每个序数处都有值。 -/
theoremₛ recursionValue_exists .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env)) {α} (hα) :
    ∃ value,
      ℳ.IsRecursionValue 𝕀 (operator.denote env) α value :=
  let ⟨s, hs⟩ := recursiveSequence_exists hZF 𝕀 env operator hOperator hα
  let ⟨v, hv, _⟩ := hOperator s ⟨α, hs.1⟩
  ⟨v, s, hs, hv⟩
/--
超限递归定理：函数式算子诱导出序数类上的唯一全定义类函数。
其图就是 `operator.transfiniteRecursion 𝒞` 所表示的递归值关系。
-/
theoremₛ transfiniteRecursion_isClassFunctionOnOrdinals
    .. (hZF) {𝒞} (𝕀) {parameterCount} (env) (operator)
    (hOperator : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (operator.denote env)) :
    ℳ.IsClassFunctionOnOrdinals ((operator.transfiniteRecursion 𝒞).denote env) := fun α hα =>
  let ⟨v, hv⟩ := recursionValue_exists hZF 𝕀 env operator hOperator hα
  ⟨v, (Definitional.Project.Formula.denote_transfiniteRecursion_iff 𝕀 hZF.1 env operator α v).mpr hv,
   fun o ho => recursionValue_unique hZF 𝕀 env operator hOperator
     ((Definitional.Project.Formula.denote_transfiniteRecursion_iff 𝕀 hZF.1 env operator α o).mp ho) hv⟩
end ZF
end SetTheory
end YesMetaZFC