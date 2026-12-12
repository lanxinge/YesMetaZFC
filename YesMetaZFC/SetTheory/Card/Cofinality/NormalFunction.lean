import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal

/-! # 正规函数在极限指标处的内部共尾列 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 正规函数在极限指标下的整个限制是其极限值中的严格递增共尾列。 -/
theorem ZF.normal_cofinal_l (Z : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n)
    (normal : M.IsNormalOrdinalFunction (φ.denote ρ)) {α β}
    (lim : M.IsLimitOrdinal α) (value : φ.denote ρ α β) :
    ∃ f, M.IsCofinalOrdinalSequence I f α β ∧
      ∀ i b, M.PairMember I i b f ↔ M.mem i α ∧ φ.denote ρ i b := by
  obtain ⟨R, rr, un⟩ := normal.2.2 α β ⟨lim, value⟩
  obtain ⟨f, ff, fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := α) (target := R)
    (fun i hi => (normal.1.1 i (lim.1.mem hi)).imp fun _ h => h.1)
    (fun i hi a b ha hb => by
      obtain ⟨_, _, unique⟩ := normal.1.1 i (lim.1.mem hi)
      exact (unique a ha).trans (unique b hb).symm)
    (fun i b hi ib => (rr b).mpr ⟨i, hi, ib⟩)
  have rf : M.IsRangeOf I R f := fun b => (rr b).trans (exists_congr fun i => (fr i b).symm)
  have ol : M.IsOrdinalValuedSequence I f α := ⟨⟨lim.1, ff.1, ff.2.1⟩, fun i hi b ib =>
    normal.1.2 i b (lim.1.mem hi) ((fr i b).mp ib).2⟩
  have bl := normal.limit_value lim value
  refine ⟨f, ⟨bl, ⟨ol, fun i hi j hj ij a b ia jb =>
    normal.2.1 i j (lim.1.mem hi) (lim.1.mem hj) ij a b ((fr i a).mp ia).2 ((fr j b).mp jb).2⟩,
    ⟨bl.1, ol, R, rf, un⟩, ?_⟩, fr⟩
  intro i hi b ib
  obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
  obtain ⟨c, cr, jc⟩ := ff.2.2 j hj
  exact (un b).mpr ⟨c, cr, normal.2.1 i j (lim.1.mem hi) (lim.1.mem hj) ij b c
    ((fr i b).mp ib).2 ((fr j c).mp jc).2⟩

/-- 在每个极限指标处，整张 Aleph 表共尾。 -/
theorem ZF.aleph_limit_cofinal_l (Z : M.Models ZF) {ω α β} (wc : M.IsCardinal I ω)
    (lim : M.IsLimitOrdinal α) (aleph : M.IsAlephNumber I ω α β) :
    ∃ f, M.IsCofinalOrdinalSequence I f α β ∧
      ∀ i b, M.PairMember I i b f ↔ M.mem i α ∧ M.IsAlephNumber I ω i b := by
  let φ := BinarySchema.aleph 𝒞
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have rel : φ.denote ρ = fun i b => M.IsAlephNumber I ω i b :=
    funext fun i => funext fun b => propext (BinarySchema.denote_aleph_iff I Z.1 ρ i b)
  have normal : M.IsNormalOrdinalFunction (φ.denote ρ) := by
    rw [rel]
    exact ZF.aleph_isNormalOrdinalFunction Z I wc
  simpa only [rel] using ZF.normal_cofinal_l I Z φ ρ normal lim
    (show φ.denote ρ α β from rel.symm ▸ aleph)

/-- 对任意固定左项，极限和的右项提供共尾序列。 -/
theorem ZF.ordinal_add_limit_cofinal_l (Z : M.Models ZF) {a b c} (ao : M.IsOrdinal a)
    (lim : M.IsLimitOrdinal b) (add : M.IsOrdinalAddition I c a b) :
    M.HasCofinalOrdinalSequence I b c := by
  let φ := BinarySchema.ordinalAddition 𝒞
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have rel : φ.denote ρ = fun i v => M.IsOrdinalAddition I v a i :=
    funext fun i => funext fun v => propext (BinarySchema.denote_ordinalAddition_iff I Z.1 ρ i v)
  have normal : M.IsNormalOrdinalFunction (φ.denote ρ) := by
    rw [rel]
    exact ZF.ordinalAddition_isNormalOrdinalFunction Z I ao
  obtain ⟨f, cof, _⟩ := ZF.normal_cofinal_l I Z φ ρ normal lim
    (show φ.denote ρ b c from rel.symm ▸ add)
  exact ⟨f, cof⟩

end YesMetaZFC.SetTheory
