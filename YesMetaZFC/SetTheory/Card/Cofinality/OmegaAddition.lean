import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 不可数共尾性以下的 τ+ω

先对内部自然数证明 τ+n 仍在给定极限序数以下，再实际构造加法值域。
短序列有界性控制其并；这里只需要不可数共尾性，不需要强极限性。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
include hZF

theoremₛ oa_finite_bound_l {ω δ τ n x} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hτ : M.mem τ δ) (hn : M.mem n ω) (hx : M.IsOrdinalAddition I x τ n) : M.mem x δ := by
  have all : ∀ k, M.mem k ω → ∀ y, M.IsOrdinalAddition I y τ k → M.mem y δ := by
    apply hω.induction (fun k => ∀ y, M.IsOrdinalAddition I y τ k → M.mem y δ)
    · letₛ D := ⟪k ∈ ω | ∀ y, ordAdd(y, τ, k) → y ∈ δ⟫ using I
      exact ⟨D, hD⟩
    · exact fun _ he y hy => ((ordinalAddition_zero_iff hZF I he).mp hy).symm ▸ hτ
    · intro k hk ih l hs y hy
      obtain_dep ⟨a, ha, next⟩ :=
        (ordinalAddition_successor_iff hZF I (hω.members_areOrdinals (ZF.modelsKP hZF) k hk) hs).mp hy
      have haδ := ih a ha
      obtain_dep ⟨c, hc, hac⟩ := hδ.2.2 a haδ
      refine ordinal_down_l (modelsKP hZF) (KP.successor_isOrdinal (modelsKP hZF) (hδ.1.mem haδ) next) hδ.1
        (fun v hv => ((next v).mp hv).elim ((hδ.1.mem hc).transitive a hac v)
          (fun eq => (hZF.1.eq_of_same_members v a eq).symm ▸ hac)) hc
  exact all n hn x hx

/-- 由 `ω` 上集合函数的值域直接给出基数上界。 -/
private theorem oa_range_cardinal_le {ω B f R κ} (hκ : M.IsOrdinal κ)
    (hle : M.CardinalLessOrEqual I ω κ) (ff : M.IsSetFunctionFromTo I f ω B) (range : M.IsRangeOf I R f) :
    M.CardinalLessOrEqual I R κ :=
  ordinal_image_bound_l I hZF hκ hle
    ⟨ff.1, ff.2.1, fun i hi => (ff.2.2 i hi).imp fun r e => ⟨(range r).mpr ⟨i, e.2⟩, e.2⟩⟩
    (fun r hr => ((range r).mp hr).imp fun _ e => ⟨ff.input_mem_of_pairMember e, e⟩)

private theoremₛ oa_omega_range_bound_l .. (hω hδ)
    (bounded : ∀ f R, M.IsSetFunctionFromTo I f ω δ → M.IsRangeOf I R f → M.IsBoundedSubsetOfOrdinal R δ)
    (hτ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η := by
  let kp := ZF.modelsKP hZF
  have ow := hω.isOrdinal kp
  obtain_dep ⟨ℓ, sum, _⟩ := ordinalAddition_existsUnique hZF I τ ow
  have limit := (ordinalAddition_isNormalOrdinalFunction hZF I (hδ.1.mem hτ)).limit_value (hω.isLimitOrdinal kp) sum
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have hτℓ := (ordinalAddition_mem_iff hZF I ow sum).mpr
    (Or.inr ⟨e, heω, (ordinalAddition_zero_iff hZF I he).mpr rfl⟩)
  letₛ (point) f := ⟪i ∈ ω ↦ x ∈ δ | ordAdd(x, τ, i)⟫ using I with ff, graph
  case value =>
    intro i hi
    obtain_dep ⟨x, hx, uniq⟩ := ordinalAddition_existsUnique hZF I τ (hω.members_areOrdinals kp i hi)
    exact ⟨x, oa_finite_bound_l hZF I hω hδ hτ hi hx, hx, fun y hy => (uniq y hy).symm⟩
  letₛ R := ⟪ranₛ(f)⟫ with range
  obtain_dep ⟨β, hβ, bound⟩ := (bounded f R ff range).exists_bound
  obtain_dep ⟨T, values, union⟩ := (ordinalAddition_limit_iff hZF I (hω.isLimitOrdinal kp)).mp sum
  refine_pack ⟨ℓ, sum, limit, hτℓ, ?_, ?_⟩
  · refine ordinal_down_l kp limit.1 hδ.1 (fun x hx => ?_) hβ
    obtain_dep ⟨v, hv, hxv⟩ := (union x).mp hx
    obtain_dep ⟨i, hi, add⟩ := (values v).mp hv
    have hvR := (range v).mpr ⟨i, (graph i v).mpr ⟨hi, add⟩⟩
    exact (bound v hvR).elim (fun eq => eq ▸ hxv) ((hδ.1.mem hβ).transitive v · x hxv)
  · intro η hη hτη x hx
    rcases (ordinalAddition_mem_iff hZF I ow sum).mp hx with hx | ⟨_, _, _⟩
    · balance [hη.1.transitive]
    · balance [oa_finite_bound_l]

/-- 可数子集有界足以使每个 τ+ω 仍在给定序数以下。 -/
theoremₛ oa_omega_countable_bound_l .. (hω hδ)
    (bounded : ∀ R, M.MemberSubset R δ → M.CardinalLessOrEqual I R ω → M.IsBoundedSubsetOfOrdinal R δ)
    (hτ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η := by
  refine_balance [oa_omega_range_bound_l]
  intro f R ff range
  exact bounded R (fun x hx => ((range x).mp hx).elim fun _ e => ff.output_mem_of_pairMember e)
    (oa_range_cardinal_le hZF I (hω.isOrdinal (ZF.modelsKP hZF)) (exists_inclusionInjection hZF I (fun _ => id)) ff range)

theoremₛ oa_omega_bound_l {ω δ χ τ} (hω hδ)
    (hχ : M.IsCofinality I χ δ) (hwχ : M.mem ω χ) (hτ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η :=
  oa_omega_range_bound_l hZF I hω hδ (fun _ _ f r => hχ.range_bounded_of_domain_mem hZF I hwχ f r) hτ

/-- 序数 τ+ω 实际分解成 τ 及自然数加法的值域，两者可用同一无限基数编号。 -/
theoremₛ oa_omega_size_l {ω τ ℓ ν} (hw)
    (inf : M.IsInfiniteCardinal I ω ν) (size : M.CardinalLessOrEqual I τ ν) (sum : M.IsOrdinalAddition I ℓ τ ω) :
    M.CardinalLessOrEqual I ℓ ν := by
  let kp := ZF.modelsKP hZF
  have ow := hw.isOrdinal kp
  letₛ (point) f := ⟪i ∈ ω ↦ a ∈ ℓ | ordAdd(a, τ, i)⟫ using I with ff, read
  case value =>
    intro i hi
    obtain_dep ⟨a, ha, uniq⟩ := ordinalAddition_existsUnique hZF I τ (ow.mem hi)
    exact ⟨a, (ordinalAddition_mem_iff hZF I ow sum).mpr (.inr ⟨i, hi, ha⟩), ha, fun b hb => (uniq b hb).symm⟩
  letₛ A := ⟪ranₛ(f)⟫ with range
  have small := oa_range_cardinal_le hZF I inf.1.1 inf.2 ff range
  have union y : M.mem y ℓ ↔ M.mem y τ ∨ M.mem y A :=
    (ordinalAddition_mem_iff hZF I ow sum).trans (or_congr_right
      ⟨fun ⟨i, hi, h⟩ => (range y).mpr ⟨i, (read i y).mpr ⟨hi, h⟩⟩,
        fun hy => ((range y).mp hy).imp fun i h => ⟨ff.input_mem_of_pairMember h, ((read i y).mp h).2⟩⟩)
  balance [infinite_union_two_l]

end YesMetaZFC.SetTheory.ZF
