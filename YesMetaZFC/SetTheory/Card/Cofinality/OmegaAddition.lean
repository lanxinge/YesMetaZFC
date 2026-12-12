import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 不可数共尾性以下的 τ+ω

先对内部自然数证明 τ+n 仍在给定极限序数以下，再实际构造加法值域。
短序列有界性控制其并；这里只需要不可数共尾性，不需要强极限性。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
include hZF

theorem oa_finite_bound_l {ω δ τ n x : M.Domain} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hτ : M.mem τ δ) (hn : M.mem n ω) (hx : M.IsOrdinalAddition I x τ n) : M.mem x δ := by
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (Formula.isOrdinalAddition 𝒞 .newest (.bound 2) (.bound 1))
    (.mem .newest (.bound 3))) }
  let ρ : Env M 2 := ⟨Fin.cases τ (fun _ => δ), fun _ => τ⟩
  have sat k : φ.denote ρ k ↔ ∀ y, M.IsOrdinalAddition I y τ k → M.mem y δ := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isOrdinalAddition_iff I hZF.1, Formula.satisfies_mem_iff]
    rfl
  have all : ∀ k, M.mem k ω → φ.denote ρ k := by
    apply hω.induction _ (ZF.separation_exists_d hZF φ ρ ω)
    · intro e he
      exact (sat e).mpr (fun y hy => ((ordinalAddition_zero_iff hZF I he).mp hy).symm ▸ hτ)
    · intro k hk ih l hs
      apply (sat l).mpr
      intro y hy
      obtain_dep ⟨a, ha, next⟩ := (ordinalAddition_successor_iff hZF I (hω.members_areOrdinals (ZF.modelsKP hZF) k hk) hs).mp hy
      have haδ := (sat k).mp ih a ha
      obtain_dep ⟨c, hc, hac⟩ := hδ.2.2 a haδ
      apply ordinal_down_l (modelsKP hZF) (KP.successor_isOrdinal (modelsKP hZF) (hδ.1.mem haδ) next) hδ.1
        (b := c) (fun v hv => ?_) hc
      exact ((next v).mp hv).elim ((hδ.1.mem hc).transitive a hac v)
        (fun eq => (hZF.1.eq_of_same_members v a eq).symm ▸ hac)
  exact (sat n).mp (all n hn) x hx

private theorem oa_omega_range_bound_l {ω δ τ : M.Domain} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (bounded : ∀ f R, M.IsSetFunctionFromTo I f ω δ → M.IsRangeOf I R f → M.IsBoundedSubsetOfOrdinal R δ)
    (hτ : M.mem τ δ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η := by
  obtain_dep ⟨ℓ, sum, _⟩ := ordinalAddition_existsUnique hZF I τ (hω.isOrdinal (ZF.modelsKP hZF))
  have limit := (ordinalAddition_isNormalOrdinalFunction hZF I (hδ.1.mem hτ)).limit_value (hω.isLimitOrdinal (ZF.modelsKP hZF)) sum
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have hτℓ := (ordinalAddition_mem_iff hZF I (hω.isOrdinal (ZF.modelsKP hZF)) sum).mpr
    (Or.inr ⟨e, heω, (ordinalAddition_zero_iff hZF I he).mpr rfl⟩)
  let φ : BinarySchema 1 := { code := closedₛ Formula.isOrdinalAddition 𝒞 .newest (.bound 2) (.bound 1) }
  let ρ : Env M 1 := ⟨fun _ => τ, fun _ => τ⟩
  have sat i x : φ.denote ρ i x ↔ M.IsOrdinalAddition I x τ i := readₛ Formula.satisfies_isOrdinalAddition_iff I hZF.1 ..
  obtain_dep ⟨f, ff, graph⟩ := exists_setFunctionFromTo_of_denote hZF I φ ρ (source := ω) (target := δ)
    (fun i hi => (ordinalAddition_existsUnique hZF I τ (hω.members_areOrdinals (ZF.modelsKP hZF) i hi)).imp fun x hx => (sat i x).mpr hx.1)
    (fun i hi x y hx hy => by
      obtain_dep ⟨a, _, unique⟩ := ordinalAddition_existsUnique hZF I τ (hω.members_areOrdinals (ZF.modelsKP hZF) i hi)
      exact (unique x ((sat i x).mp hx)).trans (unique y ((sat i y).mp hy)).symm)
    (fun i x hi hx => oa_finite_bound_l hZF I hω hδ hτ hi ((sat i x).mp hx))
  obtain ⟨R, range⟩ := exists_range_of_setFunction hZF I ff.1 ff.2.1
  obtain_dep ⟨β, hβ, bound⟩ := (bounded f R ff range).exists_bound
  obtain_dep ⟨T, values, union⟩ := (ordinalAddition_limit_iff hZF I (hω.isLimitOrdinal (ZF.modelsKP hZF))).mp sum
  refine_pack ⟨ℓ, sum, limit, hτℓ, ?_, ?_⟩
  · apply ordinal_down_l (modelsKP hZF) limit.1 hδ.1 (b := β) (fun x hx => ?_) hβ
    obtain_dep ⟨v, hv, hxv⟩ := (union x).mp hx
    obtain_dep ⟨i, hi, add⟩ := (values v).mp hv
    have hvR := (range v).mpr ⟨i, (graph i v).mpr ⟨hi, (sat i v).mpr add⟩⟩
    exact (bound v hvR).elim (fun eq => eq ▸ hxv) ((hδ.1.mem hβ).transitive v · x hxv)
  · intro η hη hτη x hx
    rcases (ordinalAddition_mem_iff hZF I (hω.isOrdinal (modelsKP hZF)) sum).mp hx with hx | ⟨i,hi,add⟩
    · balance [hη.1.transitive]
    · balance [oa_finite_bound_l]

/-- 可数子集有界足以使每个 τ+ω 仍在给定序数以下。 -/
theorem oa_omega_countable_bound_l {ω δ τ : M.Domain} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (bounded : ∀ R, M.MemberSubset R δ → M.CardinalLessOrEqual I R ω → M.IsBoundedSubsetOfOrdinal R δ)
    (hτ : M.mem τ δ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η := by
  refine_balance [oa_omega_range_bound_l]
  intro f R ff range
  have sub x (hx : M.mem x R) : M.mem x δ :=
    ((range x).mp hx).elim fun i e => ff.output_mem_of_pairMember e
  have fR : M.IsSetFunctionFromTo I f ω R :=
    ⟨ff.1,ff.2.1,fun i hi => (ff.2.2 i hi).imp fun r e => ⟨(range r).mpr ⟨i,e.2⟩,e.2⟩⟩
  have cnt := ordinal_image_bound_l I hZF (hω.isOrdinal (ZF.modelsKP hZF))
    (exists_inclusionInjection hZF I (fun _ => id)) fR
    (fun r hr => ((range r).mp hr).imp fun i e => ⟨ff.input_mem_of_pairMember e,e⟩)
  exact bounded R sub cnt

theorem oa_omega_bound_l {ω δ χ τ : M.Domain} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hχ : M.IsCofinality I χ δ) (hwχ : M.mem ω χ) (hτ : M.mem τ δ) :
    ∃ ℓ, M.IsOrdinalAddition I ℓ τ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem τ ℓ ∧ M.mem ℓ δ ∧
      ∀ η, M.IsLimitOrdinal η → M.mem τ η → M.MemberSubset ℓ η :=
  oa_omega_range_bound_l hZF I hω hδ (fun _ _ f r => hχ.range_bounded_of_domain_mem hZF I hwχ f r) hτ

/-- 序数 τ+ω 实际分解成 τ 及自然数加法的值域，两者可用同一无限基数编号。 -/
theorem oa_omega_size_l {ω τ ℓ ν : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω ν) (size : M.CardinalLessOrEqual I τ ν) (sum : M.IsOrdinalAddition I ℓ τ ω) :
    M.CardinalLessOrEqual I ℓ ν := by
  let kp := ZF.modelsKP hZF
  let φ : BinarySchema 1 := {code := closedₛ Formula.isOrdinalAddition 𝒞 .newest (.bound 2) (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => τ,fun _ => τ⟩
  have sat i a : φ.denote ρ i a ↔ M.IsOrdinalAddition I a τ i :=
    readₛ Formula.satisfies_isOrdinalAddition_iff I hZF.1 ..
  have ow := hw.isOrdinal kp
  obtain_dep ⟨f,ff,read⟩ := exists_setFunctionFromTo_of_denote hZF I φ ρ (source := ω) (target := ℓ)
    (fun i hi => (ordinalAddition_existsUnique hZF I τ (ow.mem hi)).imp fun a h => (sat i a).mpr h.1)
    (fun i hi a b ha hb => by
      obtain_dep ⟨v,_,he⟩ := ordinalAddition_existsUnique hZF I τ (ow.mem hi)
      exact (he a ((sat i a).mp ha)).trans (he b ((sat i b).mp hb)).symm)
    (fun i a hi ha => (ordinalAddition_mem_iff hZF I ow sum).mpr (.inr ⟨i,hi,(sat i a).mp ha⟩))
  obtain ⟨A,range⟩ := exists_range_of_setFunction hZF I ff.1 ff.2.1
  have fA : M.IsSetFunctionFromTo I f ω A := ⟨ff.1,ff.2.1,fun i hi =>
    (ff.2.2 i hi).imp fun y hy => ⟨(range y).mpr ⟨i,hy.2⟩,hy.2⟩⟩
  have small := ordinal_image_bound_l I hZF inf.1.1 inf.2 fA (fun y hy =>
    ((range y).mp hy).imp fun i h => ⟨ff.input_mem_of_pairMember h,h⟩)
  have union y : M.mem y ℓ ↔ M.mem y τ ∨ M.mem y A :=
    (ordinalAddition_mem_iff hZF I ow sum).trans (or_congr_right
      ⟨fun ⟨i,hi,h⟩ => (range y).mpr ⟨i,(read i y).mpr ⟨hi,(sat i y).mpr h⟩⟩,
        fun hy => ((range y).mp hy).imp fun i h => ⟨ff.input_mem_of_pairMember h,(sat i y).mp ((read i y).mp h).2⟩⟩)
  balance [infinite_union_two_l]

end YesMetaZFC.SetTheory.ZF
