import YesMetaZFC.SetTheory.Ideal.ClubSquareBlend
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 分开末尾 ω 块与共尾的 ω 型点 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 在 b+ω 上，自然数余数按原顺序给出共尾 ω 列。 -/
theorem oc_add_omega_cf_l (Z : M.Models ZF) {ω a b} (hw : M.IsOmega ω)
    (ao : M.IsOrdinal a) (sum : M.IsOrdinalAddition I b a ω) : M.IsCofinality I ω b := by
  let kp := ZF.modelsKP Z
  let wo := hw.isOrdinal kp
  have bl := (ZF.ordinalAddition_isNormalOrdinalFunction Z I ao).limit_value (hw.isLimitOrdinal kp) sum
  obtain ⟨R,r,bu⟩ := (ZF.ordinalAddition_limit_iff Z I (hw.isLimitOrdinal kp)).mp sum
  let φ : BinarySchema 1 := {code := closedₛ Formula.isOrdinalAddition 𝒞 .newest (.bound 2) (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have sat n x : φ.denote ρ n x ↔ M.IsOrdinalAddition I x a n := readₛ Formula.satisfies_isOrdinalAddition_iff I Z.1 ..
  obtain ⟨f,ff,fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := R)
    (fun n nw => (ZF.ordinalAddition_existsUnique Z I a (wo.mem nw)).imp fun x h => (sat n x).mpr h.1)
    (fun n nw x y hx hy => by
      obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z I a (wo.mem nw)
      exact (un x ((sat n x).mp hx)).trans (un y ((sat n y).mp hy)).symm)
    (fun n x nw h => (r x).mpr ⟨n,nw,(sat n x).mp h⟩)
  have read n x := (fr n x).trans (and_congr_right fun _ => sat n x)
  have rr : M.IsRangeOf I R f := fun x => (r x).trans (exists_congr fun n => (read n x).symm)
  have ord : M.IsOrdinalValuedSequence I f ω := ⟨⟨wo,ff.1,ff.2.1⟩,fun n nw x nx =>
    ZF.ordinalAddition_isOrdinal Z I ao (wo.mem nw) ((read n x).mp nx).2⟩
  refine (ZF.cf_omega_iff_l I Z hw).mpr ⟨f,bl,⟨ord,?_⟩,⟨bl.1,ord,R,rr,bu⟩,?_⟩
  · exact fun i iw j jw ij x y ix jy => ZF.ordinalAddition_isIncreasingOnOrdinals Z I ao i j
      (wo.mem iw) (wo.mem jw) ij x y ((read i x).mp ix).2 ((read j y).mp jy).2
  · exact fun i iw x ix => (ZF.ordinalAddition_mem_iff Z I wo sum).mpr (Or.inr ⟨i,iw,((read i x).mp ix).2⟩)

/-- 若极限序数没有末尾 ω 块，则共尾度为 ω 的点在其中无界。 -/
theorem oc_omega_tail_cases_l (Z : M.Models ZF) {ω α} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) :
    (∃ b, M.mem b α ∧ ((∀ x, ¬ M.mem x b) ∨ M.IsLimitOrdinal b) ∧ M.IsOrdinalAddition I α b ω) ∨
      ∀ x, M.mem x α → ∃ y, M.mem y α ∧ M.mem x y ∧ M.IsCofinality I ω y := by
  classical
  let kp := ZF.modelsKP Z
  let wo := hw.isOrdinal kp
  by_cases h : ∃ b, M.mem b α ∧ ((∀ x, ¬ M.mem x b) ∨ M.IsLimitOrdinal b) ∧ M.IsOrdinalAddition I α b ω
  · exact Or.inl h
  right
  intro x xα
  obtain ⟨b,bx,tag,kind,un⟩ := oc_omega_floor_l I Z hw (lim.1.mem xα)
  have bα := tag.elim (fun e => e.symm ▸ xα) (lim.1.transitive x xα b)
  obtain ⟨y,by',_⟩ := ZF.ordinalAddition_existsUnique Z I b wo
  have yo := ZF.ordinalAddition_isOrdinal Z I (lim.1.mem bα) wo by'
  have ys : M.MemberSubset y α := by
    intro a ay
    rcases (ZF.ordinalAddition_mem_iff Z I wo by').mp ay with ab | ⟨i,iw,ai⟩
    · balance [lim.1.transitive]
    · balance [ZF.oa_finite_bound_l]
  have yα : M.mem y α := by
    rcases KP.ordinal_trichotomy_l kp yo lim.1 with eq | lt | gt
    · exact (h ⟨b,bα,kind,eq ▸ by'⟩).elim
    · exact lt
    · exact (KP.mem_irrefl_d kp α (ys α gt)).elim
  obtain ⟨n,nw,j,jo,bj,xn⟩ := bx
  exact ⟨y,yα,(ZF.ordinalAddition_mem_iff Z I wo by').mpr (Or.inr ⟨n,nw,xn⟩),
    oc_add_omega_cf_l I Z hw (lim.1.mem bα) by'⟩

end YesMetaZFC.SetTheory.Ideal
