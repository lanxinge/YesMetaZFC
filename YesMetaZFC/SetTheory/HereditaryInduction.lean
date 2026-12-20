import YesMetaZFC.SetTheory.KP.TransitiveInduction
import YesMetaZFC.Tactic.Witness.Let

/-! # 实际传递集上的遗传归纳

把可分离性质的归纳假设扩大到包含所有严格后代的传递集。特别地，若一个
子项经过若干层有序对包装，解包后仍可直接用归纳假设。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {X : M.Domain}

theoremₛ ZF.hereditary_induction_l (Z : M.Models ZF) (tr : M.TransitiveSet X)
    (P : M.Domain → Prop) (sep : ∃ A, ∀ x, M.mem x A ↔ M.mem x X ∧ P x)
    (step : ∀ x, M.mem x X → ∀ T, M.TransitiveSet T → M.MemberSubset x T →
      (∀ y, M.mem y T → M.mem y X ∧ P y) → P x) :
    ∀ x, M.mem x X → P x := by
  obtain_dep ⟨A,read⟩ := sep
  -- T 是 A 内最大的传递集。
  obtainₛ T,good := ⟪x ∈ A | ∃ U, Formula.satisfies_isTransitive_iff(U) ∧ U ⊆ A ∧ x ∈ U⟫
  have sub : M.MemberSubset T A := fun x h => ((good x).mp h).1
  have tt : M.TransitiveSet T := by
    intro x xt y yx
    obtain_dep ⟨_,U,tu,ua,xu⟩ := (good x).mp xt
    have yu := tu x xu y yx
    exact (good y).mpr ⟨ua y yu,U,tu,ua,yu⟩
  have all (x : M.Domain) (xt : M.mem x T) := (read x).mp (sub x xt)
  intro x xx
  by_cases xt : M.mem x T
  · exact (all x xt).2
  obtainₛ B,bad := ⟪y ∈ X | y ∉ T⟫
  obtain_dep ⟨y,yb,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x,(bad x).mpr ⟨xx,xt⟩⟩
  obtain ⟨yx,yt⟩ := (bad y).mp yb
  have low : M.MemberSubset y T := fun z zy =>
    Classical.byContradiction fun no => min z ((bad z).mpr ⟨tr y yx z zy,no⟩) zy
  have ya := (read y).mpr ⟨yx,step y yx T tt low all⟩
  obtainₛ U,add := ⟪T ∪ {y}⟫
  exfalso
  apply yt
  refine (good y).mpr ⟨ya,U,?_,?_,(add y).mpr (.inr rfl)⟩
  · intro z zu t tz
    apply (add t).mpr
    rcases (add z).mp zu with zt | rfl
    · exact .inl (tt z zt t tz)
    · exact .inl (low t tz)
  · intro z zu
    exact ((add z).mp zu).elim (sub z) (fun e => e.symm ▸ ya)

end YesMetaZFC.SetTheory
