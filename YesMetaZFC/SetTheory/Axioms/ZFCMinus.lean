import YesMetaZFC.SetTheory.Extension

/-! # 带全收集的 ZFC⁻

采用全分离和全收集，保留选择集公理。再添加幂集公理就恢复 ZFC。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u

inductive ZFCMinus.Axiom : Theory where
  | extensionality : Axiom Axioms.extensionality
  | emptySet : Axiom Axioms.emptySet
  | pairing : Axiom Axioms.pairing
  | union : Axiom Axioms.union
  | infinity : Axiom Axioms.infinity
  | foundation : Axiom Axioms.foundation
  | separation {n : Nat} (φ : UnarySchema n) : Axiom (Axioms.Schema.separation φ)
  | collection {n : Nat} (φ : BinarySchema n) : Axiom (Axioms.Schema.collection φ)
  | choice : Axiom Axioms.choice

abbrev ZFCMinus : Theory := ZFCMinus.Axiom

namespace ZFCMinus
variable {M : Structure.{u}}

theorem models_kp_l (h : M.Models ZFCMinus) : M.Models KP := by
  refine ⟨h.1,fun s hs => ?_⟩
  cases hs with
  | extensionality => exact h.2 _ .extensionality
  | emptySet => exact h.2 _ .emptySet
  | pairing => exact h.2 _ .pairing
  | union => exact h.2 _ .union
  | infinity => exact h.2 _ .infinity
  | foundation => exact h.2 _ .foundation
  | separation φ => exact h.2 _ (.separation φ.toUnarySchema)
  | collection φ => exact h.2 _ (.collection φ.toBinarySchema)

theorem zfc_iff_l : M.Models ZFC ↔ M.Models ZFCMinus ∧ M.SatisfiesSentence Axioms.powerSet := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun _ hs => ?_⟩,h.2 _ (.zf .powerSet)⟩
    cases hs with
    | extensionality => exact h.2 _ (.zf .extensionality)
    | emptySet => exact h.2 _ (.zf .emptySet)
    | pairing => exact h.2 _ (.zf .pairing)
    | union => exact h.2 _ (.zf .union)
    | infinity => exact h.2 _ (.zf .infinity)
    | foundation => exact h.2 _ (.zf .foundation)
    | separation φ => exact h.2 _ (.zf (.separation φ))
    | collection φ => exact h.2 _ (.zf (.collection φ))
    | choice => exact h.2 _ .choice
  · rintro ⟨h,power⟩
    refine ⟨h.1,fun _ hs => ?_⟩
    cases hs with
    | choice => exact h.2 _ .choice
    | zf z =>
      cases z with
      | extensionality => exact h.2 _ .extensionality
      | emptySet => exact h.2 _ .emptySet
      | pairing => exact h.2 _ .pairing
      | union => exact h.2 _ .union
      | infinity => exact h.2 _ .infinity
      | foundation => exact h.2 _ .foundation
      | separation φ => exact h.2 _ (.separation φ)
      | collection φ => exact h.2 _ (.collection φ)
      | powerSet => exact power

end ZFCMinus
end YesMetaZFC.SetTheory
