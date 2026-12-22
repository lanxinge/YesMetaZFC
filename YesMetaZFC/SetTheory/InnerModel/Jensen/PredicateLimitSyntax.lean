import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # Σ₁ 公式在直极限处的量词

展开等号和包含关系后，所需语言只有两个变量之间的原子边。
沿语法树检验每个量词，整个带量词子式都仍是过渡图所保持的公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal

inductive Pr_limit_d : {n : Nat} → Formula 1 n → Prop where
  | falsum {n} : Pr_limit_d (.falsum : Formula 1 n)
  | truth {n} : Pr_limit_d (.truth : Formula 1 n)
  | mem {n} (x y : Term n) : Pr_limit_d (.mem x y)
  | neg {n} {p : Formula 1 n} : Pr_limit_d p → Pr_limit_d (.neg p)
  | conj {n} {p q : Formula 1 n} : Pr_limit_d p → Pr_limit_d q → Pr_limit_d (.conj p q)
  | disj {n} {p q : Formula 1 n} : Pr_limit_d p → Pr_limit_d q → Pr_limit_d (.disj p q)
  | imp {n} {p q : Formula 1 n} : Pr_limit_d p → Pr_limit_d q → Pr_limit_d (.imp p q)
  | iff {n} {p q : Formula 1 n} : Pr_limit_d p → Pr_limit_d q → Pr_limit_d (.iff p q)
  | all {n} {p : Formula 1 (n+1)} :
      Pr_sigma1_d (.forallE p) → Pr_limit_d p → Pr_limit_d (.forallE p)
  | ex {n} {p : Formula 1 (n+1)} :
      Pr_sigma1_d (.existsE p) → Pr_limit_d p → Pr_limit_d (.existsE p)

theoremₛ Pr_limit_d.member {n} (x y : Term n) : Pr_limit_d (pr_mem_m x y) :=
  .conj (.mem ..) (.neg (.mem ..))

private theoremₛ pr_limit_base_l {n} {p : Formula 1 n} (d : p.IsDelta0) : Pr_limit_d (pr_base_m p) := by
  induction d with
  | falsum =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact .falsum
  | truth =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact .truth
  | mem x y =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact .member x y
  | atom r stage ts =>
    have ok := Pr_sigma1_d.bounded (Pr_delta_d.pure (.atom r stage ts))
    cases r <;> simp only [pr_base_m,source_core_l,definitions,Definitional.Formula.bind,
      Definitional.Term.bind,spred_core_l] at ok ⊢
    · exact .all ok (.iff (.member ..) (.member ..))
    · exact .all ok (.imp (.member ..) (.member ..))
  | neg _ ih => simpa only [pr_base_m,source_core_l,spred_core_l] using Pr_limit_d.neg ih
  | conj _ _ ih jh => simpa only [pr_base_m,source_core_l,spred_core_l] using Pr_limit_d.conj ih jh
  | disj _ _ ih jh => simpa only [pr_base_m,source_core_l,spred_core_l] using Pr_limit_d.disj ih jh
  | imp _ _ ih jh => simpa only [pr_base_m,source_core_l,spred_core_l] using Pr_limit_d.imp ih jh
  | iff _ _ ih jh => simpa only [pr_base_m,source_core_l,spred_core_l] using Pr_limit_d.iff ih jh
  | forallMem t d ih =>
    have ok := Pr_sigma1_d.bounded (Pr_delta_d.pure (.forallMem t d))
    simp only [Formula.forallMem,pr_base_m,source_core_l,spred_core_l] at ok ih ⊢
    exact .all ok (.imp (.member ..) ih)
  | existsMem t d ih =>
    have ok := Pr_sigma1_d.bounded (Pr_delta_d.pure (.existsMem t d))
    simp only [Formula.existsMem,pr_base_m,source_core_l,spred_core_l] at ok ih ⊢
    exact .ex ok (.conj (.member ..) ih)

theoremₛ Pr_delta_d.limit_l {n} {p : Formula 1 n} (d : Pr_delta_d p) : Pr_limit_d p := by
  induction d with
  | pure d => exact pr_limit_base_l d
  | predicate x => exact .mem x x
  | member x y => exact .member x y
  | neg _ ih => exact .neg ih
  | conj _ _ ih jh => exact .conj ih jh
  | disj _ _ ih jh => exact .disj ih jh
  | imp _ _ ih jh => exact .imp ih jh
  | iff _ _ ih jh => exact .iff ih jh
  | all s d ih => exact .all (.bounded (.all s d)) (.imp (.member ..) ih)
  | some s d ih => exact .ex (.bounded (.some s d)) (.conj (.member ..) ih)

theoremₛ Pr_sigma1_d.limit_l {n} {p : Formula 1 n} (d : Pr_sigma1_d p) : Pr_limit_d p := by
  induction d with
  | bounded h => exact h.limit_l
  | existsE h ih => exact .ex (.existsE h) ih

end YesMetaZFC.SetTheory.InnerModel
