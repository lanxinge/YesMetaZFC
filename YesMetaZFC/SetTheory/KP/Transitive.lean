import YesMetaZFC.Model.SetTheory.KPInduction
import YesMetaZFC.SetTheory.KP.Sigma1

/-! # 完整成员归纳下的内部传递包络

逐成员收集已经存在的传递容器，取并后插入当前对象。证明在 KPi 内完成，
不经由 ZF 的 ω 递归或累积层级。
-/

namespace YesMetaZFC.SetTheory.KPi
open Definitional.Project
universe u
variable {M : Structure.{u}}

theoremₛ transitive_cover_l (hM : M.Models KPi) (x : M.Domain) :
    ∃ T, M.TransitiveSet T ∧ M.mem x T := by
  obtain ⟨hKP, hi⟩ := models_iff_l.mp hM
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => x⟩
  let φ : UnarySchema 0 := {
    code := closedₛ .existsE (.conj (Formula.isTransitive .newest) (.mem (.bound 1) .newest)) }
  have hφ y : φ.denote ρ y ↔ ∃ T, M.TransitiveSet T ∧ M.mem y T := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isTransitive_iff, Formula.satisfies_mem_iff]
    rfl
  apply (hφ x).mp (hi φ ρ ?_ x)
  intro y ih
  apply (hφ y).mpr
  let ψ : Delta0BinarySchema 0 := {
    code := closedₛ set! (y x) ⟪Trans(y) ∧ x ∈ y⟫
    delta0 := deltaₛ .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.mem _ _) }
  have hψ z T : ψ.toBinarySchema.denote ρ z T ↔ M.TransitiveSet T ∧ M.mem z T := by
    simp only [schema_eval, ψ, Formula.satisfies_conj_iff,
      Formula.satisfies_isTransitive_iff, Formula.satisfies_mem_iff]
    rfl
  obtainₛ C from KP.collection_exists_d hKP ψ ρ y (fun z hz =>
    ((hφ z).mp (ih z hz)).imp (fun T hT => (hψ z T).mpr hT))
  letₛ D := ⟪T ∈ C | Trans(T)⟫ via₀ hKP
  letₛ U := ⟪⋃D⟫
  have hu : M.TransitiveSet U := by
    rintro a ha b hb
    obtain_dep ⟨T, hT, ha⟩ := (hU a).mp ha
    exact (hU b).mpr ⟨T, hT, ((hD T).mp hT).2 a ha b hb⟩
  have hy : M.MemberSubset y U := by
    intro z hz
    obtain_dep ⟨T, hT, hzT⟩ := hC z hz
    obtain ⟨ht, hzT⟩ := (hψ z T).mp hzT
    exact (hU z).mpr ⟨T, (hD T).mpr ⟨hT, ht⟩, hzT⟩
  obtainₛ T, hT := ⟪U ∪ {y}⟫
  refine ⟨T, ?_, (hT y).mpr (Or.inr rfl)⟩
  intro a ha b hb
  rcases (hT a).mp ha with ha | rfl
  · exact (hT b).mpr (Or.inl (hu a ha b hb))
  · balance [hT]

end YesMetaZFC.SetTheory.KPi
