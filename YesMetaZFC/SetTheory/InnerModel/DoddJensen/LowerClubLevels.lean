import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank

/-! # 固定秩段的 club 层号收集 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_club_wit_d / dj_club_wit_m (κ F x a) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(a) ∧ ∃ Y W, Dj_iterable_d(κ,Y,W) ∧ Ra_cut_d(F,Y,W) ∧ Ja_value_d(F,a,Y) ∧ x ∈ Y⟫

/-- 在背景模型中收集实际低部见证所需的层号。 -/
theoremₛ dj_lower_club_levels_l (Z : M.Models ZF) {κ F V}
    (cover : ∀ x, M.mem x V → Dj_lower_d (ZF.modelsKP Z) x → ∃ a, Dj_club_wit_d (ZF.modelsKP Z) κ F x a) :
    let k := ZF.modelsKP Z
    ∃ I, (∀ a, M.mem a I → ∃ x, Dj_club_wit_d k κ F x a) ∧
      ∀ x, M.mem x V → Dj_lower_d k x → ∃ a, M.mem a I ∧ Dj_club_wit_d k κ F x a := by
  let k := ZF.modelsKP Z
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => F), fun _ => F⟩
  let φ : BinarySchema 2 := ⟨closedₛ dj_club_wit_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have sat x a : φ.denote ρ x a ↔ Dj_club_wit_d k κ F x a := readₛ dj_club_wit_sat_l k ..
  obtainₛ A, hA := ⟪x ∈ V | Dj_lower_d(x)⟫
  obtain_dep ⟨J, hJ⟩ := ZF.collection_exists_d Z φ ρ A (fun x hx =>
    (cover x ((hA x).mp hx).1 (((hA x).mp hx).2)).imp fun a ha => (sat x a).mpr ha)
  obtainₛ I, hI := ⟪a ∈ J | ∃ x, Dj_club_wit_d(κ, F, x, a)⟫
  refine ⟨I, fun a ha => ((hI a).mp ha).2, ?_⟩
  intro x hx hx'
  obtain_dep ⟨a, ha, read⟩ := hJ x ((hA x).mpr ⟨hx, hx'⟩)
  have wit := (sat x a).mp read
  exact ⟨a, (hI a).mpr ⟨ha, ⟨x, wit⟩⟩, wit⟩

end YesMetaZFC.SetTheory.InnerModel
