import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded

/-! # 相对 Jensen 层中的有界分离

每个参数都在某一内部传递微层中，有限多个这样的界可在原层内合并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ja_transitive_enclosure_l (Z : M.Models ZF) {A a X x : M.Domain}
    (h : Ja_value_d A a X) (hx : M.mem x X) :
    ∃ T, M.mem T X ∧ M.TransitiveSet T ∧ M.mem x T := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l K
  obtain_dep ⟨b, hb, B, hB, Y, hY, hx⟩ := (ja_value_equation_l K h x).mp hx
  obtain_dep ⟨_, _, _, _, _, inside, _, union⟩ := ja_step_finite_l Z hw (ja_value_trans_l K hB) hY
  obtain_dep ⟨i, T, hi, hxT⟩ := (union x).mp hx
  exact ⟨T, (ja_value_equation_l K h T).mpr ⟨b, hb, B, hB, Y, hY, (inside i T hi).1⟩,
    (inside i T hi).2, hxT⟩

theorem ja_separation_l (Z : M.Models ZF) {A a X D : M.Domain} (oa : M.IsOrdinal a)
    (h : Ja_value_d A a X) (hD : M.mem D X) {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    (hρ : ∀ i, M.mem (ρ.bound i) X) :
    ∃ E, M.mem E X ∧ ∀ x, M.mem x E ↔ M.mem x D ∧ φ.toUnarySchema.denote ρ x := by
  let K := ZF.models_kpi_l Z
  have c := (ja_value_closed_l K oa h).1
  obtain_dep ⟨T, hT, tT, hDT⟩ := ja_transitive_enclosure_l Z h hD
  obtain_dep ⟨B, hB, tB, hTB, hL⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) c hT tT
    (List.ofFn ρ.bound) (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ja_transitive_enclosure_l Z h (hρ i))
  exact rd_separation_l (ZF.modelsKP Z) c (ja_value_trans_l K h) hB tB φ ρ
    (fun i => hL _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) (hTB D hDT)

end YesMetaZFC.SetTheory.InnerModel
