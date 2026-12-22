import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 将层内函数的值限制到指定的非空集合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 只替换越界值，给定值域内的函数值原样保留。 -/
theoremₛ ja_retarget_l (Z : M.Models ZF) {U a X D Y f}
    (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (dx : M.mem D X) (yx : M.mem Y X)
    (ne : ∃ y, M.mem y Y) (fx : M.mem f X) (fn : Fn0_d D X f) :
    ∃ g, M.mem g X ∧ Fn0_d D Y g ∧ ∀ i, M.mem i D → ∀ v, M.mem v Y → Rd_entry_d i v f → Rd_entry_d i v g := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨d, dy⟩ := ne
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ set! (x u z R) ⟪∀ y ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R) → y = u⟫
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ := envₛ[Y, f]
  have read v i : φ.denote ρ v i ↔ ∀ w, M.mem w Y → Rd_entry_d i w f → w = v := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g, gx, fg, choose⟩ := ja_uniform_l Z oa lx dx yx φ ρ (by rowₛ) (by
      intro i id'
      chaseₛ [fn] at i as ⟨v, _, iv⟩
      by_cases vy : M.mem v Y
      · exact ⟨v, vy, (read v i).mpr fun w _ iw => (fn0_function_l k fn).1.2 i w v iw iv⟩
      · exact ⟨d, dy, (read d i).mpr fun w wy iw =>
          (vy ((fn0_function_l k fn).1.2 i w v iw iv ▸ wy)).elim⟩)
  refine ⟨g, gx, fg, fun i hi w wy iw => ?_⟩
  chaseₛ

end YesMetaZFC.SetTheory.InnerModel
