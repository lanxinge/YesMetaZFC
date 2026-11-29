import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementaryWitness

/-! # 评价参数的实际函数代表

背景集合选择逐坐标选取原壳内的真实函数，得到一张外部赋值图。这里不声称
整张 ω 赋值属于 X；完整内部初等性本来就量化所有这样的实际赋值。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)
include hZFC

theorem mh_representatives_l {κ H X α Y D f : M.Domain} (eval : Mh_eval_d κ H X α Y)
    (params : Fn0_d D Y f) : ∃ g, Fn0_d D X g ∧ ∀ i a, Rd_entry_d i a g →
      Fn0_d κ H a ∧ ∀ y, Rd_entry_d i y f → Rd_entry_d α y a := by
  let ρ : Env M 4 := ⟨Fin.cases α (Fin.cases f (Fin.cases H (fun _ => κ))), fun _ => H⟩
  let φ : BinarySchema 4 := {
    body := .conj (fn0_m (.bound 5) (.bound 4) .newest)
      (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 3) .newest (.bound 1)))) }
  have read i a : φ.denote ρ i a ↔ Fn0_d κ H a ∧ ∃ y, Rd_entry_d i y f ∧ Rd_entry_d α y a := by
    simp only [φ, BinarySchema.denote, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      fn0_sat_l hZF.1, rd_entry0_sat_l hZF.1]
    rfl
  obtain ⟨g, fn, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := D) (Y := X) (fun i hi => by
    obtain ⟨y, hy, hiy⟩ := params.2.1 i hi
    obtain ⟨a, ha, fn, value⟩ := (eval y).mp hy
    exact ⟨a, ha, (read i a).mpr ⟨fn, y, hiy, value⟩⟩)
  refine ⟨g, fn0_of_function_l (ZF.modelsKP hZF) fn, fun i a hia => ?_⟩
  obtain ⟨fa, y, hiy, hay⟩ := (read i a).mp (select i a hia)
  exact ⟨fa, fun z hiz => (fn0_function_l (ZF.modelsKP hZF) params).1.2 i y z hiy hiz ▸ hay⟩

end YesMetaZFC.SetTheory.LargeCardinal
