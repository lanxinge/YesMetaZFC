import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubRow
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureEnumeration

/-! # 正则性给出候选行与反例的两个统一界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ X U F P f : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (e : Extensional M)
private set_predicate Dj_section_d / dj_section_m (κ Q h P U f j t i) in M using e :=
  ⟪∃ r ∈ P, rd_entry0_sat_l(r,i,f) ∧ (∀ x ∈ P, Dj_row_d(κ,Q,h,r,x) → x ∈ U) ∧
    ∀ y, rd_entry0_sat_l(t,y,j) → ∀ x ∈ y, x ∈ U → Dj_row_d(κ,Q,h,r,x)⟫

private set_predicate Dj_bad_line_d / dj_bad_line_m (κ Q h P U f i v) in M using e :=
  ⟪∀ r ∈ P, rd_entry0_sat_l(r,i,f) →
    (∃ x ∈ P, Dj_row_d(κ,Q,h,r,x) ∧ x ∉ U) →
      ∃ x ∈ P, Dj_row_d(κ,Q,h,r,x) ∧ x ∉ U ∧ rd_entry0_sat_l(x,v,f)⟫
end

variable {Q h : M.Domain} (reg : M.IsRegularCardinal I κ)
  (inj : M.IsSetInjectionFromTo I f P κ)
include reg inj

/-- 大层是较小源层的共尾像。每个源元素只需一个编号，所有这些编号在 κ 内有界。 -/
theoremₛ dj_section_bound_l {A j} (st : Dj_stage_d κ X U)
    (pow : ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ M.mem x X)
    (ux : M.MemberSubset U X) (en : Ra_enumerable_d κ X)
    (mk : M.mem μ κ) (size : M.CardinalLessOrEqual I A μ) (fn : Fn0_d A X j) (cof : Ra_cofinal_d X j)
    (sq : M.IsCartesianProduct I Q κ κ) (pair : M.IsSetInjectionFromTo I h Q κ)
    (qx : M.mem Q X) (hx : M.mem h X) :
    ∃ γ, M.mem γ κ ∧ ∀ x, M.mem x U → ∃ r i, M.mem r P ∧ Rd_entry_d r i f ∧ M.mem i γ ∧
      Dj_row_d κ Q h r x ∧ ∀ y, M.mem y P → Dj_row_d κ Q h r y → M.mem y U := by
  let φ : BinarySchema 7 := ⟨closedₛ dj_section_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun n => [κ,Q,h,P,U,f,j].get n, fun _ => U⟩
  have read t i : φ.denote ρ t i ↔ Dj_section_d κ Q h P U f j t i := readₛ dj_section_sat_l Z.1 ..
  obtain_dep ⟨g, fg, choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := A) (Y := κ) (by
    intro t ta
    obtain_dep ⟨z, zx, tz⟩ := fn.2.1 t ta
    obtain_dep ⟨r, rx, rk, pos, all⟩ := st.row_l C en sq pair qx hx zx
    have rp := (pow r).mpr ⟨rk, rx⟩
    obtain_dep ⟨i, ik, ri⟩ := inj.1.2.2 r rp
    refine ⟨i, ik, (read t i).mpr ⟨r, rp, ri, fun y yp => all y ((pow y).mp yp).1, ?_⟩⟩
    intro y ty
    exact (fn0_function_l k fn).1.2 t z y tz ty ▸ pos)
  obtain_dep ⟨γ, gk, bound⟩ := ZF.ord_range_bound_l I Z reg mk size fg
  refine ⟨γ, gk, fun x xu => ?_⟩
  obtain_dep ⟨t, y, ty, xy⟩ := cof x (ux x xu)
  obtain_dep ⟨i, ig, ti⟩ := bound.2.2 t (fn.bound_l ty).1
  obtain_dep ⟨r, rp, ri, all, hit⟩ := (read t i).mp (choose t i ti)
  exact ⟨r, i, rp, ri, ig, hit y ty x xy xu, all⟩

/-- 对有界批次的每个错误候选只选一个反例。 -/
theoremₛ dj_bad_bound_l {γ} (gk : M.mem γ κ) (Q h U : M.Domain) :
    ∃ δ, M.mem δ κ ∧ ∀ r i, Rd_entry_d r i f → M.mem i γ →
      (∃ x, M.mem x P ∧ Dj_row_d κ Q h r x ∧ ¬ M.mem x U) →
        ∃ x v, M.mem x P ∧ Dj_row_d κ Q h r x ∧ ¬ M.mem x U ∧ Rd_entry_d x v f ∧ M.mem v δ := by
  let φ : BinarySchema 6 := ⟨closedₛ dj_bad_line_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest⟩
  let ρ : Env M 6 := ⟨fun n => [κ,Q,h,P,U,f].get n, fun _ => U⟩
  have read i v : φ.denote ρ i v ↔ Dj_bad_line_d κ Q h P U f i v := readₛ dj_bad_line_sat_l Z.1 ..
  obtain_dep ⟨g, fg, choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := γ) (Y := κ) (by
    intro i _
    by_cases bad : ∃ r, Rd_entry_d r i f ∧ ∃ x, M.mem x P ∧ Dj_row_d κ Q h r x ∧ ¬ M.mem x U
    · obtain_dep ⟨r, ri, x, xp, row, no⟩ := bad
      obtain_dep ⟨v, vk, xv⟩ := inj.1.2.2 x xp
      exact ⟨v, vk, (read i v).mpr fun t _ ti _ => ⟨x, xp, inj.2 r t i ri ti ▸ row, no, xv⟩⟩
    · exact ⟨γ, gk, (read i γ).mpr fun r _ ri ex => (bad ⟨r, ri, ex⟩).elim⟩)
  obtain_dep ⟨δ, dk, bound⟩ := ZF.ord_range_bound_l I Z reg gk
    (ZF.exists_inclusionInjection Z I fun _ p => p) fg
  refine ⟨δ, dk, fun r i ri ig ex => ?_⟩
  obtain_dep ⟨v, vd, iv⟩ := bound.2.2 i ig
  obtain_dep ⟨x, xp, row, no, xv⟩ := (read i v).mp (choose i v iv) r (inj.1.input_mem_of_pairMember ri) ri ex
  exact ⟨x, v, xp, row, no, xv, vd⟩

end YesMetaZFC.SetTheory.InnerModel
