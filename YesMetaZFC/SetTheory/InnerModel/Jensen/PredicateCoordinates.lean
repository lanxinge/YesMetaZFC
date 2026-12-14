import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 层内的一对坐标映射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ a A X : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 两坐标取值穷尽整个方块。方块编码只需是单射，空下标可以任取一个值。 -/
theoremₛ ja_coordinates_l {ω} (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (lim : M.IsLimitOrdinal κ) (kx : M.mem κ X) :
    ∃ p q, M.mem p X ∧ M.mem q X ∧ Fn0_d κ κ p ∧ Fn0_d κ κ q ∧
      ∀ i, M.mem i κ → ∀ j, M.mem j κ → ∃ t, M.mem t κ ∧ Rd_entry_d t i p ∧ Rd_entry_d t j q := by
  obtain_dep ⟨Q, h, qx, hx, sq, inj⟩ := ja_square_into_l Z hw oa lev lim kx
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 1) (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases Q (fun _ => h), fun _ => h⟩
  have read x t : φ.denote ρ x t ↔ ∀ y, M.mem y Q → Rd_entry_d y t h → y = x := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨f, fx, fn, inverse⟩ := ja_uniform_l Z oa lev kx qx φ ρ (Fin.cases qx (fun _ => hx)) (by
    intro t _
    by_cases hit : ∃ x, Rd_entry_d x t h
    · obtain_dep ⟨x, xt⟩ := hit
      exact ⟨x, inj.1.input_mem_of_pairMember xt, (read x t).mpr (fun y _ yt => inj.2 y x t yt xt)⟩
    obtain_dep ⟨i, ik⟩ := lim.2.1
    obtain_dep ⟨x, pair⟩ := I.total i i
    exact ⟨x, (sq x).mpr ⟨i, ik, i, ik, pair⟩, (read x t).mpr fun y _ yt => (hit ⟨y, yt⟩).elim⟩)
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.existsMem (.bound 5) (kpair0_m (.bound 1) (.bound 3) .newest)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))) }
  let η : Env M 3 := ⟨Fin.cases Q (Fin.cases f (fun _ => κ)), fun _ => κ⟩
  have left i t : ψ.denote η i t ↔
      ∃ x, M.mem x Q ∧ Rd_entry_d t x f ∧ ∃ j, M.mem j κ ∧ KPair_d M x i j := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨p, px, fp, a⟩ := ja_uniform_l Z oa lev kx kx ψ η (Fin.cases qx (Fin.cases fx (fun _ => kx))) (by
    intro t tk
    obtain_dep ⟨x, xq, tx⟩ := fn.2.1 t tk
    obtain_dep ⟨i, ik, rest⟩ := (sq x).mp xq
    exact ⟨i, ik, (left i t).mpr ⟨x, xq, tx, rest⟩⟩)
  let χ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.existsMem (.bound 5) (kpair0_m (.bound 1) .newest (.bound 3))))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))) }
  have right j t : χ.denote η j t ↔
      ∃ x, M.mem x Q ∧ Rd_entry_d t x f ∧ ∃ i, M.mem i κ ∧ KPair_d M x i j := by
    simp only [schema_read, χ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨q, qx', fq, b⟩ := ja_uniform_l Z oa lev kx kx χ η (Fin.cases qx (Fin.cases fx (fun _ => kx))) (by
    intro t tk
    obtain_dep ⟨x, xq, tx⟩ := fn.2.1 t tk
    obtain_dep ⟨i, ik, j, jk, pair⟩ := (sq x).mp xq
    exact ⟨j, jk, (right j t).mpr ⟨x, xq, tx, i, ik, pair⟩⟩)
  refine ⟨p, q, px, qx', fp, fq, fun i ik j jk => ?_⟩
  obtain_dep ⟨x, pair⟩ := I.total i j
  have xq := (sq x).mpr ⟨i, ik, j, jk, pair⟩
  obtain_dep ⟨t, tk, xt⟩ := inj.1.2.2 x xq
  obtain_dep ⟨i', _, ti⟩ := fp.2.1 t tk
  obtain_dep ⟨j', _, tj⟩ := fq.2.1 t tk
  obtain_dep ⟨y, _, ty, _, _, hy⟩ := (left i' t).mp (a t i' ti)
  obtain_dep ⟨z, _, tz, _, _, hz⟩ := (right j' t).mp (b t j' tj)
  have same {v} (tv : Rd_entry_d t v f) := (read v t).mp (inverse t v tv) x xq xt
  have ii := (kpair_injective_l M (same ty ▸ pair) hy).1
  have jj := (kpair_injective_l M (same tz ▸ pair) hz).2
  exact ⟨t, tk, ii.symm ▸ ti, jj.symm ▸ tj⟩

end YesMetaZFC.SetTheory.InnerModel
