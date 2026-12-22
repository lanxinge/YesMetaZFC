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
  obtain_dep ⟨Q, h, qx, hx, sq, inj⟩ := fillₛ ja_square_into_l via []
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ set! (y u z R) ⟪∀ x ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R) → x = u⟫
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ := envₛ[Q, h]
  have read x t : φ.denote ρ x t ↔ ∀ y, M.mem y Q → Rd_entry_d y t h → y = x := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨f, fx, fn, inverse⟩ := ja_uniform_l Z oa lev kx qx φ ρ (by rowₛ) (by
    intro t _
    by_cases hit : ∃ x, Rd_entry_d x t h
    · obtain_dep ⟨x, xt⟩ := hit
      exact ⟨x, by chaseₛ, (read x t).mpr (fun y _ yt => inj.2 y x t yt xt)⟩
    obtain_dep ⟨i, ik⟩ := lim.2.1
    obtain_dep ⟨x, pair⟩ := I.total i i
    exact ⟨x, (sq x).mpr ⟨i, ik, i, ik, pair⟩, (read x t).mpr fun y _ yt => (hit ⟨y, yt⟩).elim⟩)
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ set! (u x z R v) ⟪∃ w ∈ z, ⌜rd_entry0_m⌝ₚ(u, w, R) ∧ ∃ y ∈ v, ⌜kpair0_m⌝ₚ(w, x, y)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))) }
  let η := envₛ[Q, f, κ]
  have left i t : ψ.denote η i t ↔
      ∃ x, M.mem x Q ∧ Rd_entry_d t x f ∧ ∃ j, M.mem j κ ∧ KPair_d M x i j := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨p, px, fp, a⟩ := ja_uniform_l Z oa lev kx kx ψ η (by rowₛ) (by
    intro t tk
    chaseₛ [fn] at t as ⟨x, xq, tx⟩
    obtain_dep ⟨i, ik, rest⟩ := (sq x).mp xq
    exact ⟨i, ik, (left i t).mpr ⟨x, xq, tx, rest⟩⟩)
  let χ : Delta0BinarySchema 3 := {
    code := closedₛ set! (x y z R v) ⟪∃ w ∈ z, ⌜rd_entry0_m⌝ₚ(x, w, R) ∧ ∃ r ∈ v, ⌜kpair0_m⌝ₚ(w, r, y)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))) }
  have right j t : χ.denote η j t ↔
      ∃ x, M.mem x Q ∧ Rd_entry_d t x f ∧ ∃ i, M.mem i κ ∧ KPair_d M x i j := by
    simp only [schema_read, χ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨q, qx', fq, b⟩ := ja_uniform_l Z oa lev kx kx χ η (by rowₛ) (by
    chaseₛ)
  refine ⟨p, q, px, qx', fp, fq, fun i ik j jk => ?_⟩
  obtain_dep ⟨x, pair⟩ := I.total i j
  have xq := (sq x).mpr ⟨i, ik, j, jk, pair⟩
  chaseₛ [inj] at x as ⟨t, tk, xt⟩
  chaseₛ [fp] at t as ⟨i', _, ti⟩
  chaseₛ [fq] at t as ⟨j', _, tj⟩
  obtain_dep ⟨y, _, ty, _, _, hy⟩ := (left i' t).mp (a t i' ti)
  obtain_dep ⟨z, _, tz, _, _, hz⟩ := (right j' t).mp (b t j' tj)
  have same {v} (tv : Rd_entry_d t v f) := (read v t).mp (inverse t v tv) x xq xt
  have ii := (kpair_injective_l M (same ty ▸ pair) hy).1
  have jj := (kpair_injective_l M (same tz ▸ pair) hz).2
  balance [ii.symm, jj.symm]

end YesMetaZFC.SetTheory.InnerModel
