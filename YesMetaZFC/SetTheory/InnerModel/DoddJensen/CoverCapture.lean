import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSubsets

/-! # 临界点下固定集合的 K 幂集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw h

namespace Dj_lift_d

theoremₛ fixed_square_l {a Q} (ak : M.mem a κ) (sq : M.IsCartesianProduct I Q a a) :
    Rd_entry_d Q Q j ∧ ∀ p, M.mem p Q → Rd_entry_d p p j := by
  have m := h.toLr_map_d
  have aa := h.fixed a ak
  have val : Rd_fun_d .prod a a a Q := fun p => (sq p).trans
    ⟨fun ⟨x, xa, y, ya, tag⟩ => ⟨x, y, xa, ya, tag⟩, fun ⟨x, y, xa, ya, tag⟩ => ⟨x, xa, y, ya, tag⟩⟩
  refine ⟨m.fixed_rud_l Z hw aa aa aa val, ?_⟩
  intro p pq
  obtain_dep ⟨x, xa, y, ya, tag⟩ := (sq p).mp pq
  have fix i ia := h.fixed i (h.limit.1.transitive a ak i ia)
  exact m.fixed_rud_l Z hw (fix x xa) (fix y ya) (fix x xa) (rd_opair_value_l Z.1 tag)

/-- 对逐点固定的底集，目标的幂集若在 K 中小于 δ，则不遗漏任何子集，
并且同一幂集在 K 中已经小于 κ。 -/
theoremₛ capture_power_l {S P} (hd : M.IsHartogsNumber I δ μ)
    (ss : Rd_entry_d S S j) (pt : ∀ x, M.mem x S → Rd_entry_d x x j)
    (low : ∀ Q, M.IsCartesianProduct I Q δ δ → M.MemberSubset S δ ∨ M.MemberSubset S Q)
    (pow : Dj_power_d k ω S P) (small : ∃ i, M.mem i δ ∧ Dj_small_d k ω i P) :
    M.MemberSubset P A ∧ ∃ i, M.mem i κ ∧ Dj_small_d k ω i P := by
  have m := h.toLr_map_d
  obtain_dep ⟨T, V, at', rank, lim, dt, slice⟩ := h.slice
  obtainₛ Q, sq := ⟪δ ×ₖ δ⟫
  have dv := ZF.v_ordinal_mem_l I Z rank dt
  have qv := ZF.v_product_mem_l I Z rank lim dv dv sq
  have sv := (low Q sq).elim (v_subset_mem_l I rank dv) (v_subset_mem_l I rank qv)
  obtain_dep ⟨R, H, rh, ra, ht⟩ := m.subsets_l Z hw at' ss
  have eq : H = P := by
    apply Z.1.eq_of_same_members
    intro x
    rw [dj_subsets_iff_l.mp ht x, pow x, and_comm]
    exact and_congr_right fun xs => slice x (v_subset_mem_l I rank sv xs)
  subst H
  have size : M.CardinalLessOrEqual I P μ := by
    obtain_dep ⟨i, id', _, _, _, fi⟩ := small
    obtain_dep ⟨_, im⟩ := (hd.2 i (hd.1.mem id')).mp id'
    exact ZF.exists_compositionInjection Z I fi im
  have fix x (xr : M.mem x R) : Rd_entry_d x x j := by
    obtain_dep ⟨_, _, _, _, _, tr, src, dst, g, _⟩ := m.graph
    exact g.fixed_subset_l Z hw m.trans tr src dst ss pt (m.trans R (m.src_l rh) x xr)
      ((dj_subsets_iff_l.mp ra x).mp xr).2
  have same : R = P := by
    apply Z.1.eq_of_same_members
    intro y
    refine ⟨fun yr => (m.mem_l Z hw (fix y yr) rh).mp yr, fun yp => ?_⟩
    obtain_dep ⟨x, xr, xy⟩ := h.capture rh size y yp
    exact m.unique_l (fix x xr) xy ▸ xr
  subst R
  exact ⟨ra.1, h.below h.move rh small⟩

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
