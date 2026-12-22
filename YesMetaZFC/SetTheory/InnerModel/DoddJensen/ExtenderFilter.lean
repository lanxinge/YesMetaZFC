import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCoordinates

/-! # 有界单坐标和双坐标条件的拉回
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X A δ Y B j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 双坐标的检验集用原层的二元关系作证。 -/
def Dj_two_d (κ j ξ η : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∃ E F, Rd_entry_d E F j ∧ Rd_entry_d ξ η F ∧
    ∀ x, M.mem x κ → ∀ y, M.mem y κ → Rd_entry_d x y E → P x y

namespace Dj_frame_d
variable (s : Dj_frame_d k κ X δ Y j)
include s

variable {ξ η ζ p q : M.Domain}

theoremₛ realize_l {ξ} {P Q}
    (h : Dj_at_seed_d j ξ P) (g : Dj_at_seed_d j ξ Q) : ∃ i, P i ∧ Q i :=
  s.witness_l Z (s.inter_l Z h g)

theoremₛ pull_l .. (zd : M.mem ζ δ) (xp : Dj_proj_d κ j ζ ξ p)
    (h) :
    Dj_at_seed_d j ζ (fun i => ∃ x, Rd_entry_d i x p ∧ P x) := by
  obtain_dep ⟨_, p', pp, zx⟩ := xp
  obtain_dep ⟨U, V, uv, xv, all⟩ := h
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (x z R) ⟪∃ y ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ (a b : M.Domain) := envₛ[a, b]
  have read a b i : φ.denote (ρ a b) i ↔ ∃ x, M.mem x a ∧ Rd_entry_d i x b := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, W, tw, src, dst⟩ := s.separate_l Z s.move φ (ρ U p) (ρ V p') (by rowₛ)
  refine ⟨T, W, tw, (dst ζ).mpr ⟨zd, (read V p' ζ).mpr ⟨ξ, xv, zx⟩⟩, fun i hi => ?_⟩
  obtain_dep ⟨x, xu, ix⟩ := (read U p i).mp ((src i).mp hi).2
  balance via []

theoremₛ pull_two_l {P} (zd xp) (yq : Dj_proj_d κ j ζ η q) (h : Dj_two_d κ j ξ η P) :
    Dj_at_seed_d j ζ (fun i => ∃ x y, Rd_entry_d i x p ∧ Rd_entry_d i y q ∧ P x y) := by
  obtain_dep ⟨fp, p', pp, zx⟩ := xp
  obtain_dep ⟨fq, q', qq, zy⟩ := yq
  obtain_dep ⟨E, F, ef, xy, all⟩ := h
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (x r z u v) ⟪∃ w ∈ r, ∃ y ∈ r, ⌜rd_entry0_m⌝ₚ(x, w, z) ∧
      ⌜rd_entry0_m⌝ₚ(x, y, u) ∧ ⌜rd_entry0_m⌝ₚ(w, y, v)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) }
  let ρ (a b c d : M.Domain) : Env M 4 := envₛ[a, b, c, d]
  have read a b c d i : φ.denote (ρ a b c d) i ↔ ∃ x, M.mem x a ∧ ∃ y, M.mem y a ∧
      Rd_entry_d i x b ∧ Rd_entry_d i y c ∧ Rd_entry_d x y d := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, W, tw, src, dst⟩ := s.separate_l Z s.move φ (ρ κ p q E) (ρ δ p' q' F) (by rowₛ [s.move, pp, qq, ef])
  have xd := ((s.function_l Z pp fp).bound_l zx).2
  have yd := ((s.function_l Z qq fq).bound_l zy).2
  refine ⟨T, W, tw, (dst ζ).mpr ⟨zd, (read δ p' q' F ζ).mpr ⟨ξ, xd, η, yd, zx, zy, xy⟩⟩, fun i hi => ?_⟩
  obtain_dep ⟨x, xk, y, yk, ix, iy, e⟩ := (read κ p q E i).mp ((src i).mp hi).2
  balance via []

end Dj_frame_d

end YesMetaZFC.SetTheory.InnerModel
