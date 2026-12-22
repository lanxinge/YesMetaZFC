import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoordinates

/-! # 公共坐标与投影
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X A δ Y B j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- p 在指标映射下将坐标 ξ 送到 η。 -/
def Dj_proj_d (κ j ξ η p : M.Domain) : Prop :=
  Fn0_d κ κ p ∧ ∃ P, Rd_entry_d p P j ∧ Rd_entry_d ξ η P

theoremₛ Dj_frame_d.combine_l {p q ξ η} (s : Dj_frame_d k κ X δ Y j)
    (px : M.mem p X) (qx : M.mem q X) (fp : Fn0_d κ κ p) (fq : Fn0_d κ κ q)
    (hit : ∀ i, M.mem i κ → ∀ m, M.mem m κ → ∃ t, M.mem t κ ∧ Rd_entry_d t i p ∧ Rd_entry_d t m q)
    (xd : M.mem ξ δ) (yd : M.mem η δ) :
    ∃ ζ, M.mem ζ δ ∧ Dj_proj_d κ j ζ ξ p ∧ Dj_proj_d κ j ζ η q := by
  have fn := s.inject.1
  obtain_dep ⟨P, _, pp⟩ := fn.2.2 p px
  chaseₛ [fn] at q as ⟨Q, _, qq⟩
  let φ := set! (w y z) ⟪∀ u ∈ w, ∀ v ∈ w, ∃ x ∈ w, ⌜rd_entry0_m⌝ₚ(x, u, y) ∧ ⌜rd_entry0_m⌝ₚ(x, v, z)⟫
  let ρ (d u v : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases u (fun _ => v)), fun _ => d⟩
  have read d u v : Formula.satisfies (ρ d u v) φ ↔
      ∀ i, M.mem i d → ∀ m, M.mem m d → ∃ t, M.mem t d ∧ Rd_entry_d t i u ∧ Rd_entry_d t m v := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have test := s.delta (p := φ) (.forallMem _ (.forallMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    (by closedₛ)
    (ρ κ p q) (ρ δ P Q) (by rowₛ [s.move, pp, qq])
  balance via [(read δ P Q).mp (test.mp ((read κ p q).mpr hit)) ξ xd η yd]

namespace Dj_base_d
variable (s : Dj_base_d k κ X A δ Y B j)
include s

variable {ξ η ζ p q : M.Domain}

theoremₛ directed_l {ω} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (xd yd) :
    ∃ ζ p q, M.mem ζ δ ∧ Dj_proj_d κ j ζ ξ p ∧ Dj_proj_d κ j ζ η q := by
  obtain_dep ⟨_, oa, lx⟩ := s.level
  have fn := (s.inject_l Z).1
  obtain_dep ⟨p, q, px, qx, fp, fq, hit⟩ := fillₛ ja_coordinates_l via [fn.input_mem_of_pairMember s.move]
  balance via [(s.frame_l Z).combine_l Z px qx fp fq hit xd yd]

end Dj_base_d

namespace Dj_frame_d
variable (s : Dj_frame_d k κ X δ Y j)
include s
variable {ξ η ζ p q : M.Domain}

theoremₛ identity_l (xd) :
    ∃ p, Dj_proj_d κ j ξ ξ p ∧ ∀ i, M.mem i κ → Rd_entry_d i i p := by
  have fn := s.inject.1
  have kx := fn.input_mem_of_pairMember s.move
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ set! (y x) ⟪x = y⟫
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have read i x : φ.denote ρ x i ↔ x = i := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨p, px, fp, eq⟩ := s.select φ ρ (fun i => i.elim0)
    (fun i ik => ⟨i, ik, (read i i).mpr rfl⟩)
  have id i (ik : M.mem i κ) : Rd_entry_d i i p := by
    obtain_dep ⟨x, _, ix⟩ := fp.2.1 i ik
    exact (read i x).mp (eq i x ix) ▸ ix
  obtain_dep ⟨P, _, pp⟩ := fn.2.2 p px
  let ψ := set! (x R) ⟪∀ z ∈ x, ⌜rd_entry0_m⌝ₚ(z, z, R)⟫
  let τ (a b : M.Domain) := envₛ[a, b]
  have sat a b : Formula.satisfies (τ a b) ψ ↔ ∀ i, M.mem i a → Rd_entry_d i i b := by
    simp only [ψ, Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have hom := s.delta (p := ψ) (.forallMem _ (rd_entry0_delta_l ..))
    (by closedₛ) (τ κ p) (τ δ P) (by rowₛ [s.move, pp])
  exact ⟨p, ⟨fp, P, pp, (sat δ P).mp (hom.mp ((sat κ p).mpr id)) ξ xd⟩, id⟩

theoremₛ function_l {P} (pp : Rd_entry_d p P j) (fp) : Fn0_d δ δ P := by
  let φ := fn0_m (.bound 0 : Term 2) (.bound 0) (.bound 1)
  let ρ (x y : M.Domain) := envₛ[x, y]
  have read x y : Formula.satisfies (ρ x y) φ ↔ Fn0_d x x y := fn0_sat_l Z.1 ..
  exact (read δ P).mp ((s.delta (p := φ) (fn0_delta_l ..) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ κ p) (ρ δ P) (by rowₛ [s.move, pp])).mp ((read κ p).mpr fp))

theoremₛ comp_l (xp : Dj_proj_d κ j ξ η p) (yq : Dj_proj_d κ j η ζ q) :
    ∃ r, Dj_proj_d κ j ξ ζ r ∧ Cp0_d κ κ κ p q r := by
  obtain_dep ⟨fp, P, pp, xy⟩ := xp
  obtain_dep ⟨fq, Q, qq, yz⟩ := yq
  have fn := s.inject.1
  have kx := fn.input_mem_of_pairMember s.move
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (x y z u v) ⟪∃ w ∈ z, ⌜rd_entry0_m⌝ₚ(x, w, u) ∧ ⌜rd_entry0_m⌝ₚ(w, y, v)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases p (fun _ => q)), fun _ => κ⟩
  have read i w : φ.denote ρ w i ↔ ∃ v, M.mem v κ ∧ Rd_entry_d i v p ∧ Rd_entry_d v w q := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨r, rx, fr, sel⟩ := s.select φ ρ (by rowₛ) (by
      intro i hi
      obtain_dep ⟨v, vk, iv⟩ := fp.2.1 i hi
      obtain_dep ⟨w, wk, vw⟩ := fq.2.1 v vk
      balance via [])
  have cr : Cp0_d κ κ κ p q r := by
    refine ⟨fr, fun i hi => ?_⟩
    obtain_dep ⟨w, wk, iw⟩ := fr.2.1 i hi
    balance via [(read i w).mp (sel i w iw)]
  obtain_dep ⟨R, _, rr⟩ := fn.2.2 r rx
  let τ (a b c d : M.Domain) : Env M 4 := ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))), fun _ => a⟩
  let ψ := cp0_m (.bound 0 : Term 4) (.bound 0) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have sat a b c d : Formula.satisfies (τ a b c d) ψ ↔ Cp0_d a a a b c d := cp0_sat_l Z.1 ..
  have abs := s.delta (p := ψ) (cp0_delta_l ..) (cp0_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
    (τ κ p q r) (τ δ P Q R) (by rowₛ [s.move, pp, qq, rr])
  have out := (sat δ P Q R).mp (abs.mp ((sat κ p q r).mpr cr))
  exact ⟨r, ⟨fr, R, rr, (out.value_l (s.function_l Z pp fp) (s.function_l Z qq fq) xy).mpr yz⟩, cr⟩

end Dj_frame_d

end YesMetaZFC.SetTheory.InnerModel
