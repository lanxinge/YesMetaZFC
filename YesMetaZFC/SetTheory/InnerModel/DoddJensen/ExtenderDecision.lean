import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderFilter

/-! # 二元关系在支撑上的判定与投影
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X A δ Y B j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

def Dj_matrix_in_d (κ X : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∃ E, M.mem E X ∧ ∀ x, M.mem x κ → ∀ y, M.mem y κ → (Rd_entry_d x y E ↔ P x y)

namespace Dj_base_d
variable (s : Dj_base_d k κ X A δ Y B j)
include s

variable {ξ η ζ p q : M.Domain} {P : M.Domain → M.Domain → Prop}

/-- 关系及其相对于方块的补都由原层提供。 -/
theoremₛ decide_l (xd : M.mem ξ δ) (yd : M.mem η δ) (mat : Dj_matrix_in_d κ X P) :
    Dj_two_d κ j ξ η P ∨ Dj_two_d κ j ξ η (fun x y => ¬ P x y) := by
  obtain_dep ⟨E, ex, read⟩ := mat
  have fn := (s.inject_l Z).1
  obtain_dep ⟨F, _, ef⟩ := fn.2.2 E ex
  by_cases hit : Rd_entry_d ξ η F
  · exact .inl ⟨E, F, ef, hit, fun x xk y yk => (read x xk y yk).mp⟩
  have kx := fn.input_mem_of_pairMember s.move
  have cl := s.closed_l Z
  obtain_dep ⟨Q, qx, sq⟩ := ja_prod_l k cl kx kx
  obtain_dep ⟨T, tx, diff⟩ := cl.exists_l k .diff qx ex qx
  obtain_dep ⟨W, _, tw⟩ := fn.2.2 T tx
  have neg x (xk : M.mem x κ) y (yk : M.mem y κ) : Rd_entry_d x y T ↔ ¬ Rd_entry_d x y E := by
    constructor
    · rintro ⟨p, pair, pt⟩ ⟨q, tag, qe⟩
      exact ((diff p).mp pt).2 (I.unique tag pair ▸ qe)
    · intro no
      obtain_dep ⟨p, pair⟩ := I.total x y
      exact ⟨p, pair, (diff p).mpr ⟨(sq p).mpr ⟨x, xk, y, yk, pair⟩, fun pe => no ⟨p, pair, pe⟩⟩⟩
  let φ : Formula 1 3 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 3)) (.neg (rd_entry0_m (.bound 1) .newest (.bound 4)))))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ x, M.mem x a → ∀ y, M.mem y a → (Rd_entry_d x y b ↔ ¬ Rd_entry_d x y c) := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_neg_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have abs := s.delta_l Z (p := φ) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ T E) (ρ δ W F)
    (Fin.cases s.move (Fin.cases tw (fun _ => ef)))
  have out := (sat δ W F).mp (abs.mp ((sat κ T E).mpr neg))
  exact .inr ⟨T, W, tw, (out ξ xd η yd).mpr hit, fun x xk y yk xy h =>
    (neg x xk y yk).mp xy ((read x xk y yk).mpr h)⟩

/-- 当两个坐标从同一坐标投影得到时，只须在这一坐标上检验逐点条件。 -/
theoremₛ test_l (zd : M.mem ζ δ) (xp : Dj_proj_d κ j ζ ξ p) (yq : Dj_proj_d κ j ζ η q)
    (mat) :
    Dj_two_d κ j ξ η P ↔
      Dj_at_seed_d j ζ (fun i => ∀ x y, Rd_entry_d i x p → Rd_entry_d i y q → P x y) := by
  constructor
  · intro h
    refine (s.pull_two_l Z zd xp yq h).mono_l ?_
    rintro i ⟨x, y, ix, iy, xy⟩ a b ia ib
    exact (fn0_function_l k xp.1).1.2 i x a ix ia ▸ (fn0_function_l k yq.1).1.2 i y b iy ib ▸ xy
  · intro h
    have inside {p ξ} (a : Dj_proj_d κ j ζ ξ p) : M.mem ξ δ := by
      obtain_dep ⟨fn, _, pp, zx⟩ := a
      exact ((s.function_l Z pp fn).bound_l zx).2
    apply (s.decide_l Z (inside xp) (inside yq) mat).resolve_right
    intro no
    obtain_dep ⟨i, hi, x, y, ix, iy, miss⟩ := s.realize_l Z h (s.pull_two_l Z zd xp yq no)
    exact miss (hi x y ix iy)

end Dj_base_d

end YesMetaZFC.SetTheory.InnerModel
