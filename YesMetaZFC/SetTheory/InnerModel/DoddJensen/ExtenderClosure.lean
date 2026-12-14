import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMeasure

/-! # 任意有限个代表的公共坐标和 rudimentary 闭性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
include s

theoremₛ nonempty_l : ∃ ξ, M.mem ξ δ := by
  obtain_dep ⟨x, xk⟩ := s.limit.2.1
  obtain_dep ⟨_, _, lx⟩ := s.level
  have fn := (s.inject_l Z).1
  obtain_dep ⟨ξ, _, xx⟩ := fn.2.2 x (ja_value_trans_l K lx κ (fn.input_mem_of_pairMember s.move) x xk)
  exact ⟨ξ, (s.mem_iff_l Z xx s.move).mp xk⟩

theoremₛ common_l {n} (v : Fin n → M.Domain) (vt : ∀ i, M.mem (v i) T) :
    ∃ ξ, M.mem ξ δ ∧ ∃ f : Fin n → M.Domain, (∀ i, M.mem (f i) G) ∧
      ∀ i, Dj_realize_d F (f i) ξ (v i) := by
  induction n with
  | zero =>
    obtain_dep ⟨ξ, xd⟩ := s.nonempty_l Z
    exact ⟨ξ, xd, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨ξ, xd, f, fg, read⟩ := ih (fun i => v i.succ) (fun i => vt i.succ)
    obtain_dep ⟨y, hy⟩ := s.onto_l Z (vt 0)
    obtain_dep ⟨ζ, p, q, zd, xp, yq⟩ := s.directed_l Z s.omega s.limit xd y.index
    obtain_dep ⟨g, gg, val, _⟩ := s.args_l Z (ρ := ⟨fun i => v i.succ, fun _ => ξ⟩) zd xd xp fg read
    obtain_dep ⟨h, hg, _, rep⟩ := s.reindex_l Z zd y.index yq y.member hy
    refine ⟨ζ, zd, Fin.cases h g, Fin.cases hg gg, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact rep
    | succ i => simpa only [Fin.cases_succ] using val i

variable {L D W p : M.Domain} (pres : Dj_present_d k ω κ L U δ D W p A)
  (pool : Dj_pool_d k ω κ A G) (choice : Dj_choice_d κ X G)
include pres pool choice

/-- 原层逐参数成立的有界见证断言在扩张中仍逐参数成立。 -/
theoremₛ total_l {n} (φ : Delta0UnarySchema n)
    (total : ∀ ρ : Env M n, (∀ i, M.mem (ρ.bound i) L) → ∃ x, M.mem x L ∧ φ.denote ρ x)
    (η : Env M n) (inside : ∀ i, M.mem (η.bound i) T) : ∃ x, M.mem x T ∧ φ.denote η x := by
  obtain_dep ⟨ξ, xd, f, fg, val⟩ := s.common_l Z η.bound inside
  obtain ⟨base, level, cd, cw, _, ran⟩ := pres.base_l Z
  obtain_dep ⟨g, gg, all⟩ := base.select_l Z s.omega level cd cw s.limit.1 ran pool f fg
    (dj_core_ordinal_l Z (ω := ω) κ s.limit.1) (fun _ h => h) φ
    (fun i _ x _ _ par => total ⟨x, fun _ => i⟩ (fun t => (base.inject_l Z).1.input_mem_of_pairMember (par t)))
  obtain_dep ⟨x, xt, gx⟩ := s.value_l Z ⟨g, ξ, gg, xd⟩
  have test := s.los_l Z choice φ.delta0 φ.code.closed ξ xd (Fin.cases g f) (Fin.cases gg fg) (η.push x) (by
    intro r
    induction r using Fin.cases with
    | zero => exact gx
    | succ r => simpa only [Fin.cases_succ, Env.push, fin_cases_succ] using val r)
  obtain_dep ⟨i, ik, hi⟩ := s.realize_l Z (s.principal_l Z xd) test
  obtain_dep ⟨e, he, sat⟩ := all i ik
  exact ⟨x, xt, (UnarySchema.denote_iff ..).mpr ((hi e he).mp sat)⟩

theoremₛ rud_l : Rd_closed_d T := by
  obtain ⟨base, _⟩ := pres.base_l Z
  intro r a b c at' bt ct x f
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ rd_graph_m r (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ rd_graph_delta_l .. }
  have read (ρ : Env M 3) y : φ.denote ρ y ↔ Rd_fun_d r (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) y := by
    simp only [schema_read, φ, rd_graph_sat_l k]
    rfl
  let η : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => c⟩
  obtain_dep ⟨y, yt, val⟩ := s.total_l Z pres pool choice φ (by
    intro ρ low
    obtain_dep ⟨y, yl, ry⟩ := (base.closed_l Z).exists_l k r (low 0) (low 1) (low 2)
    exact ⟨y, yl, (read ρ y).mpr ry⟩) η (Fin.cases at' (Fin.cases bt (fun _ => ct)))
  exact rd_fun_unique_l Z.1 ((read η y).mp val) f ▸ yt

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
