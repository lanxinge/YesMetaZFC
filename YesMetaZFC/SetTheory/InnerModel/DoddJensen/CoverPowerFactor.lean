import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerEvaluation

/-! # 由种子求值得到传递超幂到原目标的因子映射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ B j U V P E F G q Y i : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open FilterZF
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ) (move : Rd_entry_d κ δ j) (kd : M.mem κ δ)
  (u : Ed_filter_d I j κ κ U) (pow : Dj_power_d k ω κ P) (ultra : Rel_ultra_d κ P V)
  (cut : Ra_cut_d U P V)
include hw h move kd u pow ultra cut

/-- p 把代表 f 的坍塌值送到 j(f)(κ)。 -/
set_predicate Dj_evaluate_d / dj_evaluate_m (κ j q x y) in M :=
  ⟪∃ f A, rd_entry0_sat_l(f,x,q) ∧ rd_entry0_sat_l(f,A,j) ∧ rd_entry0_sat_l(κ,y,A)⟫

structure Dj_seed_factor_d (κ j q Y F p : M.Domain) : Prop where
  function : Fn0_d Y F p
  inject : ∀ {x y a}, Rd_entry_d x a p → Rd_entry_d y a p → x = y
  value : ∀ x y, Rd_entry_d x y p ↔ Dj_evaluate_d κ j q x y
  member : ∀ {x y a b}, Rd_entry_d x a p → Rd_entry_d y b p → (M.mem x y ↔ M.mem a b)

theoremₛ Dj_rows_d.factor_l (ck : Dj_core_d k ω κ) (ce : Dj_core_d k ω E)
    (ef : Rd_entry_d E F j) (r : Dj_rows_d k ω κ E V Y i G q) (gb : M.MemberSubset G B) :
    ∃ p, Dj_seed_factor_d κ j q Y F p := by
  obtain_dep ⟨_, _, _, _, _, tr, src, dst, map, _⟩ := h.graph
  have fn {f A x} (fx : Rd_entry_d f x q) (fa : Rd_entry_d f A j) : Fn0_d δ F A :=
    (map.function_l Z hw h.trans tr src dst move ef fa).mp (r.function_l Z fx).2
  have compare {x y a b} (xa : Dj_evaluate_d κ j q x a) (yb : Dj_evaluate_d κ j q y b) :
      (x = y ↔ a = b) ∧ (M.mem x y ↔ M.mem a b) := by
    obtain_dep ⟨f, A, fx, fa, ka⟩ := xa
    obtain_dep ⟨g, H, gy, gh, kb⟩ := yb
    have cf := (r.function_l Z fx).1
    have cg := (r.function_l Z gy).1
    exact ⟨(r.equal fx gy).trans (dj_eval_eq_l Z hw h move kd u pow ultra cut ck ce ef cf cg
      fa gh ka kb (fn fx fa) (fn gy gh)), (r.member fx gy).trans (dj_eval_mem_l Z hw h move kd u pow ultra cut
      ck ce ef cf cg fa gh ka kb (fn fx fa) (fn gy gh))⟩
  obtainₛ p, fp, spec := ⟪x ∈ Y ↦ y ∈ F | Dj_evaluate_d(κ, j, q, x, y)⟫ using I
  case total =>
    intro x xy
    obtain_dep ⟨f, fx⟩ := r.onto x xy
    obtain_dep ⟨A, fa⟩ := h.value_l (gb f (r.values.bound_l fx).1)
    obtain_dep ⟨a, _, ka⟩ := (fn fx fa).2.1 κ kd
    exact ⟨a, ⟨f, A, fx, fa, ka⟩⟩
  case unique => exact fun x _ a b xa xb => (compare xa xb).1.mp rfl
  case bound =>
    intro x a _ xa
    obtain_dep ⟨_, _, fx, fa, ka⟩ := xa
    exact ((fn fx fa).bound_l ka).2
  have val x a : Rd_entry_d x a p ↔ Dj_evaluate_d κ j q x a := by
    refine (spec x a).trans ⟨fun e => e.2, fun e => ⟨?_, e⟩⟩
    obtain_dep ⟨_, _, fx, _⟩ := e
    exact (r.values.bound_l fx).2
  exact ⟨p, fn0_of_function_l k fp,
    fun xa ya => (compare ((val _ _).mp xa) ((val _ _).mp ya)).1.mpr rfl,
    val, fun xa yb => (compare ((val _ _).mp xa) ((val _ _).mp yb)).2⟩

end YesMetaZFC.SetTheory.InnerModel
