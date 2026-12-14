import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMatrix

/-! # K 中的逐点真值与最小见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X A δ Y B j T G H f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_core_d.choice_l {P} (ca : Dj_core_d k ω A) (cb : Dj_core_d k ω B)
    (cp : Dj_core_d k ω P) (wo : M.IsSetCodedWellOrder I P B) {n} (φ : Delta0BinarySchema n)
    (ρ : Env M n) (par : ∀ i, Dj_core_d k ω (ρ.bound i))
    (total : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ φ.denote ρ y x) :
    ∃ f, Dj_core_d k ω f ∧ Fn0_d A B f ∧ ∀ x y, Rd_entry_d x y f → Rw_fiber_min_d (φ.denote ρ) B P y x := by
  let η := (ρ.push P).push B
  let ψ : Delta0BinarySchema (n+2) := {
    code := closedₛ binary_pred_m (rw_fiber_min_s φ).toBinarySchema (fun i => .bound i.succ.succ)
      .newest (.bound 1)
    delta0 := deltaₛ (rw_fiber_min_s φ).delta0.bind_l _ }
  have sat x y : ψ.denote η x y ↔ Rw_fiber_min_d (φ.denote ρ) B P y x := by
    rw [← rw_fiber_min_sat_l k]
    simp only [ψ, schema_read, binary_pred_sat_l]
    rfl
  obtain_dep ⟨f, cf, fn, row⟩ := ca.graph_l Z hw cb ψ η (Fin.cases cb (Fin.cases cp par)) (by
    intro x xa
    obtain_dep ⟨y, hy⟩ := rw_fiber_min_exists_l k φ ρ wo (total x xa)
    exact ⟨y, hy.1, (sat x y).mpr hy⟩)
    (fun x _ _ _ _ _ hi hj => rw_fiber_min_unique_l k wo ((sat x _).mp hi) ((sat x _).mp hj))
  exact ⟨f, cf, fn, fun x y xy => (sat x y).mp (row x y xy)⟩

theoremₛ Dj_pool_d.trace_l (ok : M.IsOrdinal κ) (pool : Dj_pool_d k ω κ A G)
    (ct : Dj_core_d k ω T) (at' : M.MemberSubset A T)
    {n} (h : Fin n → M.Domain) (hg : ∀ t, M.mem (h t) G)
    {φ} (d : φ.IsDelta0) (c : φ.FreeClosed) :
    ∃ S, Dj_core_d k ω S ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ Dj_point_d h φ i := by
  let ρ : Env M (n+1) := ⟨Fin.cases T h, fun _ => κ⟩
  obtain_dep ⟨ψ, read⟩ := dj_point_schema_l k φ d c
  obtain_dep ⟨S, cs, sep⟩ := (dj_core_ordinal_l Z (ω := ω) κ ok).sep_l Z hw ψ ρ
    (Fin.cases ct (fun t => ((pool _).mp (hg t)).2))
  exact ⟨S, cs, fun i => (sep i).trans (and_congr_right fun _ =>
    read ρ i (fun t x ix => at' x (((pool _).mp (hg t)).1.bound_l ix).2))⟩

end YesMetaZFC.SetTheory.InnerModel
