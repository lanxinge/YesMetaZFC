import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffSkolem
import YesMetaZFC.Model.SetTheory.LevyReflection.Admissible

/-! # 极限层上有界公式的统一收集界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_cutoff_d
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (cut : Dj_cutoff_d k ω κ U V b Y)
include hw wk cut

/-- 一个界同时反射给定参数集上的所有 Σ₁ 见证。若原见证是测度一集，仍能取测度一见证。 -/
theoremₛ reflect_l {x} (xy : M.mem x Y) :
    ∃ B, M.mem B Y ∧ ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n), (∀ i, M.mem (ρ.bound i) x) →
      ∀ v, M.mem v Y → φ.denote ρ v → ∃ w, M.mem w B ∧ (M.mem v V → M.mem w V) ∧ φ.denote ρ w := by
  have ly := cut.level_l C
  have cl := (ja_value_closed_l K cut.limit.1 ly).1
  have st := cut.iterable.stage_l Z
  obtain_dep ⟨T, W, p, a, L, S, ty, tt, xt, wy, ly', py, oa, ord, seed, gen⟩ := cut.generated_l C hw wk xy
  obtain_dep ⟨r, tw⟩ := I.total T W
  obtain_dep ⟨s, lp⟩ := I.total L p
  obtain_dep ⟨q, rs⟩ := I.total r s
  have ry := cl .opair T W T ty wy ty r (rd_opair_value_l Z.1 tw)
  have sy := cl .opair L p L ly' py ly' s (rd_opair_value_l Z.1 lp)
  have qy := cl .opair r s r ry sy ry q (rd_opair_value_l Z.1 rs)
  obtain_dep ⟨H, B, _, _, d, _, core, db, lb, trace, _, _, _⟩ := cut.core_l C hw wk qy
  obtain_dep ⟨_, _, _, start, _, _, hull⟩ := core.hull
  obtain ⟨rh, sh⟩ := core.unpair_l Z ly (hull.1 q ((start q).mpr (.inr rfl))) rs
  obtain ⟨th, wh⟩ := core.unpair_l Z ly rh tw
  obtain ⟨lh, ph⟩ := core.unpair_l Z ly sh lp
  have sub := core.contains_l Z hw cut.limit.1 ly (st.ordinal.transitive ω wk) oa ord seed gen th wh lh ph
  refine ⟨B, ja_value_mem_l K db lb ly, fun φ ρ par v vy test => ?_⟩
  obtain_dep ⟨w, wb, mark, val⟩ := core.reflect_l Z hw cut.limit.1 ly tt sub φ ρ
    (fun i => tt x xt _ (par i)) vy test
  exact ⟨w, wb, fun vv => (trace.1 w (mark vv)).2, val⟩

theoremₛ reflect_family_l .. (xy) {n} (ρ : Env M n)
    (par : ∀ i, M.mem (ρ.bound i) Y) :
    ∃ B, M.mem B Y ∧ ∀ (φ : Delta0BinarySchema n) i, M.mem i x → ∀ z, M.mem z Y → φ.denote ρ i z →
      ∃ w, M.mem w B ∧ (M.mem z V → M.mem w V) ∧ φ.denote ρ i w := by
  have ly := cut.level_l C
  have cl := (ja_value_closed_l K cut.limit.1 ly).1
  obtain_dep ⟨T, ty, tt, xt⟩ := ja_transitive_enclosure_l Z ly xy
  obtain_dep ⟨D, dy, _, td, all⟩ := rd_finite_enclosed_l k cl ty tt (List.ofFn ρ.bound) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    balance [ja_transitive_enclosure_l Z ly, par])
  obtain_dep ⟨B, by', reflect⟩ := cut.reflect_l C hw wk dy
  refine ⟨B, by', fun φ i ix => ?_⟩
  let ψ : Delta0UnarySchema (n+1) := { code := φ.code, delta0 := φ.delta0 }
  exact reflect ψ (ρ.push i) (Fin.cases (td i (tt x xt i ix)) (fun j => all _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))

theoremₛ collect_l .. (xy) {n} (φ : Delta0BinarySchema n) (ρ par)
    (total : ∀ i, M.mem i x → ∃ z, M.mem z Y ∧ φ.denote ρ i z) :
    ∃ B, M.mem B Y ∧ ∀ i, M.mem i x → ∃ z, M.mem z B ∧ φ.denote ρ i z := by
  obtain_dep ⟨B, by', reflect⟩ := cut.reflect_family_l C hw wk xy ρ par
  refine ⟨B, by', fun i ix => ?_⟩
  obtain_dep ⟨z, zy, val⟩ := total i ix
  obtain_dep ⟨w, wb, _, out⟩ := reflect φ i ix z zy val
  exact ⟨w, wb, out⟩

theoremₛ model_l (ne : Nonempty {x // M.mem x Y}) : (rt_model_l Y ne).Models KPi := by
  have tr := ja_value_trans_l K cut.layer
  have cl := (ja_value_closed_l K cut.limit.1 cut.layer).1
  have wh := tr κ (cut.iterable.stage_l Z).index ω wk
  apply rt_model_admissible_l Z hw tr wh ne
  · exact fun hx hy => cl.exists_l k .pair hx hy hx
  · exact fun hx => cl.exists_l k .union hx hx hx
  · exact fun {_} hx {_} φ ρ => ja_separation_l Z cut.limit.1 cut.layer hx φ ρ
  · exact fun {_} hx {_} φ ρ => cut.collect_l C hw wk hx φ ρ

end Dj_cutoff_d

end YesMetaZFC.SetTheory.InnerModel
