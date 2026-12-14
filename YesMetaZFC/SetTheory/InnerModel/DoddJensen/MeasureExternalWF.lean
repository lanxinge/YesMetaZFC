import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportIndex
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportClub

/-! # 外部函数沿有限支撑迭代的良基性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (z : M.Models ZF) in
private set_predicate Dj_outer_label_d / dj_outer_label_m (ω κ X K j b f A p t) in M using z, z.1 :=
  ⟪∃ g ξ n P F s F' B, kpair0_sat_l(p,g,ξ) ∧ Fn0_d(κ,A,g) ∧
    Dj_index_label_d(ω,κ,X,K,j,b,f,ξ,n,P,F,s,F') ∧ Cp0_d(P,κ,A,F,g,B) ∧ kpair0_sat_l(t,B,s)⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o c R j b Y W d S f : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S)
  (oj : It_map_d G o j f)
include h hw zero so sj oj

/-- 每条边只要求一个原层中的二元关系见证。这样不必预先把外部函数族
放入被迭代的层中，也无需假定背景结构在外部良基。 -/
theoremₛ external_wf_l {A H D E}
    (sample : Nm_sample_d I ω κ U) (prod : M.IsCartesianProduct I D H b)
    (fam : ∀ g, M.mem g H → Fn0_d κ A g)
    (edges : ∀ p q, Rd_entry_d p q E → ∀ g ξ h' η, KPair_d M p g ξ → KPair_d M q h' η →
      ∃ R R', Rd_entry_d R R' f ∧ Rd_entry_d ξ η R' ∧
        ∀ i a w z, Rd_entry_d i w g → Rd_entry_d a z h' → Rd_entry_d i a R → M.mem w z) :
    Wf_rel_d D E := by
  have dst := (h.stages j b Y W d S sj).1
  let ρ : Env M 8 := ⟨fun i => [ω,κ,X,K,j,b,f,A].get i, fun _ => κ⟩
  let φ : BinarySchema 8 := ⟨closedₛ dj_outer_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest⟩
  have read p t : φ.denote ρ p t ↔ Dj_outer_label_d Z ω κ X K j b f A p t :=
    readₛ dj_outer_label_sat_l Z ..
  refine nm_labeled_wf_l C (X := A) hw dst.ordinal sample φ ρ ?_ ?_ ?_
  · intro p pd
    obtain_dep ⟨g, gh, ξ, xb, pair⟩ := (prod p).mp pd
    obtain_dep ⟨n, P, F, s, F', label⟩ := h.index_label_l Z hw zero so sj oj xb
    obtain_dep ⟨B, comp⟩ := cp0_exists_l k label.2.2.2.2.1 (fam g gh)
    obtain_dep ⟨t, tag⟩ := I.total B s
    exact ⟨t, (read p t).mpr ⟨g, ξ, n, P, F, s, F', B, pair, fam g gh, label, comp, tag⟩⟩
  · intro p t pt
    obtain_dep ⟨_, _, n, P, _, s, _, B, _, _, label, comp, tag⟩ := (read p t).mp pt
    obtain_dep ⟨hn, _, _, sp, _, ss, _⟩ := label
    exact ⟨B, s, n, tag, hn, ss.1, fun w fw => comp.1.2.1 w ((sp w).mpr (fn0_function_l k fw))⟩
  · intro p q t u pq pt qu
    obtain_dep ⟨g, ξ, n, P, F, s, F', B, ps, fg, a, comp, ts⟩ := (read p t).mp pt
    obtain_dep ⟨h', η, m, D, J, v, J', T, qv, fh, b, comp', uv⟩ := (read q u).mp qu
    obtain_dep ⟨hn, px, _, sp, ff, ss, ff', sx⟩ := a
    obtain_dep ⟨hm, dx, _, sd, fj, vv, jj', vy⟩ := b
    obtain_dep ⟨_, _, ee, xy, color⟩ := edges p q pq g ξ h' η ps qv
    exact h.relation_edge_l C hw zero so sj oj sample hn hm sp sd px dx ff fj ff' jj' ss vv
      sx vy ee xy fg fh color comp comp' ts uv

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
