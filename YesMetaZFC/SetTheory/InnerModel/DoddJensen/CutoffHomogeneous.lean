import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffReflection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHomogeneous
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComplete

/-! # 截断层中短族的同时齐化

把双着色族展平成指标与有限元组之间的关系。反射给出容纳全部
齐次见证的一个集合。只在这个集合上取测度迹，就能在本层中选取见证并取交。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ U V b Y α S A E : M.Domain}

private set_predicate Dj_color_d / dj_color_m (ω S A E i H) in M :=
  ⟪∀ n ∈ ω, rd_entry0_sat_l(i,n,A) →
    ((∀ s ∈ S, Fn0_d(n,H,s) → rd_entry0_sat_l(i,s,E)) ∨
     (∀ s ∈ S, Fn0_d(n,H,s) → ¬ rd_entry0_sat_l(i,s,E)))⟫

private theoremₛ dj_color_delta_l {m} (ω S A E i H : Term m) : (dj_color_m ω S A E i H).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.disj
    (.forallMem _ (.imp (fn0_delta_l ..) (rd_entry0_delta_l ..)))
    (.forallMem _ (.imp (fn0_delta_l ..) (.neg (rd_entry0_delta_l ..))))))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_cutoff_d.homogeneous_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (cut : Dj_cutoff_d k ω κ U V b Y) (cc : Dj_cc_d ω κ V)
    (ak : M.mem α κ) (sy : M.mem S Y) (ay : M.mem A Y) (ey : M.mem E Y)
    (space : ∀ s, M.mem s S ↔ ∃ n, M.mem n ω ∧ Fn0_d n κ s ∧ M.IsIncreasingOrdinalSequence I s n)
    (arity : Fn0_d α ω A) :
    ∃ H, M.mem H V ∧ ∀ i n, Rd_entry_d i n A →
      ((∀ s, Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n → Rd_entry_d i s E) ∨
       (∀ s, Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n → ¬ Rd_entry_d i s E)) := by
  have st := cut.iterable.stage_l Z
  have ly := cut.level_l C
  have tr := ja_value_trans_l K ly
  have low := tr κ st.index
  let ρ : Env M 4 := ⟨fun i => [ω,S,A,E].get i, fun _ => ω⟩
  have inside : ∀ i, M.mem (ρ.bound i) Y :=
    Fin.cases (low ω wk) (Fin.cases sy (Fin.cases ay (Fin.cases ey (fun i => i.elim0))))
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ dj_color_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ dj_color_delta_l .. }
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ dj_color_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1)
    delta0 := deltaₛ dj_color_delta_l .. }
  have read i H : φ.denote ρ i H ↔ Dj_color_d ω S A E i H := readₛ dj_color_sat_l Z.1 ..
  have pick H i : ψ.toBinarySchema.denote ρ H i ↔ Dj_color_d ω S A E i H := readₛ dj_color_sat_l Z.1 ..
  obtain_dep ⟨B, by', reflect⟩ := cut.reflect_family_l C hw wk (low α ak) ρ inside
  obtain_dep ⟨T, trace⟩ := ra_cut_exists_l k V B
  have ty := (ja_value_closed_l K cut.limit.1 ly).2 B by' T trace
  have tv : M.MemberSubset T V := fun x xt => (trace.1 x xt).2
  have total i (ia : M.mem i α) : ∃ H, M.mem H T ∧ ψ.toBinarySchema.denote ρ H i := by
    obtain_dep ⟨n, nw, edge⟩ := arity.2.1 i ia
    obtain_dep ⟨H, hv, color⟩ := st.homogeneous_l C hw cc nw (tr α (low α ak) i ia) ey
    have inc s (ss : M.mem s S) (fs : Fn0_d n H s) : M.IsIncreasingOrdinalSequence I s n := by
      obtain_dep ⟨m, _, fm, is'⟩ := (space s).mp ss
      exact fm.domain_eq_l Z.1 fs ▸ is'
    have val : Dj_color_d ω S A E i H := by
      intro m _ im
      obtain rfl := (fn0_function_l k arity).1.2 i n m edge im
      exact color.imp (fun pos s ss fs => pos s fs (inc s ss fs)) (fun neg s ss fs => neg s fs (inc s ss fs))
    obtain_dep ⟨D, db, mark, sat⟩ := reflect φ i ia H (cut.trace.1 H hv).1 ((read i H).mpr val)
    exact ⟨D, trace.2 D db (mark hv), (pick D i).mpr ((read i D).mp sat)⟩
  obtain_dep ⟨f, fy, ff, all⟩ := ja_uniform_l Z cut.limit.1 ly (low α ak) ty ψ ρ inside total
  obtain_dep ⟨H, _, hv, meet⟩ := st.complete_l Z ty tv ak fy ff
  refine ⟨H, hv, fun i n edge => ?_⟩
  obtain ⟨ia, nw⟩ := arity.bound_l edge
  obtain_dep ⟨D, dt, id'⟩ := ff.2.1 i ia
  have sub : M.MemberSubset H D := fun x xh => ((meet x).mp xh).2 i ia D dt id'
  have tuple s (fs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence I s n) :=
    (space s).mpr ⟨n, nw, fs.mono_target_l (st.ultra.base.bounds H hv), inc⟩
  exact ((pick D i).mp (all i D id') n nw edge).imp
    (fun pos s fs inc => pos s (tuple s fs inc) (fs.mono_target_l sub))
    (fun neg s fs inc => neg s (tuple s fs inc) (fs.mono_target_l sub))

end YesMetaZFC.SetTheory.InnerModel
