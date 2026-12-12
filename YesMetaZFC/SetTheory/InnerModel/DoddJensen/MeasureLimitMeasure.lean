import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitLevel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLevel

/-! # 极限层上的相对超滤与正规性

待测的集合和回归函数先落入共同阶段。在该阶段构造有界测度迹和见证池，
再沿极限投影传递测试。见证在传递像中由同一测度谓词判定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} {I : kpair_convention_l.Interpretation M}
variable {Q G P Y V d W D' : M.Domain}

def Dj_lim_measured_d (s : Dj_lim_node_m I Q P) (d : M.Domain) : Prop :=
  ∃ D U, Dj_stage_d D s.carrier U ∧ Ra_cut_d U s.carrier s.pred ∧ M.PairMember I D d s.map

private def dj_lim_env4_l (D B P Q : M.Domain) : Env M 4 :=
  ⟨Fin.cases D (Fin.cases B (Fin.cases P (fun _ => Q))), fun _ => D⟩

private theorem dj_lim_bound_l (Z : M.Models ZF) (s : Dj_lim_node_m I Q P) {D U : M.Domain}
    (st : Dj_stage_d D s.carrier U) {n} (x : Fin n → {z // M.mem z s.carrier}) :
    ∃ B, M.mem B s.carrier ∧ M.TransitiveSet B ∧ M.mem D B ∧ ∀ i, M.mem (x i).val B := by
  obtain_dep ⟨a, oa, ha⟩ := st.level
  let k := ZF.modelsKP Z
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa ha).1
  obtain_dep ⟨L, hL, tl, hD⟩ := ja_transitive_enclosure_l Z ha st.index
  obtain_dep ⟨B, hB, tb, inc, put⟩ := rd_finite_enclosed_l k cl hL tl (List.ofFn fun i => (x i).val) (by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact ja_transitive_enclosure_l Z ha (x i).property)
  exact ⟨B, hB, tb, inc D hD, fun i => put _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

private theorem dj_lim_test_l (Z : M.Models ZF) (dst : Spred_d I d Y V W)
    (h : Dj_lim_access_d I Q G P Y V) (move : Dj_lim_s1transport_d I Q G P)
    (ty : M.TransitiveSet Y) (s : Dj_lim_node_m I Q P)
    {D U B L : M.Domain} (st : Dj_stage_d D s.carrier U) (cut : Ra_cut_d U s.carrier s.pred)
    (dd : M.PairMember I D D' s.map) (hB : M.mem B s.carrier) (hL : M.mem L s.carrier)
    {φ : Formula 1 4} (dφ : φ.IsDelta0) (cφ : φ.FreeClosed)
    (test : ∀ A N, Ra_cut_d U B A → Ra_cut_d U L N → Formula.satisfies (dj_lim_env4_l D B A N) φ) :
    ∃ B' A' N', M.PairMember I B B' s.map ∧ Ra_cut_d V B' A' ∧ M.MemberSubset N' V ∧
      Formula.satisfies (dj_lim_env4_l D' B' A' N') φ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, oa, ha⟩ := st.level
  have tx := ja_value_trans_l K ha
  have cl := ja_value_closed_l K oa ha
  obtain_dep ⟨A, ca⟩ := ra_cut_exists_l k U B
  obtain_dep ⟨N, cn⟩ := ra_cut_exists_l k U L
  have hA := cl.2 B hB A ca
  have hN := cl.2 L hL N cn
  have fn := (h.inject s).1
  obtain_dep ⟨B', hB', bb⟩ := fn.2.2 B hB
  obtain_dep ⟨L', hL', ll⟩ := fn.2.2 L hL
  obtain_dep ⟨A', hA', aa⟩ := fn.2.2 A hA
  obtain_dep ⟨N', hN', nn⟩ := fn.2.2 N hN
  have restrict {X T} (hx : M.mem X s.carrier) (hc : Ra_cut_d U X T) : Ra_cut_d s.pred X T := by
    exact ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp hc) x).trans (and_congr_right fun hxx =>
      (((ra_cut_iff_l.mp cut) x).trans (and_iff_right (tx X hx x hxx))).symm)
  have ca' := (dj_lim_cut_l (dst := dst) k h move s tx ty bb aa).mp (restrict hB ca)
  have cn' := (dj_lim_cut_l (dst := dst) k h move s tx ty ll nn).mp (restrict hL cn)
  let ρ : s.env_m 4 := ⟨Fin.cases ⟨D, st.index⟩ (Fin.cases ⟨B, hB⟩ (Fin.cases ⟨A, hA⟩ (fun _ => ⟨N, hN⟩))),
    fun _ => ⟨D, st.index⟩⟩
  let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 4 :=
    ⟨Fin.cases ⟨D', fn.output_mem_of_pairMember dd⟩ (Fin.cases ⟨B', hB'⟩ (Fin.cases ⟨A', hA'⟩ (fun _ => ⟨N', hN'⟩))),
      fun _ => ⟨D', fn.output_mem_of_pairMember dd⟩⟩
  have tr := dj_lim_plain_l (dst := dst) k h move s tx ty dφ cφ ρ η (Fin.cases dd (Fin.cases bb (Fin.cases aa (fun _ => nn))))
  have eqρ : pr_env_l I (hs := s.stage) ρ = dj_lim_env4_l D B A N := by
    simp only [ρ, pr_env_l, dj_lim_env4_l, Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))), trivial⟩
  have eqη : pr_env_l I (hs := dst) η = dj_lim_env4_l D' B' A' N' := by
    simp only [η, pr_env_l, dj_lim_env4_l, Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))), trivial⟩
  rw [eqρ, eqη] at tr
  exact ⟨B', A', N', bb, ca', fun x hx => (cn'.1 x hx).2, tr.mp (test A N ca cn)⟩

variable (Z : M.Models ZF) (dst : Spred_d I d Y V W) (h : Dj_lim_access_d I Q G P Y V)
    (move : Dj_lim_s1transport_d I Q G P) (root : Dj_lim_node_m I Q P) (ty : M.TransitiveSet Y)
    (measured : ∀ s : Dj_lim_node_m I Q P, Dj_lim_measured_d s D')
include Z dst h move root ty measured

private theorem dj_lim_local_ultra_l {n} (y : Fin n → {z // M.mem z Y}) :
    ∃ B A N, Dj_local_ultra_d D' B A N ∧ (∀ i, M.mem (y i).val B) ∧ Ra_cut_d V B A ∧ M.MemberSubset N V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain ⟨s, x, rep⟩ := dj_lim_params_l h root y
  obtain_dep ⟨D, U, st, cut, dd⟩ := measured s
  obtain_dep ⟨B, hB, tb, _, box⟩ := dj_lim_bound_l Z s st x
  obtain_dep ⟨a, oa, ha⟩ := st.level
  have tx := ja_value_trans_l K ha
  have cl := (ja_value_closed_l K oa ha).1
  obtain_dep ⟨E, he⟩ := rd_step_exists_l k B
  obtain_dep ⟨L, hl⟩ := rd_step_exists_l k E
  have hE := rd_step_closed_l k cl hB tb he
  have hL := rd_step_closed_l k cl hE (rd_step_transitive_l Z.1 tb he) hl
  let φ : Formula 1 4 := dj_local_ultra_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  obtain_dep ⟨B', A', N', bb, ca, sub, sat⟩ := dj_lim_test_l Z dst h move ty s st cut dd hB hL
    (φ := φ) (dj_local_ultra_delta_l ..) (dj_local_ultra_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (fun A N hp hn => (dj_local_ultra_sat_l (dj_lim_env4_l D B A N) _ _ _ _).mpr
      (dj_local_ultra_l Z tx hB hL st.ultra he hl hp hn))
  exact ⟨B', A', N', (dj_local_ultra_sat_l (dj_lim_env4_l D' B' A' N') _ _ _ _).mp sat,
    fun i => ((h.atoms s _ _ _ _ (rep i) bb).1).mp (box i), ca, sub⟩

theorem dj_lim_ultra_l : Sf_ultra_d Y D' V := by
  have marked x (hx : M.mem x V) := dst.2.1 x hx
  obtain_dep ⟨D, U, st, cut, dd⟩ := measured root
  have top := (h.atoms root D D D' D' dd dd).2.mp (cut.2 D st.index st.ultra.base.top)
  have single x (hx : M.mem x V) : M.MemberSubset x D' ∧ ∃ t, M.mem t x := by
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := dj_lim_local_ultra_l Z dst h move root ty measured (fun _ : Fin 1 => ⟨x, marked x hx⟩)
    have ⟨sub, ne⟩ := spec.1 x (trace.2 x (inside 0) hx)
    exact ⟨sub, ne.imp fun _ ht => ht.1⟩
  have pair x y (hx : M.mem x Y) (hy : M.mem y Y) :=
    dj_lim_local_ultra_l Z dst h move root ty measured (Fin.cases ⟨x, hx⟩ (fun _ : Fin 1 => ⟨y, hy⟩))
  refine ⟨⟨fun x hx => (single x hx).1, top, ?_⟩, fun x hx => (single x hx).2, ?_, ?_⟩
  · intro x y hx hy
    obtain_dep ⟨B, A, N, spec, inside, trace, sub⟩ := pair x y (marked x hx) (marked y hy)
    obtain_dep ⟨z, hz, zx, zy⟩ := spec.2.1 x (trace.2 x (inside 0) hx) y (trace.2 y (inside 1) hy)
    exact ⟨z, sub z hz, zx, zy⟩
  · intro x y hx hy yd xy
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := pair x y (marked x hx) hy
    exact (trace.1 y (spec.2.2.1 x (trace.2 x (inside 0) hx) y (inside 1) yd xy)).2
  · intro x y hx xd hy comp
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := pair x y hx hy
    exact (spec.2.2.2 x (inside 0) y (inside 1) xd (fun t ht => ((comp t).mp ht).1)
      (fun t ht => (comp t).trans (and_iff_right ht))).imp (fun h => (trace.1 x h).2) (fun h => (trace.1 y h).2)

theorem dj_lim_normal_l : Dj_press_down_d Y D' V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  intro A f hA hf fn reg
  let y : Fin 2 → {z // M.mem z Y} := Fin.cases ⟨A, dst.2.1 A hA⟩ (fun _ => ⟨f, hf⟩)
  obtain ⟨s, x, rep⟩ := dj_lim_params_l h root y
  obtain_dep ⟨D, U, st, cut, dd⟩ := measured s
  obtain_dep ⟨B, hB, tb, hDB, box⟩ := dj_lim_bound_l Z s st x
  obtain_dep ⟨a, oa, ha⟩ := st.level
  have tx := ja_value_trans_l K ha
  obtain_dep ⟨L, hL, fib⟩ := rt_fibers_l k (ja_value_closed_l K oa ha).1 hB tb
  let φ : Formula 1 4 := dj_local_normal_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  obtain_dep ⟨B', A', N', bb, trace, sub, sat⟩ := dj_lim_test_l Z dst h move ty s st cut dd hB hL
    (φ := φ) (dj_local_normal_delta_l ..) (dj_local_normal_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (fun P' Q' hp hq => (dj_local_normal_sat_l Z.1 (dj_lim_env4_l D B P' Q') _ _ _ _).mpr
      (dj_local_normal_l k tx tb hB hDB hL st.ultra st.normal fib hp hq))
  have tar := (dj_local_normal_sat_l Z.1 (dj_lim_env4_l D' B' A' N') _ _ _ _).mp sat
  have inside i : M.mem (y i).val B' := (h.atoms s _ _ _ _ (rep i) bb).1.mp (box i)
  have hb' := (h.inject s).1.output_mem_of_pairMember bb
  let ρ : s.env_m 1 := ⟨fun _ => ⟨B, hB⟩, fun _ => ⟨B, hB⟩⟩
  let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 1 := ⟨fun _ => ⟨B', hb'⟩, fun _ => ⟨B', hb'⟩⟩
  have tr := dj_lim_plain_l (dst := dst) k h move s tx ty (Formula.isTransitive_delta0 (.bound 0))
    (Formula.isTransitive_freeClosed (.bound 0 : Term 1) rfl) ρ η (fun _ => bb)
  have tb' : M.TransitiveSet B' := (Formula.satisfies_isTransitive_iff ..).mp
    (tr.mp ((Formula.satisfies_isTransitive_iff ..).mpr tb))
  have fn' : Fn0_d D' B' f := fn.retarget_l (fun i v iv => (rd_entry_transitive_l tb' (inside 1) iv).2)
  obtain_dep ⟨v, hv, E, hE, spec⟩ := tar A (trace.2 A (inside 0) hA) f (inside 1) fn' (fun i hi y _ e => reg i y hi e)
  exact ⟨v, E, hv, sub E hE, spec⟩

theorem dj_lim_tails_l : ∀ x, M.mem x D' → ∃ A, M.mem A V ∧ ∀ i, M.mem i A → M.mem x i := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨D, U, st, cut, dd⟩ := measured root
  obtain_dep ⟨a, oa, ha⟩ := st.level
  have tx := ja_value_trans_l K ha
  obtain_dep ⟨B, hB, tb, bd⟩ := ja_transitive_enclosure_l Z ha st.index
  obtain_dep ⟨L, hL, pool⟩ := dj_tail_pool_l k (ja_value_closed_l K oa ha).1 hB tb bd
  let φ : Formula 1 4 := dj_local_tails_m (.bound 0) (.bound 3)
  obtain_dep ⟨B', A', N', _, _, sub, sat⟩ := dj_lim_test_l Z dst h move ty root st cut dd hB hL
    (φ := φ) (.forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))) (dj_local_tails_m_freeClosed _ _ rfl rfl)
    (fun A N _ hn => (dj_local_tails_sat_l (dj_lim_env4_l D B A N) _ _).mpr
      (dj_local_tails_l tx hL st.ultra hn st.tails pool))
  have tar := (dj_local_tails_sat_l (dj_lim_env4_l D' B' A' N') _ _).mp sat
  intro x hx
  obtain_dep ⟨A, hA, spec⟩ := tar x hx
  exact ⟨A, sub A hA, spec⟩

end YesMetaZFC.SetTheory.InnerModel
