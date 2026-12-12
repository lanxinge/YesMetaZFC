import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureFiniteSeed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPower
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupport
import YesMetaZFC.Model.SetTheory.ReducedPower.WellFounded

/-! # 第一次超幂给出的有限支撑对角交

在第一超幂中用旧临界点检验对角交。长度虽是内部有限的，取值低于
旧临界点的序列仍逐坐标固定，故该处只需检验原层已知的测度一截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ X U : M.Domain}

theorem Dj_stage_d.sample_succ_l (C : M.Models ZFC) (hw : M.IsOmega ω)
    (st : Dj_stage_d κ X U) (sample : Nm_sample_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U) :
    ∃ d Y W j, Dj_succ_d κ X U d Y W j := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  obtain_dep ⟨a, oa, lev⟩ := st.level
  obtain_dep ⟨R, G, c, p, D, T, raw⟩ := dj_ultrapower_l Z oa lev st.index st.ultra.base
  have wr : Wf_rel_d X R := by
    intro B _ ne
    obtain_dep ⟨x, hx, min⟩ := KP.mem_minimal_exists_d k ne
    exact ⟨x, hx, fun y hy yx => min y hy ((raw.2.1 y x).mp yx).2.2⟩
  have wf := rp_wf_of_countable_inter_l C hw wr ((rp_model0_iff_l k).mp raw.2.2.2) (by
    intro P fn
    obtain_dep ⟨H, τ, e, hk, _, wt, fe, _, meet⟩ := sample P fn
    obtain_dep ⟨a, ah, _⟩ := fe.2.2 ω wt
    exact ⟨a, hk a ah, fun i A ia => meet i A ia a ah⟩)
  obtain_dep ⟨d, Y, W, j, next, _⟩ := dj_succ_of_wf_l Z st raw wf
  exact ⟨d, Y, W, j, next⟩

private set_predicate Dj_diag_d / dj_diag_m (n B E a) in M :=
  ⟪∀ s ∈ B, Fn0_d(n,a,s) → ∃ t ∈ E, Ra_fs_append_d(n,s,t,a)⟫

private theorem dj_diag_delta_l {n} (d B E a : Term n) : (dj_diag_m d B E a).IsDelta0 :=
  .forallMem _ (.imp (fn0_delta_l ..) (.existsMem _ (ra_fs_append_delta_l ..)))

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
private theorem Dj_succ_d.diag_l {b Y V f n B E : M.Domain} (hw : M.IsOmega ω)
    (st : Dj_stage_d κ X U) (next : Dj_succ_d κ X U b Y V f) (hn : M.mem n ω)
    (bx : M.mem B X) (ex : M.mem E X)
    (rows : ∀ s, M.mem s B → ∃ A, M.mem A X ∧ M.MemberSubset A κ ∧ M.mem A U ∧ Ra_last_row_d κ A E n s) :
    ∃ D, M.mem D U ∧ ∀ i, M.mem i D → Dj_diag_d n B E i := by
  obtain_dep ⟨dst, kb, fix, _, _, c, R, d, S, sx, sy, g⟩ := dj_succ_stage_l Z st next
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨_, _, ly⟩ := dst.level
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have p := g.s0_l I
  have fn := g.inject.1
  have mv : Rd_entry_d κ b f := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, m, _⟩ := next
    exact m
  have nk := hw.subset_limitOrdinal k st.limit_l n hn
  have nn := fix n nk
  have fixed s (fs : Fn0_d n κ s) : Rd_entry_d s s f := by
    obtain_dep ⟨t, _, st'⟩ := fn.2.2 s (st.tuple_mem_l Z hw hn fs)
    let η (x y : M.Domain) : Env M 3 := ⟨Fin.cases n (Fin.cases x (fun _ => y)), fun _ => n⟩
    let φ := fn0_m (.newest : Term 3) (.bound 1) (.bound 2)
    have tr := p.base_l I k sx sy tx ty (p := φ) (fn0_delta_l ..)
      (by simp -implicitDefEqProofs [φ]) (η κ s) (η b t) (Fin.cases nn (Fin.cases mv (fun _ => st')))
    have ft : Fn0_d n b t := (fn0_sat_l Z.1 (η b t) _ _ _).mp
      (tr.mp ((fn0_sat_l Z.1 (η κ s) _ _ _).mpr fs))
    suffices s = t from this.symm ▸ st'
    apply fs.ext_l Z.1 ft
    intro i hi
    obtain_dep ⟨x, xk, ix⟩ := fs.2.1 i hi
    exact ⟨x, ix, (p.entry_l k sx sy tx ty (fix i (st.ordinal.transitive n nk i hi)) (fix x xk) st').mp ix⟩
  obtain_dep ⟨B', _, bb⟩ := fn.2.2 B bx
  obtain_dep ⟨E', _, ee⟩ := fn.2.2 E ex
  have large : Dj_diag_d n B' E' κ := by
    intro s sb fs
    have ss := fixed s fs
    obtain_dep ⟨A, ax, ak, au, row⟩ := rows s ((p.mem_l k sx sy ss bb).mpr sb)
    obtain_dep ⟨A', _, aa⟩ := fn.2.2 A ax
    let η (x u r : M.Domain) : Env M 5 := ⟨fun i => [x, u, r, n, s].get i, fun _ => x⟩
    let φ := ra_last_row_m (.newest : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    have tr := p.base_l I k sx sy tx ty (p := φ) (ra_last_row_delta_l ..)
      (by simp -implicitDefEqProofs [φ]) (η κ A E) (η b A' E')
      (Fin.cases mv (Fin.cases aa (Fin.cases ee (Fin.cases nn (Fin.cases ss (fun i => i.elim0))))))
    have row' : Ra_last_row_d b A' E' n s := (ra_last_row_sat_l Z.1 (η b A' E') _ _ _ _ _).mp
      (tr.mp ((ra_last_row_sat_l Z.1 (η κ A E) _ _ _ _ _).mpr row))
    exact (row' κ kb).mp ((next.seed_l Z st aa ak).mp au)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_diag_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ dj_diag_delta_l .. }
  let η (u v : M.Domain) : Env M 3 := ⟨Fin.cases n (Fin.cases u (fun _ => v)), fun _ => n⟩
  have read u v i : φ.toUnarySchema.denote (η u v) i ↔ Dj_diag_d n u v i := readₛ dj_diag_sat_l Z.1 ..
  obtain_dep ⟨D, dx, sep⟩ := ja_separation_l Z oa lx st.index φ (η B E)
    (Fin.cases (tx κ st.index n nk) (Fin.cases bx (fun _ => ex)))
  obtain_dep ⟨D', _, dd⟩ := fn.2.2 D dx
  have image := (p.separates_l I k sx sy tx ty φ (η B E) (η B' E')
    (Fin.cases nn (Fin.cases bb (fun _ => ee))) dd mv).mp sep
  have dk : M.MemberSubset D κ := fun x hx => ((sep x).mp hx).1
  exact ⟨D, (next.seed_l Z st dd dk).mpr ((image κ).mpr ⟨kb, (read B' E' κ).mpr large⟩),
    fun i hi => (read B E i).mp ((sep i).mp hi).2⟩

/-- 末截面大且好前缀在某个大集上齐次，则原集在一个大集上齐次。 -/
theorem Ra_last_table_d.extend_l {b Y V f n m P E H J B : M.Domain}
    (hw : M.IsOmega ω) (st : Dj_stage_d κ X U) (next : Dj_succ_d κ X U b Y V f)
    (hn : M.mem n ω) (nm : M.SuccessorOf m n) (bx : M.mem B X) (ex : M.mem E X)
    (sub : M.MemberSubset H X) (cut : Ra_cut_d U H J)
    (tab : Ra_last_table_d κ n P E H J B) (large : Nm_large_d Z n B U) : Nm_large_d Z m E U := by
  obtain_dep ⟨D, du, all⟩ := next.diag_l Z hw st hn bx ex (by
    intro s sb
    obtain_dep ⟨A, ah, ak, row, mark⟩ := tab.2 s (tab.1 s sb)
    exact ⟨A, sub A ah, ak, (cut.1 A (mark.mp sb)).2, row⟩)
  obtain_dep ⟨L, lu, test⟩ := large
  obtain_dep ⟨R, ru, rd, rl⟩ := st.ultra.base.meet D L du lu
  refine ⟨R, ru, ?_⟩
  intro t ft it
  obtain_dep ⟨s, a, fs, inc, ar, above, app⟩ := nm_append_read_l Z (hw.members_areOrdinals k n hn) nm ft it
  have sb := test s (fs.mono_target_l rl) inc
  obtain_dep ⟨v, ve, add⟩ := all a (rd a ar) s sb (fs.retarget_l above)
  exact add.unique_l Z.1 (ra_fs_append_of_l k (fn0_function_l k fs).1.1 app.1.1 app.2) ▸ ve

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 反向只用源层的正则性、尾集和二元交。 -/
theorem Ra_last_table_d.measure_l {n m P E H J B : M.Domain}
    (hw : M.IsOmega ω) (st : Dj_stage_d κ X U) (sample : Nm_sample_d I ω κ U)
    (hn : M.mem n ω) (nm : M.SuccessorOf m n) (space : M.IsFunctionSpace I P n κ)
    (bx : M.mem B X) (ex : M.mem E X) (sub : M.MemberSubset H X) (cut : Ra_cut_d U H J)
    (tab : Ra_last_table_d κ n P E H J B) : Nm_large_d Z m E U ↔ Nm_large_d Z n B U := by
  obtain_dep ⟨_, _, _, _, next⟩ := st.sample_succ_l C hw sample
  refine ⟨?_, tab.extend_l Z hw st next hn nm bx ex sub cut⟩
  rintro ⟨L, lu, large⟩
  refine ⟨L, lu, ?_⟩
  intro s fs inc
  have sk := fs.mono_target_l (st.ultra.base.bounds L lu)
  obtain_dep ⟨A, ah, ak, row, mark⟩ := tab.2 s ((space s).mpr (fn0_function_l k sk))
  obtain_dep ⟨b, bk, bound⟩ := st.bounded_l Z (hw.subset_limitOrdinal k st.limit_l n hn)
    (st.tuple_mem_l Z hw hn sk) sk
  obtain_dep ⟨T, tu, tail⟩ := st.tails b bk
  obtain_dep ⟨R, ru, rl, rt⟩ := st.ultra.base.meet L T lu tu
  refine mark.mpr (cut.2 A ah (st.ultra.upward R A ru (sub A ah) ak ?_))
  intro a ar
  have oa := st.ordinal.mem (st.ultra.base.bounds R ru a ar)
  have ba := tail a (rt a ar)
  obtain_dep ⟨t, app, ft, it⟩ := nm_append_l Z (hw.members_areOrdinals k n hn) nm fs inc (rl a ar) oa
    (fun i x ix => oa.transitive b ba x (bound i x ix))
  exact (row a (st.ultra.base.bounds R ru a ar)).mpr
    ⟨t, large t ft it, ra_fs_append_of_l k (fn0_function_l k fs).1.1 app.1.1 app.2⟩

end YesMetaZFC.SetTheory.InnerModel
