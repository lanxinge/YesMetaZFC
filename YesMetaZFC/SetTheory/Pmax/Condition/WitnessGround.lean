import YesMetaZFC.SetTheory.Pmax.Condition.WitnessReflection

/-! # 地面再次准备及指定见证的精确运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 对反射得到的条件进行真实再次准备。先搬运同一原档案及末箭头，
    再用反射所得的参数迹检验和两次理想迹给出指定输入的见证。 -/
theorem co_witness_ground_prepare_l {ω Ω Λ A z p x P₀ L C : M.Domain} (d : Co_family_budget_d CM ω Ω Λ A)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D)
    (pair : M.IsCartesianProduct I P₀ ω ω) (ops : M.IsCartesianProduct I L ω P₀) (codes : Scode_d I ω C)
    (ψ : Co_matrix_m 2) {w : Fin 49 → M.Domain}
    (data : Co_rw_payload_d CM ω Ω A ψ (co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val P₀ L C) w) :
    ∃ (q s a : M.Domain) (v : Fin 29 → M.Domain) (X p₀ : M.Domain)
      (Q : Co_prepared_q_d CM ω Ω A z X p₀ s a v),
      ∃ (code : Rt_tuple_d (fun i : Fin 3 => [Q.D,Q.J.val,Q.a.val].get i) q) (j : M.Domain),
        Kh_counted_in_d Q.D ω p ∧ Co_strength_at_d Z P (Q.condition_l CM code) j ∧
        Co_witness_in_d K ψ Q.D Q.k.val j Q.J.val Q.A₀ x := by
  obtain_dep ⟨Q,qd,qj,qa,qc,qr,qk⟩ := data.condition
  let v := w ∘ co_rw_hist_l
  let B₀ := w (co_rw_new_l 7)
  let g₀ := w (co_rw_new_l 8)
  have sup := data.support
  have hω : v 1 = ω := (sup.align 0).trans (data.fixed 0)
  have hz : v 8 = z := (sup.align 1).trans (data.fixed 1)
  have hc : v 25 = P.c := (sup.align 2).trans (data.fixed 4)
  have hk : v 9 = P.k.val := (sup.align 3).trans (data.fixed 5)
  have hJ : v 10 = P.J.val := (sup.align 4).trans (data.fixed 6)
  have ha : v 26 = P.a.val := (sup.align 5).trans (data.fixed 7)
  have hp : v 17 = P₀ := (sup.align 6).trans (data.fixed 8)
  have hl : v 2 = L := (sup.align 7).trans (data.fixed 9)
  have hC : v 3 = C := (sup.align 8).trans (data.fixed 10)
  have aQ : v 27 = Q.a.val := (sup.align 10).trans qa.symm
  have oldW : w (co_rw_old_l 0) = ω := data.fixed 0
  have oldP : w (co_rw_old_l 2) = p := data.fixed 2
  have oldX : w (co_rw_old_l 3) = x := data.fixed 3
  have inside i : M.mem (v i) Q.D := qd.symm ▸ sup.inside i
  have pin : M.mem p (v 28) := oldP ▸ sup.seed
  have gQ : M.mem g₀ Q.D := qd.symm ▸ sup.count_mem
  have gfn : M.IsSetInjectionFromTo I g₀ (v 28) ω := oldW ▸ sup.count
  have wit : Co_witness_in_d K ψ Q.D Q.k.val (v 23) Q.J.val B₀ x := by
    rw [qk,qj,qd,← oldX]
    exact data.witness
  obtain_dep ⟨q,s,a,u,Q₁,code,ez,ek,eJ,ec,ea⟩ := co_pmax_prepare_budget_l CM d hw wf hΩ zero Q
  let R₁ := Q₁.condition_l CM code
  obtain ⟨in₁,cert₁⟩ := Q₁.archive_read_l CM
  obtain_dep ⟨_,start,last,model,_,_,ji,_,_⟩ := cert₁.2
  obtain_dep ⟨trY,dst⟩ := (co_member0_iff_l K).mp model
  have root : Rd_entry_d z Q.c (u 6) := ez ▸ ec ▸ start
  have edge : It_map_d (u 7) z (u 18) (u 23) := Q₁.height_eq ▸ Q₁.last
  have map := Q₁.diagram.elementary z (u 18) (u 23) Q.c Q.D Q.R (u 20) (u 21) (u 22)
    edge root last Q.src.1 dst.1
  have kk : Rd_entry_d Q.k.val Q₁.k.val (u 23) := ek ▸ Q₁.critical_image
  have par : Rd_entry_d Q.a.val Q₁.a.val (u 23) := ea ▸ Q₁.parameter_image
  have jJ : Rd_entry_d Q.J.val (u 24) (u 23) := eJ ▸ ji
  have ns := Q₁.trace
  have qsub := Q₁.transitive (u 21) (in₁ 21)
  have qDst : Smem_d I (v 25) P.D P.R := hc.symm ▸ P.src
  have low : Co_ns_trace0_d (v 24) (v 21) Q.J.val := qj.symm ▸ sup.ns
  obtain_dep ⟨small,j,jg,at₀⟩ := co_checked_strength_move_l Z hw Q.transitive trY Q.src dst map qsub
    inside sup.cert hω qDst.1 P.kpD (hp.symm ▸ pair) (hp.symm ▸ hl.symm ▸ ops) (hC.symm ▸ codes)
    sup.trans sup.pins pin ⟨g₀,gQ,gfn⟩ jJ (aQ.symm ▸ par) low ns
  have good : Co_strength_at_d Z P R₁ j := by
    change Co_strength_at_root_d Z ω z P.c P.k.val P.J.val P.a.val Q₁.D Q₁.J.val Q₁.a.val j
    rwa [hz,hc,hk,hJ,ha] at at₀
  have trEq : (w ∘ co_rw_trace_l) = (fun i : Fin 9 => [ω,P₀,L,C,z,Q.k.val,Q.J.val,Q.c,B₀].get i) :=
    funext (Fin.cases (data.fixed 0) (Fin.cases (data.fixed 8) (Fin.cases (data.fixed 9)
      (Fin.cases (data.fixed 10) (Fin.cases (data.fixed 1)
        (Fin.cases qk.symm (Fin.cases qj.symm (Fin.cases qc.symm (Fin.cases rfl fun i => i.elim0)))))))))
  obtain_dep ⟨B,bY,bb,trace⟩ := Q₁.trace_read_hc_l CM Q hw hΩ pair ops codes ez ek eJ ec
    (trEq ▸ fun i => data.small (co_rw_trace_l i)) (trEq ▸ data.trace)
  have dB := Rt_tuple_d.members_l P.code sup.trans pin 0
  have xB := sup.trans P.D dB x xP
  obtain_dep ⟨_,fixed,_,_,_⟩ := map.countable_fixed_l Z hw Q.transitive trY Q.src dst
    (hω ▸ inside 1) (inside 28) sup.trans gQ gfn
  obtain_dep ⟨r,y,D,f,hr,hy,hD,hf,rx,trans,yd,inj,matrix⟩ :=
    co_witness_move_l Z hw Q.transitive trY Q.src dst map kk jg jJ bb (fixed x xB) wit
  have agree := co_matrix_trace_l trY
    (fun t tY => ⟨fun ht => (ns.1 t ht).2,fun ht => ns.2 t tY ht⟩)
    (fun t tY => (trace t).trans ((and_iff_left tY).trans
      ((Q₁.A_trace t).trans (and_iff_left (qsub t tY))).symm))
    ψ (Fin.cases r (fun _ => y)) (Fin.cases hr (fun _ => hy))
  exact_pack ⟨q,s,a,u,Q.D,_,Q₁,code,j,small,good,r,y,D,f,qsub _ hr,qsub _ hy,qsub _ hD,qsub _ hf,
    rx,trans,yd,inj,agree.mp matrix⟩

end YesMetaZFC.SetTheory.Pmax
