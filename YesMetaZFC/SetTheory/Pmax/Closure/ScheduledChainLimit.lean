import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledTapeTerminalNS

/-! # 从原下降链取得对齐理想且保留 Pmax 参数的极限历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 用原条件的同一个见证实数。先沿普通根腿运输相对构造层的判据，再由传递包含上传计数图。 -/
theorem Cl_row_core_d.constructible_parameter_l {ω Ω z a E F N J X : M.Domain}
    (h : Cl_row_core_d CM ω Ω z Ω a E F N J X) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) : ∃ x, Co_parameter_witness_d K ω Ω a x := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
  obtain_dep ⟨V,iv⟩ := (h.ideals.2 i).mp iw
  obtain_dep ⟨p,P,r,v,ip,ir,tag,record,_,_⟩ := h.row i Y V iy iv
  obtain_dep ⟨_,row⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,_,endCode,tr,last,j,k,a',_,_⟩ := cl_limit_record_read_l Z hw P row record
  have em := hist.diagram.elementary z Ω (v 14) P.c P.D P.R (v 11) (v 12) (v 13)
    j hist.first endCode P.src.1 last.1
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let H := smdl_structure_l I (R := v 13) last.1.2.1
  obtain_dep ⟨x,par⟩ := P.parameter
  let ρ : Env L 4 := ⟨fun i => [P.w,P.k,P.a,x].get i,fun _ => P.w⟩
  have sub₀ : M.MemberSubset x.val P.w.val :=
    ((Formula.satisfies_subset_iff (image_env_l (M := L) (N := M) Subtype.val ρ) (.bound 3) (.bound 0)).mp
      ((smem_delta_image_l I P.src P.transitive (φ := Formula.subset (.bound 3) (.bound 0)) (.atom ..) ρ).mp
        ((Formula.satisfies_subset_iff ρ (.bound 3) (.bound 0)).mpr par.2.1)))
  have sub : M.MemberSubset x.val ω := Eq.mp (congrArg (M.MemberSubset x.val) P.omega_eq) sub₀
  have wX₀ : M.mem P.w.val P.D := P.w.property
  have wX : M.mem ω P.D := Eq.mp (congrArg (fun t => M.mem t P.D) P.omega_eq) wX₀
  have ww := em.omega_l I Z hw P.transitive tr P.src last wX
  have ww' : Rd_entry_d P.w.val ω (v 14) := P.omega_eq.symm ▸ ww
  have xx := ec_subset_omega_fixed_l Z hw P.transitive tr P.src last em wX x.property sub
  let η : Env H 4 := ⟨fun i => [⟨ω,em.1.1.output_mem_of_pairMember ww⟩,
    ⟨Ω,em.1.1.output_mem_of_pairMember k⟩,⟨a,em.1.1.output_mem_of_pairMember a'⟩,
    ⟨x.val,em.1.1.output_mem_of_pairMember xx⟩].get i,fun _ => ⟨ω,em.1.1.output_mem_of_pairMember ww⟩⟩
  let φ := co_parameter_witness_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have kH := em.native_models_l Z hw P.src.1 last.1 P.kpD
  have mid := (co_parameter_witness_sat_l kH η ..).mp
    ((smap_source_l I Z hw P.src.1 last.1 em φ (co_parameter_witness_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
      ρ η (Fin.cases ww' (Fin.cases k (Fin.cases a' (Fin.cases xx fun i => Fin.elim0 i))))).mp
        ((co_parameter_witness_sat_l P.kpD ρ ..).mpr par))
  exact ⟨x.val,co_parameter_witness_image_l kH K Subtype.val (fun x y e => Subtype.ext e)
    (smem_full_l I last tr) mid hΩ⟩

/-- 从原链实际给出末参数及全体普通历史档案。各末理想是同一背景 NS 在各自末行的精确迹。 -/
theorem cl_descending_chain_aligned_l {ω Ω z E NS : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω NS)
    (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ a F N J X x, Cl_row_core_d CM ω Ω z Ω a E F N J X ∧ Co_parameter_witness_d K ω Ω a x ∧
      (∀ i Y V, Rd_entry_d i Y N → Rd_entry_d i V J → Co_ns_trace0_d V Y NS) ∧
      ∀ i p, Rd_entry_d i p E → ∀ Q : Co_pmax_condition_d Z ω Ω z p,
        Kh_counted_in_d X ω p ∧ Co_strength_history_d Z ω z Q.c Q.k.val Q.J.val Q.a.val X NS a := by
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,id.1⟩
  obtain_dep ⟨P,_,S,prod,_,sf,stationary,disjoint⟩ := co_ulam_schedule_l CM hw wΩ hΩ ns
  obtain_dep ⟨F,T,Q,G,H,As,L,a,F',N,J,X,R,D,C,run⟩ := cl_scheduled_endpoint_l CM wf hw zero hΩ ef ed step
    prod (fn0_function_l K sf).2.1 stationary disjoint
  obtain_dep ⟨x,par⟩ := run.core.constructible_parameter_l CM wf hw hΩ
  have trace i Y V (iY : Rd_entry_d i Y N) (iV : Rd_entry_d i V J) := run.ns_trace_l CM hw hΩ ns iY iV
  refine_pack ⟨a,F',N,J,X,x,run.core,par,trace,?_⟩
  intro i p ip Q₀
  have iω := (ed i).mpr ⟨p,ip⟩
  obtain_dep ⟨j,sj,jω⟩ := hw.1.2 i iω
  obtain_dep ⟨Y,iY⟩ := (run.core.models.2 i).mp iω
  obtain_dep ⟨V,iV⟩ := (run.core.ideals.2 i).mp iω
  obtain_dep ⟨W,jW⟩ := (run.core.models.2 j).mp jω
  obtain_dep ⟨U,jU⟩ := (run.core.ideals.2 j).mp jω
  obtain_dep ⟨_,_,_,p',r,v,ip',hc,rW,tag,record,vY,vV⟩ := run.core.link sj.predecessor_mem iY iV jW jU
  have ep := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨_,_,_,late,_⟩ := run.core.theory j W U jW jU
  have own n := Rt_tuple_d.members_l tag late.transitive rW n
  have inX : M.MemberSubset W X := fun y hy => (run.core.union y).mpr ⟨j,jω,W,jW,hy⟩
  obtain_dep ⟨B,bW,f,fW,count⟩ := hc
  obtain_dep ⟨_,base⟩ := Q₀.row_l Z wf hw
  obtain_dep ⟨hist,len,tip,tr,src,edge,_,ab,jj,_⟩ := cl_limit_record_read_l Z hw Q₀ base record
  exact_pack ⟨⟨B,inX B bW,f,inX f fW,count⟩,
    v 1,v 2,v 3,v 4,v 5,Ω,v 11,v 12,v 13,v 14,v 15,len,hist.diagram,hist.linear,hist.first,hist.steps,
    hist.limits,tip,tr,src,edge,inX _ (own 14),inX _ (own 12),ab,jj,vY.symm ▸ vV.symm ▸ trace i Y V iY iV⟩

end YesMetaZFC.SetTheory.Pmax
