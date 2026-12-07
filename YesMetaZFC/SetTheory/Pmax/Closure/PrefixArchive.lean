import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive

/-! # 沿实际极限嵌入搬运有界历史档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 原档案的各个实际对象沿同一个嵌入搬运。根坐标一旦由该箭头固定，
    目标模型中便可从有界证书恢复整条普通泛型历史，包含原末腿和根临界点的精确像。 -/
theorem cl_history_archive_image_l {ω z c X R κ J P e D U b Y V σ δ : M.Domain}
    (hw : M.IsOmega ω) (root : Co_row_d Z ω c X R κ J P)
    (trD : M.TransitiveSet D) (trY : M.TransitiveSet Y)
    (src : Smem_d I e D U) (dst : Smem_d I b Y V) (map : Smap_d I ω e b D Y σ)
    (v : Fin 19 → M.Domain) (own : ∀ i, M.mem (v i) D) (cert : Co_strength_check0_d v)
    (zσ : Rd_entry_d (v 6) z σ) (κσ : Rd_entry_d (v 7) κ σ)
    (Jσ : Rd_entry_d (v 8) J σ) (cσ : Rd_entry_d (v 9) c σ)
    (δσ : Rd_entry_d (v 10) δ σ) (κtip : Rd_entry_d (v 7) (v 10) (v 14)) :
    ∃ w : Fin 19 → M.Domain,
      (∀ i, M.mem (w i) Y ∧ Rd_entry_d (v i) (w i) σ) ∧ Co_strength_check0_d w ∧
      Co_trans_history_d Z ω z c κ J (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      M.SuccessorOf (w 1) δ ∧ Rd_entry_d δ (w 11) (w 3) ∧
      M.TransitiveSet (w 12) ∧ Smem_d I (w 11) (w 12) (w 13) ∧
      It_map_d (w 4) z δ (w 14) ∧ Rd_entry_d κ δ (w 14) ∧
      Co_ns_trace0_d (w 15) (w 12) (w 18) := by
  obtain_dep ⟨w,img⟩ := Classical.axiomOfChoice (fun i => map.1.1.2.2 (v i) (own i))
  let ρ : Env M 19 := ⟨v,fun _ => v 0⟩
  let η : Env M 19 := ⟨w,fun _ => v 0⟩
  let t : Fin 19 → Term 19 := .bound
  have check : Co_strength_check0_d w :=
    (co_strength_check0_sat_l K η t).mp
      ((smap_delta_l I Z hw trD trY src dst map (co_strength_check0_m t)
        (co_strength_check0_m_freeClosed _ (fun _ => rfl)) (co_strength_check0_delta_l t) ρ η
        (fun i => (img i).2)).mp ((co_strength_check0_sat_l K ρ t).mpr cert))
  have hz := map.1.1.1.2 _ _ _ (img 6).2 zσ
  have hκ := map.1.1.1.2 _ _ _ (img 7).2 κσ
  have hJ := map.1.1.1.2 _ _ _ (img 8).2 Jσ
  have hc := map.1.1.1.2 _ _ _ (img 9).2 cσ
  have hδ := map.1.1.1.2 _ _ _ (img 10).2 δσ
  have archive := check
  obtain_dep ⟨history,last,init,tip,chart,arrow,_,_,trace⟩ := archive
  change Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) at history
  change Rd_entry_d (w 6) (w 9) (w 3) at init
  change Rd_entry_d (w 10) (w 11) (w 3) at tip
  change M.SuccessorOf (w 1) (w 10) at last
  change It_map0_d (w 4) (w 6) (w 10) (w 14) at arrow
  rw [hz,hκ,hJ] at history
  rw [hz,hc] at init
  rw [hδ] at tip last
  rw [hz,hδ] at arrow
  have kδ := (Smap_d.entry_l Z hw trD trY src dst map κσ δσ (img 14).2).mp κtip
  have hist := co_history_eval_transitive_l Z hw init root history
  obtain_dep ⟨tr,terminal⟩ := (co_member0_iff_l K).mp chart
  exact_pack ⟨w,img,check,hist,
    last,tip,tr,terminal,it_map0_iff_l.mp arrow,kδ,trace⟩

/-- 原加强档案沿下一行的极限根腿搬运。共同的末参数与末临界像确定整份实际历史，
    同时把旧条件的内部 HC 证书和原理想迹送入极限行。 -/
theorem cl_history_archive_end_l (CM : M.Models ZFC)
    {ω Ω z p q δ a α β T N G H e Y V j T' N' G' H' b W U f : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q)
    (hist : Co_trans_history_d (ZFC.models_zf_l CM) ω z P.c P.k.val P.J.val α T N G H)
    (next : Co_trans_history_d (ZFC.models_zf_l CM) ω z Q.c Q.k.val Q.J.val β T' N' G' H')
    (last : M.SuccessorOf α δ) (en : Rd_entry_d δ e N) (bn : Rd_entry_d δ b N')
    (ty : M.TransitiveSet Y) (tw : M.TransitiveSet W)
    (sy : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) e Y V)
    (sw : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b W U)
    (zj : It_map_d G z δ j) (zf : It_map_d G' z δ f)
    (kj : Rd_entry_d P.k.val δ j) (kf : Rd_entry_d Q.k.val δ f)
    (aj : Rd_entry_d P.a.val a j) (af : Rd_entry_d Q.a.val a f) :
    Cl_upper_height_d Y ω δ ∧ Cl_upper_height_d W ω δ ∧
      (∃ h, M.mem h W ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) h Y δ) ∧
      Kh_counted_in_d W ω p ∧ M.mem α W ∧ M.mem T W ∧ M.mem N W ∧ M.mem G W ∧ M.mem H W ∧
      M.mem e W ∧ M.mem Y W ∧ M.mem V W ∧ M.mem j W ∧
      ∃ J J', Rd_entry_d P.J.val J j ∧ Rd_entry_d Q.J.val J' f ∧ Co_ns_trace0_d J Y J' ∧
        ∃ r, ∃ w : Fin 19 → M.Domain, M.mem r W ∧ Rt_tuple_d w r ∧ Cl_limit_record_d ω z δ a p w ∧
          w 1 = α ∧ w 2 = T ∧ w 3 = N ∧ w 4 = G ∧ w 5 = H ∧ w 12 = Y ∧ w 14 = j ∧ w 15 = J := by
  let Z := ZFC.models_zf_l CM
  let I₀ := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨v,av,h,hQ,hi⟩ := cl_strength_archive_l CM wf hw zero P Q pq
  obtain_dep ⟨own,v10,v17,v18,_,_,_,_,_,_,_,_⟩ := cl_chain_archive_read_l Z hw P Q root av
  obtain_dep ⟨_,_,_,cv,v6,v7,v8,v9,v16,_,vk⟩ := av
  have fm := next.diagram.elementary z δ f Q.c Q.D Q.R b W U zf next.first bn Q.src.1 sw.1
  have wQ : M.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  obtain_dep ⟨zz,kk,jj,cc,aa,count⟩ := co_strength_root_fixed_l CM hw zero P Q.transitive Q.src wQ pq.1 (v9 ▸ own 9) tw sw fm
  obtain_dep ⟨w,img,cert,hist',last',tip,tr,src,zw,kw,trace⟩ :=
    cl_history_archive_image_l Z (z := z) (δ := δ) hw root Q.transitive tw Q.src sw fm v own cv
      (v6.symm ▸ zz) (v7.symm ▸ kk) (v8.symm ▸ jj) (v9.symm ▸ cc) (v10.symm ▸ kf) (v7.symm ▸ v10.symm ▸ vk)
  have wa : w 16 = P.a.val := fm.1.1.1.2 _ _ _ (img 16).2 (v16.symm ▸ aa)
  have wb : w 17 = a := fm.1.1.1.2 _ _ _ (img 17).2 (v17.symm ▸ af)
  have wi : w 8 = P.J.val := fm.1.1.1.2 _ _ _ (img 8).2 (v8.symm ▸ jj)
  have wz : w 6 = z := fm.1.1.1.2 _ _ _ (img 6).2 (v6.symm ▸ zz)
  have wk : w 7 = P.k.val := fm.1.1.1.2 _ _ _ (img 7).2 (v7.symm ▸ kk)
  have wc : w 9 = P.c := fm.1.1.1.2 _ _ _ (img 9).2 (v9.symm ▸ cc)
  have wl : w 10 = δ := fm.1.1.1.2 _ _ _ (img 10).2 (v10.symm ▸ kf)
  have checked : Cl_limit_record_d ω z δ a p w := by
    refine_pack ⟨cert,wz,wl,wb,wk.symm ▸ kw,P.D,P.R,?_,?_,?_⟩
    · have code : Rt_tuple_d (fun i : Fin 3 => [P.D,w 8,w 16].get i) p := wi.symm ▸ wa.symm ▸ P.code
      exact code
    · exact wc.symm ▸ (co_member0_iff_l (ZF.modelsKP Z)).mpr ⟨P.transitive,P.src⟩
    · exact wk.symm ▸ cl_condition_height_l Z P
  have par : Rd_entry_d P.a.val a (w 14) := wa ▸ wb ▸
    (show Rd_entry_d (w 16) (w 17) (w 14) from cert.2.2.2.2.2.2.2.1)
  obtain_dep ⟨hα,_,hT,hN,hG,hH,he,hY,hV,hj⟩ := co_history_unique_l Z wf hw zero P root hist hist'
    last last' en tip sy src ty tr zj zw kj kw aj par
  have jm := hist.diagram.elementary z δ j P.c P.D P.R e Y V zj hist.first en P.src.1 sy.1
  obtain_dep ⟨h',h'W,hh⟩ := fm.1.1.2.2 h hQ
  let ρ : Env M 3 := ⟨fun i => [v 12,Q.k.val,h].get i,fun _ => h⟩
  let η : Env M 3 := ⟨fun i => [w 12,δ,h'].get i,fun _ => h⟩
  have move := smap_delta_l I₀ Z hw Q.transitive tw Q.src sw fm (co_inj0_m (.bound 0) (.bound 1) (.bound 2))
    (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) ρ η
    (Fin.cases (img 12).2 (Fin.cases kf (Fin.cases hh (fun i => Fin.elim0 i))))
  have sat (ξ : Env M 3) := co_inj0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)
  have hh' := (co_inj0_iff_l (ZF.modelsKP Z)).mp ((sat η).mp (move.mp ((sat ρ).mpr ((co_inj0_iff_l (ZF.modelsKP Z)).mpr hi))))
  let K' := fm.native_models_l Z hw Q.src.1 sw.1 Q.kpD
  have pack (n : Nat) (u : Fin (n+1) → {x : M.Domain // M.mem x W}) :
      ∃ r, M.mem r W ∧ Rt_tuple_d (fun i => (u i).val) r := by
    induction n with
    | zero => exact ⟨(u 0).val,(u 0).property,rfl⟩
    | succ n ih =>
      obtain_dep ⟨q,qW,tq⟩ := ih (fun i => u i.succ)
      obtain_dep ⟨r,rr⟩ := (kp_pair_l K').total (u 0) ⟨q,qW⟩
      exact ⟨r.val,r.property,q,image_kpair_l Subtype.val (smem_full_l I₀ sw tw) rr,tq⟩
  obtain_dep ⟨r,rW,rc⟩ := pack 18 (fun i => ⟨w i,(img i).1⟩)
  refine_pack ⟨cl_condition_height_image_l Z hw P ty sy jm kj,cl_condition_height_image_l Z hw Q tw sw fm kf,
    ⟨h',h'W,hY.symm ▸ hh'⟩,count,hα.symm ▸ (img 1).1,hT.symm ▸ (img 2).1,hN.symm ▸ (img 3).1,hG.symm ▸ (img 4).1,
    hH.symm ▸ (img 5).1,he.symm ▸ (img 11).1,hY.symm ▸ (img 12).1,hV.symm ▸ (img 13).1,hj.symm ▸ (img 14).1,
    w 15,w 18,?_,v18 ▸ (img 18).2,hY.symm ▸ trace,r,w,rW,rc,checked,hα.symm,hT.symm,hN.symm,hG.symm,hH.symm,hY.symm,hj.symm,rfl⟩
  exact wi ▸ hj.symm ▸ (show Rd_entry_d (w 8) (w 15) (w 14) from cert.2.2.2.2.2.2.1)

end YesMetaZFC.SetTheory.Pmax
