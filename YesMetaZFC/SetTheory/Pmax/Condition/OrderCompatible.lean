import YesMetaZFC.SetTheory.Pmax.Condition.OrderRead
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryUniqueness

/-! # 加强复合保留旧历史和真实尾腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

private theorem co_eval_transitive_row_l {ω α T N G H B z κ J i d : M.Domain}
    (diag : It_diagram_d I ω α T N G) (cert : Co_history_eval0_d B α T N G H z κ J)
    (id : Rd_entry_d i d N) : ∃ Y S, M.TransitiveSet Y ∧ Smem_d I d Y S := by
  obtain_dep ⟨Y,_,S,_,m,_⟩ := cert.2.1 i ((diag.model_domain i).mpr ⟨d,id⟩) d (cert.1.2.1.bound_l id).2 id
  exact ⟨Y,S,(co_member0_iff_l K₀).mp m⟩

/-- 两次严格加强复合时，原历史保留至旧末行，复合历史从该行开始的末腿
    恰是上方加强的实际嵌入限制到旧末载体。 -/
theorem co_strength_transport_join_l {ω Ω z p q r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (R : Co_pmax_condition_d Z ω Ω z r) (pq : Co_pmax_lt_d Z P Q) (qr : Co_pmax_lt_d Z Q R) :
    ∃ v w : Fin 19 → M.Domain, ∃ b W V e t,
      Co_strength_check0_d v ∧ Co_strength_check0_d w ∧ (∀ i, M.mem (w i) R.D) ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      v 10 = Q.k.val ∧ w 10 = R.k.val ∧ It_map_d (v 4) z Q.k.val (v 14) ∧
      Rd_entry_d P.k.val Q.k.val (v 14) ∧ Rd_entry_d P.a.val Q.a.val (v 14) ∧ It_map_d (w 4) z R.k.val (w 14) ∧
      Rd_entry_d P.k.val R.k.val (w 14) ∧ Rd_entry_d P.a.val R.a.val (w 14) ∧
      Smem_d I b W V ∧ M.TransitiveSet W ∧ Smap_d I ω Q.c b Q.D W e ∧
      Rd_entry_d Q.a.val R.a.val e ∧ (∀ i, Rd_entry_d (v i) (w i) e) ∧
      Rd_entry_d Q.k.val (v 11) (w 3) ∧ It_map_d (w 4) Q.k.val R.k.val t ∧
      (∀ x y, Rd_entry_d x y t ↔ M.mem x (v 12) ∧ Rd_entry_d x y e) ∧
      (∀ i, M.mem i (v 1) → Co_history_stage_same_d i (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)) ∧
      Rd_entry_d Q.k.val R.k.val e ∧
      ∃ α T N G H l, M.SuccessorOf α l ∧ Co_trans_history_d Z ω z Q.c Q.k.val Q.J.val α T N G H ∧
        Rd_entry_d l b N ∧ It_map_d G z l e := by
  obtain_dep ⟨_,row⟩ := P.row_l Z wf hw
  obtain_dep ⟨w,inside,_,new,hz,hκ,hJ,hc,ha,hb,trace,back⟩ := co_strength_check_move_l CM hw zero P Q R row pq qr
  obtain_dep ⟨v,b,W,V,e,old,vz,vκ,vJ,vc,vi,vb,vK,vA,img,sw,trW,em,kr,pre,
    β,T₁,N₁,G₁,H₁,l,βl,dia,line,zb,stp,lim₁,lb,ze⟩ := back wf
  have wi : w 10 = R.k.val := em.1.1.1.2 _ _ _ (vi ▸ img 10) kr
  have moveA : Rd_entry_d Q.a.val R.a.val e := by
    -- 两个参数槽正是两次加强的末参数。
    simpa only [vb,hb] using img 17
  have ev : Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) z P.k.val P.J.val := by
    have h : Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := old.1
    simpa only [vz,vκ,vJ] using h
  have ew : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) z P.k.val P.J.val := by
    have h : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := new.1
    simpa only [hz,hκ,hJ] using h
  have vroot : Rd_entry_d z P.c (v 3) := vz ▸ vc ▸ (show Rd_entry_d (v 6) (v 9) (v 3) from old.2.2.1)
  have wroot : Rd_entry_d z P.c (w 3) := hz ▸ hc ▸ (show Rd_entry_d (w 6) (w 9) (w 3) from new.2.2.1)
  obtain_dep ⟨a,lin,sv,lv⟩ := co_history_eval_read_l Z hw vroot row ev
  obtain_dep ⟨a',lin',sW,lw⟩ := co_history_eval_read_l Z hw wroot row ew
  have vLast : M.SuccessorOf (v 1) Q.k.val := vi ▸ (show M.SuccessorOf (v 1) (v 10) from old.2.1)
  have va := vLast.predecessor_mem
  have wa : M.mem R.k.val (w 1) := wi ▸ (show M.SuccessorOf (w 1) (w 10) from new.2.1).predecessor_mem
  have qrκ := co_strength_height_strict_l Z Q R qr
  have wa₀ := a'.order.ordinal.transitive R.k.val wa Q.k.val qrκ
  have lim : M.IsLimitOrdinal Q.k.val := by
    let D := smdl_structure_l I (R := Q.R) Q.src.1.2.1
    let ρ : Env D 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
    exact (KP.limit0_sat_l K₀ (image_env_l Subtype.val ρ) .newest).mp
      ((smem_delta_image_l I Q.src Q.transitive (KP.limit0_delta_l _) ρ).mp
        ((KP.limit0_sat_l Q.kpD ρ .newest).mpr (co_hartogs_omega_limit_l Q.kpD Q.omega Q.height)))
  have vd : Rd_entry_d Q.k.val (v 11) (v 3) := vi ▸ (show Rd_entry_d (v 10) (v 11) (v 3) from old.2.2.2.1)
  have wd : Rd_entry_d R.k.val (w 11) (w 3) := wi ▸ (show Rd_entry_d (w 10) (w 11) (w 3) from new.2.2.2.1)
  obtain_dep ⟨tv,mv⟩ := (co_member0_iff_l K₀).mp (show Co_member0_d (v 11) (v 12) (v 13) from old.2.2.2.2.1)
  obtain_dep ⟨tw,mw⟩ := (co_member0_iff_l K₀).mp (show Co_member0_d (w 11) (w 12) (w 13) from new.2.2.2.2.1)
  have vzj : It_map_d (v 4) z Q.k.val (v 14) := vz ▸ vi ▸ it_map0_iff_l.mp
    (show It_map0_d (v 4) (v 6) (v 10) (v 14) from old.2.2.2.2.2.1)
  have wzj : It_map_d (w 4) z R.k.val (w 14) := hz ▸ wi ▸ it_map0_iff_l.mp
    (show It_map0_d (w 4) (w 6) (w 10) (w 14) from new.2.2.2.2.2.1)
  have wJ : Rd_entry_d P.J.val (w 15) (w 14) := hJ ▸
    (show Rd_entry_d (w 8) (w 15) (w 14) from new.2.2.2.2.2.2.1)
  have wA : Rd_entry_d P.a.val R.a.val (w 14) := ha ▸ hb ▸
    (show Rd_entry_d (w 16) (w 17) (w 14) from new.2.2.2.2.2.2.2.1)
  have wK := co_strength_last_height_l Z hw P R a' wroot wd tw mw wzj wJ trace
  obtain_dep ⟨d,Y,S,id⟩ := a'.model_l Z wa₀
  obtain_dep ⟨Y',S',tr,ms⟩ := co_eval_transitive_row_l CM a' ew id.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I ms.1 id.2
  obtain_dep ⟨_,ee,_,legs⟩ := il_limit_transitive_unique_l Z wf hw a a' lin lin' lv lw
    (fun i c ic => by obtain_dep ⟨X,U,_,m⟩ := co_eval_transitive_row_l CM a ev ic; exact ⟨X,U,m⟩)
    lim va wa₀ vd id.1 mv ms tv tr (fun i hi c ic => ((pre i hi).2.1.model c).mp ic)
    (fun i j hj ij f hf => ((pre j hj).2.1.arrows i ij f).mp hf)
  have end' : Rd_entry_d Q.k.val (v 11) (w 3) := ee.symm ▸ id.1
  obtain_dep ⟨t,qt⟩ := a'.map_l Z (lin' Q.k.val R.k.val wa qrκ)
  have tmap := a'.elementary Q.k.val R.k.val t (v 11) (v 12) (v 13) (w 11) (w 12) (w 13) qt end' wd mv.1 mw.1
  have leg i g (hi : M.mem i Q.k.val) : It_map_d (v 4) i Q.k.val g ↔ It_map_d (w 4) i Q.k.val g := by
    obtain_dep ⟨f,hf⟩ := a.map_l Z (lin i Q.k.val va hi)
    obtain_dep ⟨h,hh⟩ := a'.map_l Z (lin' i Q.k.val wa₀ hi)
    have e := legs i hi f h hf hh
    exact ⟨fun hg => (a.map_unique_l Z hf hg) ▸ e.symm ▸ hh,
      fun hg => (a'.map_unique_l Z hh hg) ▸ e ▸ hf⟩
  have pair x y (xv : M.mem x (v 12)) (xy : Rd_entry_d x y e) : Rd_entry_d x y t := by
    obtain_dep ⟨i,hi,f,u,hf,ux⟩ := lv Q.k.val (v 11) (v 12) (v 13) va lim vd mv.1 x xv
    obtain_dep ⟨c,D,S,ic,sm⟩ := a.model_l Z (a.order.ordinal.transitive Q.k.val va i hi)
    have fm := a.elementary i Q.k.val f c D S (v 11) (v 12) (v 13) hf ic vd sm mv.1
    have uu := (pre i hi).2.2 c D S ic sm u (fm.1.1.input_mem_of_pairMember ux)
    have fQ : M.mem f Q.D := by
      obtain_dep ⟨k,_,kf⟩ := hf
      exact (rd_entry_transitive_l Q.transitive (em.1.1.input_mem_of_pairMember (img 4)) kf).2
    obtain_dep ⟨F,_,fF⟩ := em.1.1.2.2 f fQ
    have qF := (co_map_move_l Z hw Q.transitive trW Q.src sw em (img 4) (pre i hi).1
      (vi ▸ wi ▸ img 10) fF).mp hf
    have uy := (em.entry_l Z hw Q.transitive trW Q.src sw uu xy fF).mp ux
    obtain_dep ⟨y',_,xy'⟩ := tmap.1.1.2.2 x xv
    have uy' := a'.comp i Q.k.val R.k.val f t F ((leg i f hi).mp hf) qt qF u x y' ux xy'
    have ic' := ((pre i hi).2.1.model c).mp ic
    have Fm := a'.elementary i R.k.val F c D S (w 11) (w 12) (w 13) qF ic' wd sm mw.1
    exact (Fm.1.1.1.2 u y' y uy' uy) ▸ xy'
  have read {α T N G H B} (dia : It_diagram_d I ω α T N G) (cert : Co_history_eval0_d B α T N G H z P.k.val P.J.val)
      (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (root : Rd_entry_d z P.c N)
      (steps : Il_input_successors_d Z ω α N G z P.k.val P.J.val H) (limits : Il_input_limits_d Z α N G) :
      Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H := by
    refine_pack ⟨dia,linear,root,?_,steps,limits,fun _ _ h => cert.2.2.2.1.index_l h⟩
    intro i hi
    obtain_dep ⟨d,id⟩ := (dia.model_domain i).mp hi
    obtain_dep ⟨Y,S,tr,sm⟩ := co_eval_transitive_row_l CM dia cert id
    exact_pack ⟨d,Y,S,id,tr,sm⟩
  refine_pack ⟨v,w,b,W,V,e,t,old,new,inside,read a ev lin vroot sv lv,read a' ew lin' wroot sW lw,vi,wi,vzj,vK,vA,wzj,wK,wA,
    sw,trW,em,moveA,img,end',qt,?_,?_,kr,?_⟩
  · intro x y
    refine ⟨fun h => ?_,fun ⟨xv,xy⟩ => pair x y xv xy⟩
    have xv := tmap.1.1.input_mem_of_pairMember h
    obtain_dep ⟨y',_,xy'⟩ := em.1.1.2.2 x (Q.transitive _ (em.1.1.input_mem_of_pairMember (img 12)) x xv)
    exact ⟨xv,(tmap.1.1.1.2 x y' y (pair x y' xv xy') h) ▸ xy'⟩
  · intro i hi
    rcases (vLast i).mp hi with lt | eq
    · exact (pre i lt).2.1
    · have eq := Z.1.eq_of_same_members i Q.k.val eq
      subst i
      refine ⟨fun c => ⟨fun h => (a.model_function.2 _ _ _ vd h) ▸ end',
        fun h => (a'.model_function.2 _ _ _ end' h) ▸ vd⟩,?_,?_⟩
      · intro k ki g
        rcases ki with rfl | lt
        · obtain_dep ⟨f,hf⟩ := a.map_l Z (a.order.refl Q.k.val va)
          obtain_dep ⟨h,hh⟩ := a'.map_l Z (a'.order.refl Q.k.val wa₀)
          have fm := a.elementary _ _ f _ _ _ _ _ _ hf vd vd mv.1 mv.1
          have hm := a'.elementary _ _ h _ _ _ _ _ _ hh end' end' mv.1 mv.1
          have eq : f = h := (fn0_of_function_l K₀ fm.1.1).ext_l Z.1 (fn0_of_function_l K₀ hm.1.1) (by
            intro x hx
            obtain_dep ⟨y,_,xy⟩ := fm.1.1.2.2 x hx
            obtain_dep ⟨u,_,xu⟩ := hm.1.1.2.2 x hx
            exact ⟨x,(a.identity _ _ hf _ _ xy).symm ▸ xy,(a'.identity _ _ hh _ _ xu).symm ▸ xu⟩)
          exact ⟨fun g' => (a.map_unique_l Z hf g') ▸ eq.symm ▸ hh,
            fun g' => (a'.map_unique_l Z hh g') ▸ eq ▸ hf⟩
        · exact leg k g lt
      · intro U
        have no {B α H} (F : Co_history_filters0_d B α H) (h : Rd_entry_d Q.k.val U H) : False := by
          obtain_dep ⟨_,j,s⟩ := F.index_l h
          exact it_successor_not_limit_l Z.1 (lim.1.mem s.predecessor_mem) s lim
        exact iff_of_false (no ev.2.2.2.1) (no ew.2.2.2.1)
  · obtain_dep ⟨_,qrow⟩ := Q.row_l Z wf hw
    obtain_dep ⟨N,G,H,diag,zc,ld,zj,rows,steps,limits,shape⟩ :=
      co_strength_normalize_l CM hw dia βl line zero zb qrow stp lim₁ lb trW sw ze
    exact_pack ⟨β,T₁,N,G,H,l,βl,⟨diag,line,zc,rows,steps,limits,shape⟩,ld,zj⟩

/-- 同一根的两个加强有共同严格加强时，两条原历史都是同一实际传递历史的初段。 -/
theorem co_strength_directed_histories_l {ω Ω z p q q' r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (Q' : Co_pmax_condition_d Z ω Ω z q') (R : Co_pmax_condition_d Z ω Ω z r)
    (pq : Co_pmax_lt_d Z P Q) (pq' : Co_pmax_lt_d Z P Q')
    (qr : Co_pmax_lt_d Z Q R) (q'r : Co_pmax_lt_d Z Q' R) :
    ∃ v v' w : Fin 19 → M.Domain,
      Co_strength_check0_d v ∧ Co_strength_check0_d v' ∧ Co_strength_check0_d w ∧ (∀ i, M.mem (w i) R.D) ∧
      v 10 = Q.k.val ∧ v' 10 = Q'.k.val ∧ w 10 = R.k.val ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (v' 1) (v' 2) (v' 3) (v' 4) (v' 5) ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      It_map_d (v 4) z Q.k.val (v 14) ∧ Rd_entry_d P.k.val Q.k.val (v 14) ∧ Rd_entry_d P.a.val Q.a.val (v 14) ∧
      It_map_d (v' 4) z Q'.k.val (v' 14) ∧ Rd_entry_d P.k.val Q'.k.val (v' 14) ∧ Rd_entry_d P.a.val Q'.a.val (v' 14) ∧
      (∀ i, M.mem i (v 1) → Co_history_stage_same_d i (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)) ∧
      ∀ i, M.mem i (v' 1) → Co_history_stage_same_d i (v' 3) (w 3) (v' 4) (w 4) (v' 5) (w 5) := by
  obtain_dep ⟨v,w,_,_,_,_,_,old,a,owned,V,A,vi,wi,vz,vk,va,zj,kj,aj,_,_,_,_,_,_,_,_,pre,_,_⟩ :=
    co_strength_transport_join_l CM wf hw zero P Q R pq qr
  obtain_dep ⟨v',w',_,_,_,_,_,old',a',_,V',A',vi',wi',vz',vk',va',zj',kj',aj',_,_,_,_,_,_,_,_,pre',_,_⟩ :=
    co_strength_transport_join_l CM wf hw zero P Q' R pq' q'r
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  have s : M.SuccessorOf (w 1) R.k.val := wi ▸ (show M.SuccessorOf (w 1) (w 10) from a.2.1)
  have s' : M.SuccessorOf (w' 1) R.k.val := wi' ▸ (show M.SuccessorOf (w' 1) (w' 10) from a'.2.1)
  have b : Rd_entry_d R.k.val (w 11) (w 3) := wi ▸ (show Rd_entry_d (w 10) (w 11) (w 3) from a.2.2.2.1)
  have b' : Rd_entry_d R.k.val (w' 11) (w' 3) := wi' ▸ (show Rd_entry_d (w' 10) (w' 11) (w' 3) from a'.2.2.2.1)
  obtain_dep ⟨tr,m⟩ := (co_member0_iff_l K₀).mp (show Co_member0_d (w 11) (w 12) (w 13) from a.2.2.2.2.1)
  obtain_dep ⟨tr',m'⟩ := (co_member0_iff_l K₀).mp (show Co_member0_d (w' 11) (w' 12) (w' 13) from a'.2.2.2.2.1)
  obtain_dep ⟨_,_,_,eN,eG,eH,_,_,_,_⟩ := co_history_unique_l Z wf hw zero P root A A' s s' b b' m m' tr tr' zj zj' kj kj' aj aj'
  exact_pack ⟨v,v',w,old,old',a,owned,vi,vi',wi,V,V',A,vz,vk,va,vz',vk',va',pre,
    fun i hi => eN.symm ▸ eG.symm ▸ eH.symm ▸ pre' i hi⟩

end YesMetaZFC.SetTheory.Pmax
