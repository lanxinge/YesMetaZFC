import YesMetaZFC.SetTheory.Pmax.Closure.DenseHeight
import YesMetaZFC.SetTheory.Pmax.Closure.SeededLimitTable
import YesMetaZFC.SetTheory.Pmax.Closure.SeededLowerBoundSyntax

/-! # 指定种子保留到实际严格下界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 由实际滤子和其对应的临界点读出正规种子，随后固定该点直到末行。 -/
theorem cl_limit_record_seed_image_l {ω Ω z p β b δ s U A f : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) {v : Fin 19 → M.Domain}
    (record : Cl_limit_record_d ω z β b p v)
    (succ : M.SuccessorOf s δ) (sb : M.mem s β) (sU : Rd_entry_d s U (v 5)) (aU : M.mem A U)
    (zf : It_map_d (v 4) z δ f) (kf : Rd_entry_d (v 7) δ f) :
    ∃ g B, It_map_d (v 4) δ β g ∧ Rd_entry_d A B g ∧ M.mem δ B := by
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,len,tip,_,last,_,_,_,_,_⟩ := cl_limit_record_read_l Z hw P root record
  have ob := hist.diagram.order.ordinal.mem len.predecessor_mem
  have sα := (len s).mpr (.inl sb)
  have dα := (len δ).mpr (.inl (ob.transitive s sb δ succ.predecessor_mem))
  obtain_dep ⟨c,D,R,dc,trD,src⟩ := hist.rows δ dα
  obtain_dep ⟨d,Y,T,sd,trY,dst⟩ := hist.rows s sα
  have rootMap := hist.diagram.elementary z δ f P.c P.D P.R c D R zf hist.first dc P.src.1 src.1
  have kδ : Rd_entry_d P.k.val δ f := cl_limit_record_root_height_l Z P record ▸ kf
  obtain_dep ⟨ν,J,P₀,kν,aJ,_,row⟩ := root.image_l Z hw trD src rootMap
  have eqν := rootMap.1.1.1.2 _ _ _ kν kδ
  subst ν
  obtain_dep ⟨V,sV,step⟩ := hist.steps.2 s δ sα succ
  have eqU := hist.steps.1.2 s V U sV sU
  subst V
  obtain ⟨g₀,sg₀⟩ := hist.leg_l Z sα (.inr succ.predecessor_mem)
  have actual := step f δ J c D R d Y T g₀ zf kδ aJ dc src.1 sd dst.1 sg₀
  obtain_dep ⟨η,dη,dlt,_,ultra,seed⟩ := co_succ_seed_l Z hw trD src row.kp row.kappa_mem
    row.power_mem row.ideal_mem row.limit row.theory row.power row.bounded row.ideal row.normal trY dst actual
  have em := hist.diagram.elementary δ s g₀ c D R d Y T sg₀ dc sd src.1 dst.1
  obtain_dep ⟨A₀,aY,img⟩ := em.1.1.2.2 A (trD P₀ row.power_mem A (ultra A aU))
  have dA := (seed A A₀ (ultra A aU) img).mpr aU
  have zδ := hist.diagram.order.forward _ _ (hist.diagram.map_bound_l Z zf)
  have zs : M.mem z s := zδ.elim (fun eq => eq.symm ▸ succ.predecessor_mem)
    ((ob.mem sb).transitive δ succ.predecessor_mem z)
  obtain_dep ⟨j,zj⟩ := hist.leg_l Z sα (.inr zs)
  have kη := hist.diagram.comp z δ s f g₀ j zf sg₀ zj P.k.val δ η kδ dη
  obtain_dep ⟨r,sr⟩ := hist.leg_l Z len.predecessor_mem (.inr sb)
  have fixed := co_history_tail_fixed_l Z wf hw zero hist.diagram hist.linear hist.steps hist.limits
    (fun _ _ t => hist.model_l Z t) root hist.first sd dst trY zj kη β len.predecessor_mem (.inr sb) r sr δ dlt
  have tail := hist.diagram.elementary s β r d Y T (v 11) (v 12) (v 13) sr sd tip dst.1 last.1
  obtain_dep ⟨B,_,AB⟩ := tail.1.1.2.2 A₀ aY
  obtain_dep ⟨g,dg⟩ := hist.leg_l Z len.predecessor_mem (.inr (ob.transitive s sb δ succ.predecessor_mem))
  exact ⟨g,B,dg,hist.diagram.comp δ s β g₀ r g sg₀ sr dg A A₀ B img AB,
    (Smap_d.member_l I Z hw dst last tail fixed AB).mp dA⟩

/-- 含带种子实码的任一实际工作条件从该表启动全长调度。
    严格下界有实际保存档案，且种子出现在该下界的对应普通历史中。 -/
theorem Cl_limit_row_table_d.seeded_lower_bound_code_l
    {ω Ω z δ a E F N J X i Y L A : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (ay : M.mem A Y) (pos : Id_pos_d δ L A) :
    ∃ r, Bc_binary_d ω r ∧
      ∀ q (P : Co_pmax_condition_d Z ω Ω z q), M.mem r P.D →
        ∃ q', ∃ P' : Co_pmax_condition_d Z ω Ω z q',
          P'.D = P.D ∧ P'.k.val = P.k.val ∧ P'.J.val = P.J.val ∧
          (∀ j p, Rd_entry_d j p E → ∀ Q : Co_pmax_condition_d Z ω Ω z p,
            Co_pmax_lt_d Z Q P' ∧ Cl_saved_archive_d P'.D ω z P'.k.val P'.a.val P'.J.val p) ∧
          ∀ p, Rd_entry_d i p E → ∀ v w : Fin 19 → M.Domain,
            Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z P'.k.val P'.a.val p w →
            ∃ s U, M.SuccessorOf s δ ∧ M.mem s P'.k.val ∧ Rd_entry_d s U (w 5) ∧ M.mem A U ∧
              It_map_d (w 4) z δ (v 14) ∧ Rd_entry_d (w 7) δ (v 14) := by
  obtain_dep ⟨β,b,F₁,N₁,J₁,V₁,g,d,f₀,f₁,r,D,T,k,_,next,inj,tag,index,bin,iso,seed⟩ :=
    h.seeded_real_l CM wf hw zero hΩ chain dom iy iL ay pos
  have roots j p (jp : Rd_entry_d j p E) : Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
    have jw := (dom j).mpr ⟨p,jp⟩
    obtain_dep ⟨Y,jY⟩ := (next.models.2 j).mp jw
    obtain_dep ⟨L,jL⟩ := (next.ideals.2 j).mp jw
    obtain_dep ⟨p',Q,_,_,jp',_⟩ := next.row j Y L jY jL
    exact ⟨chain.2 j p' p jp' jp ▸ Q⟩
  refine ⟨r,bin,fun q P rP => ?_⟩
  obtain_dep ⟨_,count,own,βκ,initial⟩ := next.decode_condition_l CM wf hw zero inj tag index iso P rP
  let W := smdl_structure_l I (R := P.R) P.src.1.2.1
  let v : Fin 10 → W.Domain := fun j => ⟨_,own j⟩
  have eq : v 0 = P.w := Subtype.ext P.omega_eq.symm
  have rows : Cl_countable_rows_native_d P.kpD P.w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) :=
    eq ▸ initial
  obtain_dep ⟨A₀,_,S,prod,_,fn,genuine,disjoint⟩ := P.ulam_l Z hw
  obtain_dep ⟨F₀,r₀,s₀,v₀,u₀,tape,atZero,slots⟩ :=
    P.scheduled_tape_l CM P.omega_eq (show (v 1).val = z from rfl) wf hw zero hΩ chain roots βκ rows disjoint
  obtain_dep ⟨T₀,Q₀,G₀,H₀,As,L₀,U₀,C₀,D₀,B,b₀,A₁,N₂,J₂,V₂,last⟩ :=
    P.tape_terminal_l CM P.omega_eq (show (v 1).val = z from rfl) wf hw zero hΩ chain roots tape
  have keep : Cl_archive_prefix_d ω z β b P.k.val b₀.val E := by
    have kept := last.tape_archive_prefix_l CM tape atZero slots
    change Cl_archive_prefix_d P.w.val z β b P.k.val b₀.val E at kept
    exact Eq.mp (congrArg (fun w => Cl_archive_prefix_d w z β b P.k.val b₀.val E) P.omega_eq) kept
  obtain_dep ⟨q',P',eD,eK,eJ,ea,lower⟩ := last.lower_bound_l CM P.omega_eq
    (show (v 1).val = z from rfl) wf hw chain dom roots count tape prod (fn0_function_l P.kpD fn).2.1
    (fun p A pa => (genuine p A pa).1)
  refine_pack ⟨q',P',eD,eK,eJ,lower,?_⟩
  intro p ip v_old w prior record
  have iw := (dom i).mpr ⟨p,ip⟩
  obtain ⟨Y₁,iY₁⟩ := (next.models.2 i).mp iw
  obtain ⟨L₁,iL₁⟩ := (next.ideals.2 i).mp iw
  obtain_dep ⟨p',Q,_,u,ip',_,_,early,_,_⟩ := next.row i Y₁ L₁ iY₁ iL₁
  have pp := chain.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨s,U,succ,sβ,sU,aU,zf,kf⟩ := seed p ip v_old u prior early
  have late : Cl_limit_record_d ω z P.k.val b₀.val p w := by simpa only [eK,ea] using record
  have head := keep i p iw ip u w early late s sβ
  have βk : M.mem β P.k.val := (smem_member_l I P.src.1 P.src.2 (v 2) P.k).mp βκ
  have sk := (cl_condition_height_l Z P).2.2.1.transitive β βk s sβ
  have r₇ := (cl_limit_record_root_height_l Z Q early).trans (cl_limit_record_root_height_l Z Q late).symm
  obtain_dep ⟨_,base⟩ := Q.row_l Z wf hw
  obtain_dep ⟨hist,len,_,_,_,_,_,_,_,_⟩ := cl_limit_record_read_l Z hw Q base early
  have δβ := (hist.diagram.order.ordinal.mem len.predecessor_mem).transitive s sβ δ succ.predecessor_mem
  have forward := hist.diagram.order.forward _ _ (hist.diagram.map_bound_l Z zf)
  exact_pack ⟨s,U,succ,eK.symm ▸ sk,(head.filter U).mp sU,aU,
    ((keep i p iw ip u w early late δ δβ).arrows z forward (v_old 14)).mp zf,r₇ ▸ kf⟩

/-- 在原准备背景中，每张实际可数行表的指定正集可保留到同一条链的严格下界。 -/
theorem Cl_limit_row_table_d.seeded_lower_bound_lr_l
    {ω Ω Λ m B₀ K₀ z δ a E F N J X i Y L A α : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (ay : M.mem A Y) (pos : Id_pos_d δ L A) (aΩ : M.mem α Ω) :
    ∃ q, ∃ P : Co_pmax_condition_d Z ω Ω z q, M.mem α P.k.val ∧
      (∀ j p, Rd_entry_d j p E → ∀ Q : Co_pmax_condition_d Z ω Ω z p,
        Co_pmax_lt_d Z Q P ∧ Cl_saved_archive_d P.D ω z P.k.val P.a.val P.J.val p) ∧
      ∀ p, Rd_entry_d i p E → ∀ v w : Fin 19 → M.Domain,
        Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z P.k.val P.a.val p w →
        ∃ s U, M.SuccessorOf s δ ∧ M.mem s P.k.val ∧ Rd_entry_d s U (w 5) ∧ M.mem A U ∧
          It_map_d (w 4) z δ (v 14) ∧ Rd_entry_d (w 7) δ (v 14) := by
  obtain_dep ⟨r,bin,read⟩ := h.seeded_lower_bound_code_l CM wf hw zero hΩ chain dom iy iL ay pos
  obtain_dep ⟨_,Q,_,_,_,_⟩ := h.row i Y L iy iL
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z (hΩ.isCardinal Z I)
  have wH := ZF.h_ordinal_l I Z lim hH wΩ
  have rH := kq_function_hmem_l Z hw lim wΩ hH wH wH (fn0_function_l K bin.1)
  have aH := ZF.h_ordinal_l I Z lim hH aΩ
  obtain_dep ⟨s,rs⟩ := (I).total r α
  have small := (hH s).mp (ZF.h_kpair_limit_l Z hw lim wΩ hH rH aH rs)
  obtain_dep ⟨q,P,owned,_⟩ := co_prepared_counted_in_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc Q small
  obtain_dep ⟨u,us,ru⟩ := (kpair_union_l M rs r).mpr (.inl rfl)
  obtain_dep ⟨v,vs,av⟩ := (kpair_union_l M rs α).mpr (.inr rfl)
  have rP := ((owned.transitive_l us).transitive_l ru).mem_l P.transitive
  have high := co_counted_below_height_l CM P (hΩ.1.mem aΩ) ((owned.transitive_l vs).transitive_l av)
  obtain_dep ⟨q',P',_,eK,_,lower,seed⟩ := read q P rP
  exact ⟨q',P',eK.symm ▸ high,lower,seed⟩

/-- 实际带种子的严格下界直接提供有限反射公式的全部证书。 -/
theorem Cl_limit_row_table_d.limit_step_data_lr_l
    {ω Ω Λ m B₀ K₀ z δ a E F N J X i Y L A α p : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (ay : M.mem A Y) (pos : Id_pos_d δ L A)
    (aΩ : M.mem α Ω) (ip : Rd_entry_d i p E) {v : Fin 19 → M.Domain} (prior : Cl_limit_record_d ω z δ a p v) :
    ∃ q, ∃ P : Co_pmax_condition_d Z ω Ω z q,
      Cl_limit_step_data_d ω z α E p δ A (v 14) q P.D P.J.val P.a.val P.k.val := by
  obtain_dep ⟨q,P,high,lower,seed⟩ := h.seeded_lower_bound_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas
    baire tc chain dom iy iL ay pos aΩ
  have archives j r (jr : Rd_entry_d j r E) : Kh_counted_in_d P.D ω r ∧
      Cl_saved_archive_d P.D ω z P.k.val P.a.val P.J.val r := by
    have jw := (dom j).mpr ⟨r,jr⟩
    obtain_dep ⟨Y,jY⟩ := (h.models.2 j).mp jw
    obtain_dep ⟨L,jL⟩ := (h.ideals.2 j).mp jw
    obtain_dep ⟨r',Q,_,_,jr',_⟩ := h.row j Y L jY jL
    have eq := chain.2 j r' r jr' jr
    subst r'
    obtain_dep ⟨lt,saved⟩ := lower j r jr Q
    exact ⟨lt.1,saved⟩
  refine_pack ⟨q,P,P.code,cl_condition_height_l Z P,high,?_,?_⟩
  · intro j jw
    obtain_dep ⟨r,jr⟩ := (dom j).mp jw
    have a := archives j r jr
    exact ⟨r,a.1.mem_l P.transitive,jr,a⟩
  · obtain_dep ⟨w,own,record,ideal⟩ := (archives i p ip).2
    obtain_dep ⟨s,U,succ,sk,sU,aU,zf,kf⟩ := seed p ip v w prior record
    obtain_dep ⟨k,zt,kf'⟩ := zf
    exact_pack ⟨s,sk,succ,w,own,record,ideal,U,(rd_entry_transitive_l P.transitive (own 5) sU).2,sU,aU,
      (rd_entry_transitive_l P.transitive (own 4) kf').2,⟨k,zt,kf'⟩,kf⟩

end YesMetaZFC.SetTheory.Pmax
