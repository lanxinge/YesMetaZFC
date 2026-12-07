import YesMetaZFC.SetTheory.Pmax.Closure.DescendingHistory
import YesMetaZFC.SetTheory.Pmax.Closure.CommonUltrafilter
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.CountableClub

/-! # 原下降链极限档案的实际行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal FilterZF
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Cl_limit_code_d / cl_limit_code_m (ω z δ a E i r) in M using K, K.1 :=
  ⟪∃ p, ∃ v : 19, rd_entry0_sat_l(i,p,E) ∧ rt_tuple_sat_l(v,r) ∧ Cl_limit_record_d(ω,z,δ,a,p,v)⟫

variable (K : M.Models KP) in
private set_predicate Cl_initial_archive_d / cl_initial_archive_m (ω z δ a E i r) in M using K, K.1 :=
  ⟪Cl_limit_code_d(ω,z,δ,a,E,i,r) ∧ ∃ j ∈ ω, i ∈ j ∧ ∃ q W, rd_entry0_sat_l(j,q,E) ∧ r ∈ W ∧
    ∃ v : 19, Cl_limit_record_d(ω,z,δ,a,q,v) ∧ Formula.satisfies_extensionalEq_iff_eq(v[12] ,W)⟫

variable (k : Fin 19) in
set_predicate Cl_record_column_d / cl_record_column_m (F i y) in M using (Extensional M) :=
  ⟪∃ r, ∃ v : 19, rd_entry0_sat_l(i,r,F) ∧ rt_tuple_sat_l(v,r) ∧ Formula.satisfies_extensionalEq_iff_eq(v[k] ,y)⟫

section Read
variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 极限档案的根载体由三元组确定，所以档案中的根高度是原条件的实际高度。 -/
theorem cl_limit_record_root_height_l {ω Ω z δ a p : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) {v : Fin 19 → M.Domain}
    (h : Cl_limit_record_d ω z δ a p v) : v 7 = P.k.val := by
  obtain_dep ⟨_,_,_,_,_,D,S,code,_,height⟩ := h
  have eq := rt_tuple_inj_l code P.code
  have hd : D = P.D := congrFun eq 0
  exact cl_upper_height_unique_l Z (hd ▸ height) (cl_condition_height_l Z P)

/-- 从原条件码和公共末坐标读回完整的实际迭代、根腿及理想像。 -/
theorem cl_limit_record_read_l {ω Ω z δ a p P₀ : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    {v : Fin 19 → M.Domain} (h : Cl_limit_record_d ω z δ a p v) :
    Co_trans_history_d Z ω z P.c P.k.val P.J.val (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      M.SuccessorOf (v 1) δ ∧ Rd_entry_d δ (v 11) (v 3) ∧ M.TransitiveSet (v 12) ∧
      Smem_d I (v 11) (v 12) (v 13) ∧ It_map_d (v 4) z δ (v 14) ∧
      Rd_entry_d P.k.val δ (v 14) ∧ Rd_entry_d P.a.val a (v 14) ∧ Rd_entry_d P.J.val (v 15) (v 14) ∧
      Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) z P.k.val P.J.val := by
  obtain_dep ⟨cert,hz,hl,hb,kj,D,S,code,chart,height⟩ := h
  change v 6 = z at hz
  have eq := rt_tuple_inj_l code P.code
  have hd : D = P.D := congrFun eq 0
  have hJ : v 8 = P.J.val := congrFun eq 1
  have ha : v 16 = P.a.val := congrFun eq 2
  obtain_dep ⟨_,src⟩ := (co_member0_iff_l K).mp chart
  have hc : v 9 = P.c := (smem_unique_l I Z.1 (hd ▸ src) P.src).1
  have hκ : v 7 = P.k.val := cl_upper_height_unique_l Z (hd ▸ height) (cl_condition_height_l Z P)
  obtain_dep ⟨hist,last,init,tip,sm,arrow,ij,ab,_⟩ := cert
  have history : Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) z P.k.val P.J.val := by
    change Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) at hist
    simpa only [hz,hκ,hJ] using hist
  have init' : Rd_entry_d z P.c (v 3) := hz ▸ hc ▸ (show Rd_entry_d (v 6) (v 9) (v 3) from init)
  obtain_dep ⟨tr,terminal⟩ := (co_member0_iff_l K).mp sm
  exact_pack ⟨co_history_eval_transitive_l Z hw init' root history,
    hl ▸ (show M.SuccessorOf (v 1) (v 10) from last),hl ▸ (show Rd_entry_d (v 10) (v 11) (v 3) from tip),
    tr,terminal,hz ▸ hl ▸ it_map0_iff_l.mp arrow,hκ ▸ (show Rd_entry_d (v 7) δ (v 14) from kj),
    ha ▸ hb ▸ (show Rd_entry_d (v 16) (v 17) (v 14) from ab),hJ ▸ (show Rd_entry_d (v 8) (v 15) (v 14) from ij),history⟩

private theorem cl_limit_record_identify_l {ω Ω z δ a p P₀ α T N G H d W U f J : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    {v : Fin 19 → M.Domain} (h : Cl_limit_record_d ω z δ a p v)
    (lw : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H) (sw : M.SuccessorOf α δ)
    (ew : Rd_entry_d δ d N) (tw : M.TransitiveSet W) (mw : Smem_d I d W U) (zw : It_map_d G z δ f)
    (kw : Rd_entry_d P.k.val δ f) (aw : Rd_entry_d P.a.val a f) (jw : Rd_entry_d P.J.val J f) :
    v 1 = α ∧ v 2 = T ∧ v 3 = N ∧ v 4 = G ∧ v 5 = H ∧
      v 11 = d ∧ v 12 = W ∧ v 13 = U ∧ v 14 = f ∧ v 15 = J := by
  obtain_dep ⟨lv,sv,ev,tv,mv,zv,kv,av,jv,_⟩ := cl_limit_record_read_l Z hw P root h
  obtain_dep ⟨h₁,_,h₂,h₃,h₄,h₅,h₁₁,h₁₂,h₁₃,h₁₄⟩ := co_history_unique_l Z wf hw zero P root lv lw
    sv sw ev ew mv mw tv tw zv zw kv kw av aw
  have m := lv.diagram.elementary z δ (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zv lv.first ev P.src.1 mv.1
  exact_pack ⟨h₁,h₂,h₃,h₄,h₅,h₁₁,h₁₂,h₁₃,h₁₄,m.1.1.1.2 _ _ _ jv (h₁₄.symm ▸ jw)⟩

/-- 独立选取的校验记录只在辅助有界证书上可能不同，原图和末理想由历史唯一性确定。 -/
theorem cl_limit_record_eq_l {ω Ω z δ a p P₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    {v w : Fin 19 → M.Domain} (h : Cl_limit_record_d ω z δ a p v) (h' : Cl_limit_record_d ω z δ a p w) :
    v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3 ∧ v 4 = w 4 ∧ v 5 = w 5 ∧
      v 11 = w 11 ∧ v 12 = w 12 ∧ v 13 = w 13 ∧ v 14 = w 14 ∧ v 15 = w 15 := by
  obtain_dep ⟨lw,sw,ew,tw,mw,zw,kw,aw,jw,_⟩ := cl_limit_record_read_l Z hw P root h'
  exact cl_limit_record_identify_l Z wf hw zero P root h lw sw ew tw mw zw kw aw jw

end Read

section Theory
variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 从真实极限档案恢复末行公理及其原生第一不可数序数。 -/
theorem cl_limit_record_theory_l {ω Ω z δ a p : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (P : Co_pmax_condition_d Z ω Ω z p)
    {v : Fin 19 → M.Domain} (record : Cl_limit_record_d ω z δ a p v) :
    ∃ c R B, ∃ src : Co_row_d Z ω c (v 12) R δ (v 15) B,
      let W := smdl_structure_l I (R := R) src.model.1.2.1
      Sep_schema_d W ∧ ∃ wY : M.mem ω (v 12), W.IsOmega ⟨ω,wY⟩ ∧
        W.IsHartogsNumber (kp_pair_l src.kp) ⟨δ,src.kappa_mem⟩ ⟨ω,wY⟩ := by
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,_,tip,tr,src,zv,kv,_,jv,_⟩ := cl_limit_record_read_l Z hw P root record
  have map := hist.diagram.elementary z δ (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zv hist.first tip P.src.1 src.1
  obtain_dep ⟨κ,L,B,kk,jj,_,row⟩ := root.image_l Z hw tr src map
  have eκ := map.1.1.1.2 _ _ _ kk kv
  have eJ := map.1.1.1.2 _ _ _ jj jv
  subst κ L
  exact_pack ⟨v 11,v 13,B,row,Co_zf_core_d.separates_l (map.native_models_l Z hw P.src.1 src.1 P.circle.core),
    cl_condition_native_height_l Z hw P tr src map kv row.kp⟩

end Theory

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 收集所有根的实际极限档案，同时保留每一个所选档案属于哪一个晚行的见证。 -/
theorem cl_descending_limit_records_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F A, M.IsLimitOrdinal δ ∧ M.mem δ Ω ∧ M.IsSetFunctionFromTo I F ω A ∧
      (∀ x, M.mem x δ ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.k.val) ∧
      (∀ x, M.mem x a ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.a.val) ∧
      ∀ i r, Rd_entry_d i r F → Cl_initial_archive_d ω z δ a E i r := by
  have row i (iw : M.mem i ω) : ∃ j p q, Rd_entry_d i p E ∧ Rd_entry_d j q E ∧ M.SuccessorOf j i ∧
      Nonempty (Co_pmax_condition_d Z ω Ω z p) ∧ Nonempty (Co_pmax_condition_d Z ω Ω z q) := by
    obtain_dep ⟨p,ip⟩ := (dom i).mp iw
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨q,jq⟩ := (dom j).mp jw
    obtain_dep ⟨P,Q,_⟩ := step s ip jq
    exact_pack ⟨j,p,q,ip,jq,s,⟨P⟩,⟨Q⟩⟩
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨j,p,q,ip,jq,s,⟨P⟩,⟨Q⟩⟩ := row i iw
  obtain_dep ⟨δ,a,α,T,N,G,H,d,Y,S,f,β,T',N',G',H',b,W,U,g,lim,bound,ha,hb,hist,next,
    yd,ty,sy,zf,wb,tw,sv,zg,kf,kg,ap,aq,readκ,reada,inside⟩ :=
    cl_descending_archive_l CM wf hw zero hΩ P Q chain dom ip jq s.predecessor_mem step
  let φ : BinarySchema 5 := {
    code := closedₛ cl_initial_archive_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [ω,z,δ,a,E].get i,fun _ => E⟩
  have sat i r : φ.denote ρ i r ↔ Cl_initial_archive_d ω z δ a E i r := readₛ cl_initial_archive_sat_l K ..
  have wj {j q} (jq : Rd_entry_d j q E) := (dom j).mpr ⟨q,jq⟩
  obtain_dep ⟨A,F,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun i iw => by
    obtain_dep ⟨j,p,q,ip,jq,s,⟨P⟩,⟨Q⟩⟩ := row i iw
    obtain_dep ⟨δ',a',α,T,N,G,H,d,Y,S,f,β,T',N',G',H',b,W,U,g,lim,bound,ha,hb,hist,next,
      yd,ty,sy,zf,wb,tw,sv,zg,kf,kg,ap,aq,κ',a'',inside⟩ :=
      cl_descending_archive_l CM wf hw zero hΩ P Q chain dom ip jq s.predecessor_mem step
    have hκ := Z.1.eq_of_same_members δ' δ (fun x => (κ' x).trans (readκ x).symm)
    have ha := Z.1.eq_of_same_members a' a (fun x => (a'' x).trans (reada x).symm)
    subst δ' a'
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,jU,_,r,v,rW,code,cert,_⟩ := inside
    obtain_dep ⟨k,q',s',jq',kq',sk,⟨Q'⟩,⟨S'⟩⟩ := row j (wj jq)
    obtain_dep ⟨η,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ηκ,ca,comp⟩ :=
      cl_descending_archive_l CM wf hw zero hΩ Q' S' chain dom jq' kq' sk.predecessor_mem step
    have ηδ := Z.1.eq_of_same_members η δ (fun x => (ηκ x).trans (readκ x).symm)
    have ea := Z.1.eq_of_same_members c a (fun x => (ca x).trans (reada x).symm)
    subst η c
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,_,cert',_⟩ := comp
    have eq := chain.2 j q' q jq' jq
    obtain_dep ⟨_,base⟩ := Q.row_l Z wf hw
    have ⟨_,_,_,_,_,_,wy,_,_,_⟩ :=
      cl_limit_record_identify_l Z wf hw zero Q base (eq ▸ cert') next hb wb tw sv zg kg aq jU
    exact ⟨r,(sat i r).mpr ⟨⟨p,v,ip,code,cert⟩,j,wj jq,s.predecessor_mem,q,W,jq,rW,w,eq ▸ cert',wy⟩⟩)
  exact_pack ⟨δ,a,F,A,lim,bound,fn,readκ,reada,fun i r ir => (sat i r).mp (read i r ir)⟩

/-- 对同一份实际记录表投影，得到仍以原自然数为定义域的精确列。 -/
theorem cl_record_column_l {ω A F : M.Domain} (fn : M.IsSetFunctionFromTo I F ω A)
    (records : ∀ i r, Rd_entry_d i r F → ∃ v : Fin 19 → M.Domain, Rt_tuple_d v r) (k : Fin 19) :
    ∃ C, M.IsSetFunction I C ∧ M.IsDomainOf I ω C ∧ ∀ i y, Rd_entry_d i y C ↔ Cl_record_column_d k F i y := by
  obtain_dep ⟨B,tr,ab,_⟩ := ZF.tc_exists_l I Z A
  let φ : BinarySchema 1 := {
    code := closedₛ[cl_record_column_m_freeClosed k _ _ _ rfl rfl rfl] cl_record_column_m k (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat i y : φ.denote ρ i y ↔ Cl_record_column_d k F i y := readₛ cl_record_column_sat_l k Z.1 ..
  obtain_dep ⟨C,cf,cr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := B)
    (fun i iw => by
      obtain_dep ⟨r,_,ir⟩ := fn.2.2 i iw
      obtain_dep ⟨v,vr⟩ := records i r ir
      exact ⟨v k,(sat i (v k)).mpr ⟨r,v,ir,vr,rfl⟩⟩)
    (fun i _ x y hx hy => by
      obtain_dep ⟨r,v,ir,vr,vx⟩ := (sat i x).mp hx
      obtain_dep ⟨s,w,is,ws,wy⟩ := (sat i y).mp hy
      have eq := fn.1.2 i r s ir is
      exact vx.symm.trans ((congrFun (rt_tuple_inj_l vr (eq.symm ▸ ws)) k).trans wy))
    (fun i y _ iy => by
      obtain_dep ⟨r,v,ir,vr,vy⟩ := (sat i y).mp iy
      exact vy ▸ Rt_tuple_d.members_l (show Rt_tuple_d v r from vr) tr (tr A ab r (fn.output_mem_of_pairMember ir)) k)
  exact ⟨C,cf.1,cf.2.1,fun i y => (cr i y).trans ⟨fun h => (sat i y).mp h.2,
    fun ⟨r,v,ir,vr,vy⟩ => ⟨fn.input_mem_of_pairMember ir,(sat i y).mpr ⟨r,v,ir,vr,vy⟩⟩⟩⟩

/-- 同一张原链上的档案、载体、理想三列及其实际并。 -/
structure Cl_row_core_d (ω Ω z δ a E F N J X : M.Domain) : Prop where
  archives : M.IsSetFunction I F ∧ M.IsDomainOf I ω F
  models : M.IsSetFunction I N ∧ M.IsDomainOf I ω N
  ideals : M.IsSetFunction I J ∧ M.IsDomainOf I ω J
  code : ∀ i r, Rd_entry_d i r F → Cl_limit_code_d ω z δ a E i r
  row : ∀ i Y L, Rd_entry_d i Y N → Rd_entry_d i L J →
    ∃ p, ∃ _P : Co_pmax_condition_d Z ω Ω z p, ∃ r, ∃ v : Fin 19 → M.Domain,
      Rd_entry_d i p E ∧ Rd_entry_d i r F ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧
      v 12 = Y ∧ v 15 = L
  theory : ∀ i Y L, Rd_entry_d i Y N → Rd_entry_d i L J → ∃ c R B,
    ∃ source : Co_row_d Z ω c Y R δ L B,
      let W := smdl_structure_l I (R := R) source.model.1.2.1
      Sep_schema_d W ∧ ∃ wY : M.mem ω Y, W.IsOmega ⟨ω,wY⟩ ∧
        W.IsHartogsNumber (kp_pair_l source.kp) ⟨δ,source.kappa_mem⟩ ⟨ω,wY⟩
  link : ∀ {i j Y W L U}, M.mem i j → Rd_entry_d i Y N → Rd_entry_d i L J →
    Rd_entry_d j W N → Rd_entry_d j U J → M.mem Y W ∧ Co_ns_trace0_d L Y U ∧
      (∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f Y δ) ∧
      ∃ p r, ∃ v : Fin 19 → M.Domain, Rd_entry_d i p E ∧ Kh_counted_in_d W ω p ∧ M.mem r W ∧
        Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L
  union : ∀ x, M.mem x X ↔ ∃ i, M.mem i ω ∧ ∃ Y, Rd_entry_d i Y N ∧ M.mem x Y
  transitive : M.TransitiveSet X

/-- 同时后继需要整个载体并的实际可数性。第一不可数末端只保留行表核心。 -/
structure Cl_limit_row_table_d (ω Ω z δ a E F N J X : M.Domain) : Prop
    extends Cl_row_core_d CM ω Ω z δ a E F N J X where
  count : M.CardinalLessOrEqual I X ω

/-- 从原下降链的相邻加强直接得到同一张极限行表及真实可数并。 -/
theorem cl_descending_limit_table_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F N J X, M.IsLimitOrdinal δ ∧ M.mem δ Ω ∧ Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧
      (∀ x, M.mem x δ ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.k.val) ∧
      (∀ x, M.mem x a ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.a.val) ∧
      (∀ i r, Rd_entry_d i r F → M.mem r X) := by
  obtain_dep ⟨δ,a,F,A,lim,bound,fn,readκ,reada,archive⟩ := cl_descending_limit_records_l CM wf hw zero hΩ chain dom step
  have cert i r (ir : Rd_entry_d i r F) := (archive i r ir).1
  have records i r (ir : Rd_entry_d i r F) : ∃ v : Fin 19 → M.Domain, Rt_tuple_d v r := by
    obtain_dep ⟨_,v,_,vr,_⟩ := cert i r ir
    exact ⟨v,vr⟩
  obtain_dep ⟨N,nf,nd,nr⟩ := cl_record_column_l CM fn records 12
  obtain_dep ⟨J,jf,jd,jr⟩ := cl_record_column_l CM fn records 15
  have rows i Y L (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) :
      ∃ p, ∃ P : Co_pmax_condition_d Z ω Ω z p, ∃ r, ∃ v : Fin 19 → M.Domain,
        Rd_entry_d i p E ∧ Rd_entry_d i r F ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧
        v 12 = Y ∧ v 15 = L := by
    obtain_dep ⟨r,v,ir,vr,vy⟩ := (nr i Y).mp iy
    obtain_dep ⟨s,w,is,ws,wl⟩ := (jr i L).mp il
    have rs := fn.1.2 i r s ir is
    have vw := rt_tuple_inj_l vr (rs.symm ▸ ws)
    obtain_dep ⟨p,u,ip,ur,h⟩ := cert i r ir
    have uv : u = v := rt_tuple_inj_l ur vr
    obtain_dep ⟨k,si,kw⟩ := hw.1.2 i ((dom i).mpr ⟨p,ip⟩)
    obtain_dep ⟨q,kq⟩ := (dom k).mp kw
    obtain_dep ⟨P,_,_⟩ := step si ip kq
    exact_pack ⟨p,P,r,v,ip,ir,vr,uv ▸ h,vy,(congrFun vw 15).trans wl⟩
  have theory i Y L (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) : ∃ c R B,
      ∃ source : Co_row_d Z ω c Y R δ L B,
        let W := smdl_structure_l I (R := R) source.model.1.2.1
        Sep_schema_d W ∧ ∃ wY : M.mem ω Y, W.IsOmega ⟨ω,wY⟩ ∧
          W.IsHartogsNumber (kp_pair_l source.kp) ⟨δ,source.kappa_mem⟩ ⟨ω,wY⟩ := by
    obtain_dep ⟨p,P,r,v,_,_,_,cert,hy,hj⟩ := rows i Y L iy il
    exact hy ▸ hj ▸ cl_limit_record_theory_l Z wf hw P cert
  have links {i j Y W L U} (ij : M.mem i j) (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
      (jw : Rd_entry_d j W N) (ju : Rd_entry_d j U J) : M.mem Y W ∧ Co_ns_trace0_d L Y U ∧
      (∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I f Y δ) ∧
      ∃ p r, ∃ v : Fin 19 → M.Domain, Rd_entry_d i p E ∧ Kh_counted_in_d W ω p ∧ M.mem r W ∧
        Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L := by
    obtain_dep ⟨p,P,r,v,ip,_,_,cv,vy,vl⟩ := rows i Y L iy il
    obtain_dep ⟨q,Q,s,w,jq,_,_,cw,ww,wu⟩ := rows j W U jw ju
    obtain_dep ⟨δ',a',α,T,N₀,G,H,d,Y',S,f,β,T',N',G',H',b,W',V,g,_,_,ha,hb,hist,next,
      yd,ty,sy,zf,wb,tw,sv,zg,kf,kg,ap,aq,κ',a'',inside⟩ :=
      cl_descending_archive_l CM wf hw zero hΩ P Q chain dom ip jq ij step
    have hκ := Z.1.eq_of_same_members δ' δ (fun x => (κ' x).trans (readκ x).symm)
    have hp := Z.1.eq_of_same_members a' a (fun x => (a'' x).trans (reada x).symm)
    subst δ' a'
    obtain_dep ⟨_,_,size,count,_,_,_,_,_,_,yW,_,_,K₀,K₁,kf',kg',trace,r',v',rW,vr,cr,_,_,_,_,_,v'Y,_,v'K⟩ := inside
    obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    obtain_dep ⟨_,root'⟩ := Q.row_l Z wf hw
    obtain_dep ⟨_,_,_,_,_,_,eY,_,_,eL⟩ := cl_limit_record_eq_l Z wf hw zero P root cv cr
    obtain_dep ⟨_,_,_,_,_,_,eW,_,_,eU⟩ := cl_limit_record_identify_l Z wf hw zero Q root' cw next hb wb tw sv zg kg aq kg'
    have ey := v'Y.symm.trans (eY.symm.trans vy)
    have el := v'K.symm.trans (eL.symm.trans vl)
    have ew := eW.symm.trans ww
    have eu := eU.symm.trans wu
    exact_pack ⟨ey ▸ ew ▸ yW,ey ▸ el ▸ eu ▸ trace,ey ▸ ew ▸ size,
      p,r',v',ip,ew ▸ count,ew ▸ rW,vr,cr,v'Y.trans ey,v'K.trans el⟩
  have small i Y (iy : Rd_entry_d i Y N) : M.CardinalLessOrEqual I Y ω := by
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i ((nd i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨L,il⟩ := (jd i).mp ((nd i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨W,jW⟩ := (nd j).mp jw
    obtain_dep ⟨U,jU⟩ := (jd j).mp jw
    obtain_dep ⟨_,_,⟨f,_,hf⟩,_⟩ := links s.predecessor_mem iy il jW jU
    obtain_dep ⟨g,hg⟩ := (hΩ.2 δ lim.1).mp bound
    exact ZF.exists_compositionInjection Z I hf hg
  obtain_dep ⟨B,ran⟩ := rd_fun_exists_l K .range N N N
  obtain_dep ⟨X,un⟩ := KP.exists_union K B
  have u x : M.mem x X ↔ ∃ i Y, Rd_entry_d i Y N ∧ M.mem x Y := (un x).trans
    ⟨fun ⟨Y,yb,xy⟩ => by obtain_dep ⟨i,iy⟩ := (ran Y).mp yb; exact ⟨i,Y,iy,xy⟩,
      fun ⟨i,Y,iy,xy⟩ => ⟨Y,(ran Y).mpr ⟨i,iy⟩,xy⟩⟩
  have nB : M.IsSetFunctionFromTo I N ω B := ⟨nf,nd,fun i iw => by
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    exact ⟨Y,(ran Y).mpr ⟨i,iy⟩,iy⟩⟩
  have cx := ZFC.cc_union_countable_l I CM hw nB u (fun Y yB => by
    obtain_dep ⟨i,iy⟩ := (ran Y).mp yB
    exact small i Y iy)
  have tr : M.TransitiveSet X := by
    intro x xx y yx
    obtain_dep ⟨i,Y,iy,xy⟩ := (u x).mp xx
    obtain_dep ⟨L,il⟩ := (jd i).mp ((nd i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨_,_,_,src,_⟩ := theory i Y L iy il
    exact (u y).mpr ⟨i,Y,iy,src.transitive x xy y yx⟩
  exact_pack ⟨δ,a,F,N,J,X,lim,bound,⟨⟨⟨fn.1,fn.2.1⟩,⟨nf,nd⟩,⟨jf,jd⟩,cert,rows,theory,links,
    fun x => (u x).trans ⟨fun ⟨i,Y,iy,xy⟩ => ⟨i,(nd i).mpr ⟨Y,iy⟩,Y,iy,xy⟩,
      fun ⟨i,_,Y,iy,xy⟩ => ⟨i,Y,iy,xy⟩⟩,tr⟩,cx⟩,readκ,reada,fun i r ir => by
    obtain_dep ⟨j,jω,_,q,W,jq,rW,w,cw,wy⟩ := (archive i r ir).2
    obtain_dep ⟨Y,jY⟩ := (nd j).mp jω
    obtain_dep ⟨U,jU⟩ := (jd j).mp jω
    obtain_dep ⟨q',Q,_,v,jq',_,_,cv,vy,_⟩ := rows j Y U jY jU
    have eq := chain.2 j q q' jq jq'
    obtain_dep ⟨_,base⟩ := Q.row_l Z wf hw
    have ⟨_,_,_,_,_,_,e,_,_,_⟩ := cl_limit_record_eq_l Z wf hw zero Q base (eq ▸ cw) cv
    exact (u r).mpr ⟨j,Y,jY,(wy.symm.trans (e.trans vy)) ▸ rW⟩⟩

/-- 由真实成员关系和后行传递性读出载体嵌套。 -/
theorem Cl_limit_row_table_d.nested_l {ω Ω z δ a E F N J X i j Y W : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (ij : M.mem i j) (iy : Rd_entry_d i Y N) (jw : Rd_entry_d j W N) : M.MemberSubset Y W := by
  obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp ((h.models.2 i).mpr ⟨Y,iy⟩)
  obtain_dep ⟨U,ju⟩ := (h.ideals.2 j).mp ((h.models.2 j).mpr ⟨W,jw⟩)
  obtain_dep ⟨_,_,_,src,_⟩ := h.theory j W U jw ju
  exact src.transitive Y (h.link ij iy il jw ju).1

theorem Cl_limit_row_table_d.compatible_l {ω Ω z δ a E F N J X i j Y L U A : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (ij : M.mem i j) (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) (ju : Rd_entry_d j U J)
    (ay : M.mem A Y) : M.mem A L ↔ M.mem A U := by
  obtain_dep ⟨W,jw⟩ := (h.models.2 j).mp ((h.ideals.2 j).mpr ⟨U,ju⟩)
  have tr := (h.link ij iy il jw ju).2.1
  exact ⟨fun aL => (tr.1 A aL).2,fun aU => tr.2 A ay aU⟩

/-- 真实极限行表上的任一行内正集都能作为共同正规超滤子的种子。 -/
theorem Cl_limit_row_table_d.seed_l {ω Ω z δ a E F N J X i Y L p : M.Domain} (hw : M.IsOmega ω)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) (py : M.mem p Y) (positive : Id_pos_d δ L p) :
    ∃ K₀ U, (∀ A, M.mem A K₀ ↔ ∃ j V, Rd_entry_d j V J ∧ M.mem A V) ∧
      M.mem p U ∧ M.MemberSubset U X ∧ Sf_ultra_d X δ U ∧ Cl_normal_d X δ U ∧
      ∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U := by
  apply cl_chain_seed_ultra_l K (ZF.separates_l Z) hw h.count (hw.isOrdinal K) h.models.1 h.models.2 h.ideals.1 h.ideals.2 h.union
    (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) ?_
    (fun _ _ _ _ _ ij iy il ju _ => Cl_limit_row_table_d.compatible_l CM h ij iy il ju) iy il py positive
  · intro i Y L iy il
    obtain_dep ⟨c,R,B,src,_⟩ := h.theory i Y L iy il
    exact_pack ⟨c,R,src.transitive,src.model,src.kp,⟨δ,src.kappa_mem⟩,⟨L,src.ideal_mem⟩,rfl,rfl,src.ideal,src.normal⟩

end YesMetaZFC.SetTheory.Pmax
