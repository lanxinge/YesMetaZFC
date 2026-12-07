import YesMetaZFC.SetTheory.Pmax.Condition.OrderCompatible
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex
import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalInside

/-! # 实际加强档案的原有界读取 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Cl_upper_height_d / cl_upper_height_m (D ω k) in M using K, K.1 :=
  ⟪k ∈ D ∧ ω ∈ D ∧ KP.ord0_sat_l(k) ∧
    ∀ i ∈ D, KP.ord0_sat_l(i) → (i ∈ k ↔ ∃ f ∈ D, Co_inj0_d(i,ω,f))⟫

variable (K : M.Models KP) in
set_predicate Cl_archive_shape_d / cl_archive_shape_m (D ω z c κ J a v:19) in M using K, K.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(v[6] ,z) ∧ Formula.satisfies_extensionalEq_iff_eq(v[7] ,κ) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[8] ,J) ∧ Formula.satisfies_extensionalEq_iff_eq(v[9] ,c) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[16] ,a) ∧ Cl_upper_height_d(D,ω,v[10] ) ∧ rd_entry0_sat_l(κ,v[10] ,v[14] )⟫

variable (K : M.Models KP) in
/-- 极限档案的根由原条件码确定，末高度与末参数是原链的公共坐标。 -/
set_predicate Cl_limit_record_d / cl_limit_record_m (ω z δ a p v:19) in M using K, K.1 :=
  ⟪Co_strength_check0_d(v) ∧ Formula.satisfies_extensionalEq_iff_eq(v[6] ,z) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[10] ,δ) ∧ Formula.satisfies_extensionalEq_iff_eq(v[17] ,a) ∧
    rd_entry0_sat_l(v[7] ,δ,v[14] ) ∧ ∃ D S,
      rt_tuple_sat_l(consₛ(D,consₛ(v[8] ,constₛ(1,v[16] ))),p) ∧
      Co_member0_d(v[9] ,D,S) ∧ Cl_upper_height_d(D,ω,v[7] )⟫

variable (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

/-- 背景只读取工作行中实际存在的计数图，因而识别工作行自己的 Hartogs 高度。 -/
theorem cl_native_height_l {D c R : M.Domain} (src : Smem_d I c D R) (tr : M.TransitiveSet D)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {w k : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (height : (smdl_structure_l I (R := R) src.1.2.1).IsHartogsNumber (kp_pair_l K) k w) :
    Cl_upper_height_d D w.val k.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have ord := cl_inside_ordinal_l Z src tr K
  refine ⟨k.property,w.property,(ord k).mp height.1,fun i iD oi => ?_⟩
  let u : L.Domain := ⟨i,iD⟩
  refine (mem u k).symm.trans ((height.2 u ((ord u).mpr oi)).trans ⟨?_,?_⟩)
  · rintro ⟨f,hf⟩
    exact ⟨f.val,f.property,(co_inj0_iff_l K₀).mpr
      ((co_injection_inside_l Z src tr K iD w.property f.property).mp hf)⟩
  · rintro ⟨f,fD,hf⟩
    exact ⟨⟨f,fD⟩,(co_injection_inside_l Z src tr K iD w.property fD).mpr ((co_inj0_iff_l K₀).mp hf)⟩

theorem cl_condition_height_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p) :
    Cl_upper_height_d P.D ω P.k.val := by
  simpa only [P.omega_eq] using cl_native_height_l Z P.src P.transitive P.kpD P.height

/-- 第一不可数序数及自然数集的原生判据经同一条初等末腿保持。 -/
theorem cl_condition_native_height_l {ω Ω z p b W U f δ : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (tr : M.TransitiveSet W) (src : Smem_d I b W U)
    (map : Smap_d I ω P.c b P.D W f) (kk : Rd_entry_d P.k.val δ f)
    (K : (smdl_structure_l I (R := U) src.1.2.1).Models KP) :
    let N := smdl_structure_l I (R := U) src.1.2.1
    ∃ wW : M.mem ω W, N.IsOmega ⟨ω,wW⟩ ∧
      N.IsHartogsNumber (kp_pair_l K) ⟨δ,map.1.1.output_mem_of_pairMember kk⟩ ⟨ω,wW⟩ := by
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let N := smdl_structure_l I (R := U) src.1.2.1
  have wp : M.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have wx : Rd_entry_d ω ω f := map.omega_l I Z hw P.transitive tr P.src src wp
  have ww : Rd_entry_d P.w.val ω f := by simpa only [P.omega_eq] using wx
  let w : N.Domain := ⟨ω,map.1.1.output_mem_of_pairMember wx⟩
  let k : N.Domain := ⟨δ,map.1.1.output_mem_of_pairMember kk⟩
  let ρ : Env L 2 := ⟨Fin.cases P.w (fun _ => P.k),fun _ => P.w⟩
  let η : Env N 2 := ⟨Fin.cases w (fun _ => k),fun _ => w⟩
  have move (φ : Formula 1 2) (closed : φ.FreeClosed) :=
    smap_source_l I Z hw P.src.1 src.1 map φ closed ρ η (Fin.cases ww (fun _ => kk))
  exact ⟨w.property,(Formula.satisfies_isOmega_iff η (.bound 0)).mp
    ((move (Formula.isOmega (.bound 0)) (Formula.isOmega_freeClosed _ rfl)).mp
      ((Formula.satisfies_isOmega_iff ρ (.bound 0)).mpr P.omega)),
    (hartogs_sat_l (kp_pair_l K) K.1 η (.bound 1) (.bound 0)).mp
      ((move (hartogs_m kpair_convention_l (.bound 1) (.bound 0)) (hartogs_m_freeClosed _ _ _ rfl rfl)).mp
        ((hartogs_sat_l (kp_pair_l P.kpD) P.kpD.1 ρ (.bound 1) (.bound 0)).mpr P.height))⟩

theorem cl_condition_height_image_l {ω Ω z p b W U f δ : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (tr : M.TransitiveSet W) (src : Smem_d I b W U)
    (map : Smap_d I ω P.c b P.D W f) (kk : Rd_entry_d P.k.val δ f) : Cl_upper_height_d W ω δ := by
  let K := map.native_models_l Z hw P.src.1 src.1 P.kpD
  obtain_dep ⟨_,_,height⟩ := cl_condition_native_height_l Z hw P tr src map kk K
  exact cl_native_height_l Z src tr K height

include Z in
theorem cl_upper_height_unique_l {D ω k l : M.Domain}
    (a : Cl_upper_height_d D ω k) (b : Cl_upper_height_d D ω l) : k = l := by
  rcases a.2.2.1.trichotomy Z.1 b.2.2.1 (KP.difference_exists_d K₀)
    (KP.intersection_exists_d K₀ k l) with eq | kl | lk
  · exact Z.1.eq_of_same_members k l eq
  · exact (KP.mem_irrefl_d K₀ k ((a.2.2.2 k a.1 a.2.2.1).mpr ((b.2.2.2 k a.1 a.2.2.1).mp kl))).elim
  · exact (KP.mem_irrefl_d K₀ l ((b.2.2.2 l b.1 b.2.2.1).mpr ((a.2.2.2 l b.1 b.2.2.1).mp lk))).elim

/-- 同一原条件码确定加强关系实际读取的全部坐标。 -/
private theorem cl_condition_coords_l {ω Ω z p : M.Domain} (P Q : Co_pmax_condition_d Z ω Ω z p) :
    P.D = Q.D ∧ P.c = Q.c ∧ P.k.val = Q.k.val ∧ P.J.val = Q.J.val ∧ P.a.val = Q.a.val := by
  have eq := rt_tuple_inj_l P.code Q.code
  have d : P.D = Q.D := congrFun eq 0
  have c := (smem_unique_l I Z.1 (d ▸ P.src) Q.src).1
  exact ⟨d,c,cl_upper_height_unique_l Z (d ▸ cl_condition_height_l Z P) (cl_condition_height_l Z Q),congrFun eq 1,congrFun eq 2⟩

theorem cl_strength_code_iff_l {ω Ω z p q : M.Domain}
    (P P' : Co_pmax_condition_d Z ω Ω z p) (Q Q' : Co_pmax_condition_d Z ω Ω z q) :
    Co_pmax_lt_d Z P Q ↔ Co_pmax_lt_d Z P' Q' := by
  obtain_dep ⟨_,c,k,J,a⟩ := cl_condition_coords_l Z P P'
  obtain_dep ⟨d,_,_,B,b⟩ := cl_condition_coords_l Z Q Q'
  unfold Co_pmax_lt_d
  rw [c,k,J,a,B,b,d]

/-- 认定原加强的全部坐标，所有坐标都在实际工作行中有集合见证。 -/
noncomputable def Cl_chain_archive_d (ω z c κ J a q : M.Domain) (v : Fin 19 → M.Domain) : Prop :=
  ∃ D, Rt_tuple_d (fun i : Fin 3 => [D,v 18,v 17].get i) q ∧
    (∀ i, M.mem (v i) D) ∧ Co_strength_check0_d v ∧ Cl_archive_shape_d D ω z c κ J a v

/-- 将档案中的有界检查读回为原历史及真实末箭头。 -/
theorem cl_chain_archive_read_l {ω Ω z p q P₀ : M.Domain}
    (hw : M.IsOmega ω) (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀) {v : Fin 19 → M.Domain}
    (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
    (∀ i, M.mem (v i) Q.D) ∧ v 10 = Q.k.val ∧ v 17 = Q.a.val ∧ v 18 = Q.J.val ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      M.SuccessorOf (v 1) Q.k.val ∧ Rd_entry_d Q.k.val (v 11) (v 3) ∧
      M.TransitiveSet (v 12) ∧ Smem_d I (v 11) (v 12) (v 13) ∧
      It_map_d (v 4) z Q.k.val (v 14) ∧ Rd_entry_d P.k.val Q.k.val (v 14) ∧ Rd_entry_d P.a.val Q.a.val (v 14) := by
  obtain_dep ⟨D,code,own,cert,hz,hκ,hJ,hc,ha,hk,kj⟩ := a
  have eq := rt_tuple_inj_l code Q.code
  have hd : D = Q.D := congrFun eq 0
  have hu : v 18 = Q.J.val := congrFun eq 1
  have hb : v 17 = Q.a.val := congrFun eq 2
  have hi : v 10 = Q.k.val := cl_upper_height_unique_l Z (hd ▸ hk) (cl_condition_height_l Z Q)
  obtain_dep ⟨hist,last,init,tip,chart,arrow,_,param,_⟩ := cert
  change Co_history_eval0_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) at hist
  change Rd_entry_d (v 6) (v 9) (v 3) at init
  change M.SuccessorOf (v 1) (v 10) at last
  change Rd_entry_d (v 10) (v 11) (v 3) at tip
  change It_map0_d (v 4) (v 6) (v 10) (v 14) at arrow
  change Rd_entry_d (v 16) (v 17) (v 14) at param
  change v 6 = z at hz
  change v 7 = P.k.val at hκ
  change v 8 = P.J.val at hJ
  change v 9 = P.c at hc
  change v 16 = P.a.val at ha
  change Rd_entry_d P.k.val (v 10) (v 14) at kj
  rw [hz,hκ,hJ] at hist
  rw [hz,hc] at init
  obtain_dep ⟨tr,target⟩ := (co_member0_iff_l K₀).mp chart
  exact_pack ⟨fun i => hd ▸ own i,hi,hb,hu,co_history_eval_transitive_l Z hw init root hist,hi ▸ last,hi ▸ tip,
    tr,target,hz ▸ hi ▸ it_map0_iff_l.mp arrow,hi ▸ kj,ha ▸ hb ▸ param⟩

/-- 实际严格加强的指定箭头等于同一加强的标准档案末箭头。 -/
theorem cl_chain_archive_arrow_l {ω Ω z p q j P₀ : M.Domain}
    (CM : M.Models ZFC) (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p) (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (root : Co_row_d (ZFC.models_zf_l CM) ω P.c P.D P.R P.k.val P.J.val P₀)
    (at₀ : Co_strength_at_d (ZFC.models_zf_l CM) P Q j) {t : Fin 19 → M.Domain}
    (arc : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q t) : t 14 = j := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨α,T,N,G,H,i,d,Y,S,J',end₁,diag,line,zc,succ,lim,id,tr,model,zj,_,_,aj,jJ,trace⟩ := at₀
  have kj := co_strength_last_height_l Z hw P Q diag zc id tr model zj jJ trace
  obtain_dep ⟨N',G',H',diag',zc',id',zj',st,su,li,shape⟩ :=
    co_strength_normalize_l CM hw diag end₁ line zero zc root succ lim id tr model zj
  have actual : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N' G' H' := ⟨diag',line,zc',st,su,li,shape⟩
  obtain_dep ⟨_,_,_,_,hist,end₀,tip,tr₀,sm,zt,kt,at₁⟩ := cl_chain_archive_read_l Z hw P Q root arc
  exact (co_history_unique_l Z wf hw zero P root hist actual end₀ end₁ tip id' sm model tr₀ tr zt zj' kt kj at₁ aj).2.2.2.2.2.2.2.2.2

/-- 同一实际加强档案也可按原根码及末高度、末参数读取。 -/
theorem cl_chain_archive_limit_record_l {ω Ω z p q P₀ : M.Domain}
    (hw : M.IsOmega ω) (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    {v : Fin 19 → M.Domain} (archive : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
    (∀ i, M.mem (v i) Q.D) ∧ Cl_limit_record_d ω z Q.k.val Q.a.val p v ∧ v 18 = Q.J.val := by
  obtain_dep ⟨own,ek,ea,eJ,_,_,_,_,_,_,_,_⟩ := cl_chain_archive_read_l Z hw P Q root archive
  obtain_dep ⟨_,_,_,check,hz,hk,hJ,hc,ha,_,kk⟩ := archive
  have code : Rt_tuple_d (fun i : Fin 3 => [P.D,v 8,v 16].get i) p := hJ.symm ▸ ha.symm ▸ P.code
  have chart := (co_member0_iff_l K₀).mpr ⟨P.transitive,P.src⟩
  exact ⟨own,⟨check,hz,ek,ea,hk.symm ▸ ek ▸ kk,P.D,P.R,code,hc.symm ▸ chart,
    hk.symm ▸ cl_condition_height_l Z P⟩,eJ⟩

/-- 从实际加强给出有界档案，并在上方行内把末载体注入该行的第一不可数序数。 -/
theorem cl_strength_archive_l (CM : M.Models ZFC) {ω Ω z p q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) :
    ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧
      ∃ f, M.mem f Q.D ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f (v 12) Q.k.val := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  obtain_dep ⟨α,T,N,G,H,B,d,Y,S,j,J,ha,diag,zc,ld,tr,last,zj,kj,aj,jJ,trace,aQ,tQ,nQ,gQ,hQ,bQ,yQ,jQ,cert,count,hist,_⟩ :=
    co_strength_full_length_l CM wf hw zero P Q pq
  have pD := pq.member_l Z
  have ⟨zQ,cQ⟩ := rd_entry_transitive_l Q.transitive nQ zc
  have dQ := (rd_entry_transitive_l Q.transitive nQ ld).2
  have sQ := (last.1.1.mem_l M Q.transitive dQ).2
  have j'Q := Q.transitive Y yQ J
    ((diag.elementary z Q.k.val j P.c P.D P.R d Y S zj zc ld P.src.1 last.1).1.1.output_mem_of_pairMember jJ)
  let w : Fin 19 → {x // M.mem x Q.D} := fun i =>
      [⟨B,bQ⟩,⟨α,aQ⟩,⟨T,tQ⟩,⟨N,nQ⟩,⟨G,gQ⟩,⟨H,hQ⟩,⟨z,zQ⟩,
        ⟨P.k.val,Q.transitive P.D pD _ P.k.property⟩,⟨P.J.val,Q.transitive P.D pD _ P.J.property⟩,
        ⟨P.c,cQ⟩,Q.k,⟨d,dQ⟩,⟨Y,yQ⟩,⟨S,sQ⟩,⟨j,jQ⟩,⟨J,j'Q⟩,
        ⟨P.a.val,Q.transitive P.D pD _ P.a.property⟩,Q.a,Q.J].get i
  let v : Fin 19 → M.Domain := fun i => (w i).val
  refine ⟨v,⟨Q.D,Q.code,fun i => (w i).property,⟨cert,ha,zc,ld,(co_member0_iff_l K).mpr ⟨tr,last⟩,
    it_map0_iff_l.mpr zj,jJ,aj,trace⟩,rfl,rfl,rfl,rfl,rfl,cl_condition_height_l Z Q,kj⟩,?_⟩
  let L := smdl_structure_l (kp_pair_l K) (R := Q.R) Q.src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := smem_full_l (kp_pair_l K) Q.src Q.transitive
  have hw' : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  obtain_dep ⟨U,C,grid,num⟩ := co_ad_task_index_l Z Q.kpD (Co_zf_core_d.separates_l Q.circle.core) e ei ef Q.omega hw' Q.height
  have prod : M.IsCartesianProduct (kp_pair_l K) U.val Q.k.val Q.k.val :=
    image_product_l e ei ef ((oc_grid_read_l Q.kpD.1 (KP.exists_pair Q.kpD)).mp grid)
  have cu : M.IsSetInjectionFromTo (kp_pair_l K) C.val U.val Q.k.val := image_injection_l e ei ef num
  obtain_dep ⟨g,gf,gr⟩ := fn0_identity_l Q.kpD Q.k
  have gi : L.IsSetInjectionFromTo (kp_pair_l Q.kpD) g Q.k Q.k :=
    ⟨fn0_function_l Q.kpD gf,fun x y n xn yn => ((gr x n).mp xn).2.trans ((gr y n).mp yn).2.symm⟩
  obtain_dep ⟨u,uf,ur⟩ := fn0_identity_l Q.kpD Q.w
  have ui : L.IsSetInjectionFromTo (kp_pair_l Q.kpD) u Q.w Q.w :=
    ⟨fn0_function_l Q.kpD uf,fun x y n xn yn => ((ur x n).mp xn).2.trans ((ur y n).mp yn).2.symm⟩
  have wκ : M.mem ω Q.k.val := by
    simpa only [Q.omega_eq] using (smem_member_l (kp_pair_l K) Q.src.1 Q.src.2 Q.w Q.k).mp
      ((Q.height.2 Q.w (Q.omega.isOrdinal Q.kpD)).mpr ⟨u,ui⟩)
  have h := cl_condition_height_l Z Q
  have lim := co_hartogs_omega_limit_l Q.kpD Q.omega Q.height
  let ρ : Env L 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
  have lim' := (KP.limit0_sat_l K (image_env_l e ρ) .newest).mp
    ((smem_delta_image_l (kp_pair_l K) Q.src Q.transitive (KP.limit0_delta_l _) ρ).mp
      ((KP.limit0_sat_l Q.kpD ρ .newest).mpr lim))
  obtain_dep ⟨_,root⟩ := Q.row_l Z wf hw
  have alg := root.theory.algebra_l (kp_pair_l K) K Q.transitive Q.src
  exact co_limit_count_inside_l Z Q.src Q.transitive Q.kpD alg h.2.2.1 h.2.1 Q.k.property
    (h.2.2.1.transitive ω wκ) U.property C.property prod cu Q.k.property nQ gQ bQ yQ
    g.property (image_injection_l e ei ef gi) diag cert.1.2.1 cert.1.2.2.1 cert.2.1
    ha.predecessor_mem lim' ld last hist.limits count

private noncomputable def cl_archive_column_m {d} (ω z c κ J a q y : Term d) (k : Fin 19) : Formula 1 d :=
  let v : Fin 19 → Term (d+1+19) := fun i => .bound ⟨i.val,by omega⟩
  let lift := fun (x : Term d) => rt_lift_m 19 x.weaken
  .existsE <| rt_bexists_m 19 (.newest : Term (d+1)) <|
    .conj (rt_tuple0_m (fun i : Fin 3 => [rt_lift_m 19 .newest,v 18,v 17].get i) (lift q)) <|
    .conj (co_strength_check0_m v) <|
    .conj (cl_archive_shape_m (rt_lift_m 19 .newest) (lift ω) (lift z) (lift c) (lift κ) (lift J) (lift a) v)
      (Formula.extensionalEq (v k) (lift y))

private theorem cl_archive_column_sat_l (kp : M.Models KP) {d} (ρ : Env M d)
    (ω z c κ J a q y : Term d) (k : Fin 19) :
    Formula.satisfies ρ (cl_archive_column_m ω z c κ J a q y k) ↔
      ∃ v, Cl_chain_archive_d (ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ) (J.eval ρ) (a.eval ρ) (q.eval ρ) v ∧ v k = y.eval ρ := by
  simp only [cl_archive_column_m,Formula.satisfies_exists_iff,rt_bexists_sat_l]
  have read D (v : Fin 19 → M.Domain) (i : Fin 19) :
      (Term.bound ⟨i.val,by omega⟩ : Term (d+1+19)).eval (rt_push_d (ρ.push D) 19 v) = v i :=
    rt_push_new_l (ρ.push D) v i
  have sat D (v : Fin 19 → M.Domain) :
      Formula.satisfies (rt_push_d (ρ.push D) 19 v)
        (.conj (rt_tuple0_m
          (fun i : Fin 3 => [rt_lift_m 19 .newest,
            (.bound 18 : Term (d+1+19)),.bound 17].get i) (rt_lift_m 19 q.weaken)) <|
          .conj (co_strength_check0_m (fun i => .bound ⟨i.val,by omega⟩)) <|
          .conj (cl_archive_shape_m (rt_lift_m 19 .newest) (rt_lift_m 19 ω.weaken) (rt_lift_m 19 z.weaken)
            (rt_lift_m 19 c.weaken) (rt_lift_m 19 κ.weaken) (rt_lift_m 19 J.weaken) (rt_lift_m 19 a.weaken)
            (fun i => .bound ⟨i.val,by omega⟩))
            (Formula.extensionalEq (.bound ⟨k.val,by omega⟩) (rt_lift_m 19 y.weaken))) ↔
      Rt_tuple_d (fun i : Fin 3 => [D,v 18,v 17].get i) (q.eval ρ) ∧
        Co_strength_check0_d v ∧ Cl_archive_shape_d D (ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ)
          (J.eval ρ) (a.eval ρ) v ∧ v k = y.eval ρ := by
    simp only [Formula.satisfies_conj_iff,rt_tuple0_sat_l kp.1,co_strength_check0_sat_l kp,
      cl_archive_shape_sat_l kp,Formula.satisfies_extensionalEq_iff_eq kp.1,rt_lift_eval_l,
      Definitional.Term.eval_newest,Definitional.Term.eval_weaken,read]
    have eq : (fun i : Fin 3 => ([(rt_lift_m 19 .newest : Term (d+1+19)),.bound 18,.bound 17].get i).eval
        (rt_push_d (ρ.push D) 19 v)) = fun i => [D,v 18,v 17].get i := by
      funext i
      exact Fin.cases (by simp) (Fin.cases (read D v 18) (Fin.cases (read D v 17) (fun i => Fin.elim0 i))) i
    exact and_congr (eq ▸ Iff.rfl) Iff.rfl
  constructor
  · rintro ⟨D,v,hD,s⟩
    obtain_dep ⟨p,h,b,e⟩ := (sat D v).mp s
    exact ⟨v,⟨D,p,hD,h,b⟩,e⟩
  · rintro ⟨v,⟨D,p,hD,h,b⟩,e⟩
    exact ⟨D,v,hD,(sat D v).mpr ⟨p,h,b,e⟩⟩

/-- 同一个档案坐标公式可在 ZF 背景或原弱条件内作统一收集。 -/
noncomputable def cl_chain_archive_schema_l (k : Fin 19) : BinarySchema 6 where
  code := closedₛ[by
    simp only [cl_archive_column_m,Definitional.Formula.FreeClosed]
    apply rt_bexists_closed_l _ _ rfl
    refine ⟨rt_tuple0_closed_l _ _ ?_ rfl,co_strength_check0_m_freeClosed _ (fun _ => rfl),
      cl_archive_shape_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))] cl_archive_column_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest k

theorem cl_chain_archive_schema_sat_l (kp : M.Models KP) (k : Fin 19) (ρ : Env M 6) (q y : M.Domain) :
    (cl_chain_archive_schema_l k).denote ρ q y ↔ ∃ v,
      Cl_chain_archive_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) q v ∧ v k = y := by
  apply (BinarySchema.read_open _ _ ρ q y).trans
  exact cl_archive_column_sat_l kp ((ρ.push q).push y) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest k

/-- 在档案的实际存在性和该列唯一性下，ZF 收集整张原函数图。 -/
theorem cl_chain_archive_collect_l {ω z c κ J a A : M.Domain}
    (k : Fin 19)
    (exists_ : ∀ q, M.mem q A → ∃ v, Cl_chain_archive_d ω z c κ J a q v)
    (unique : ∀ q, M.mem q A → ∀ {v w}, Cl_chain_archive_d ω z c κ J a q v →
      Cl_chain_archive_d ω z c κ J a q w → v k = w k) :
    ∃ F, M.IsSetFunction I F ∧ M.IsDomainOf I A F ∧
      ∀ q y, Rd_entry_d q y F ↔ M.mem q A ∧ ∃ v, Cl_chain_archive_d ω z c κ J a q v ∧ v k = y := by
  obtain_dep ⟨B,trB,aB,_⟩ := ZF.tc_exists_l I Z A
  let φ := cl_chain_archive_schema_l k
  let ρ : Env M 6 := ⟨fun i => [ω,z,c,κ,J,a].get i,fun _ => A⟩
  have sat q y : φ.denote ρ q y ↔ ∃ v, Cl_chain_archive_d ω z c κ J a q v ∧ v k = y :=
    cl_chain_archive_schema_sat_l K₀ k ρ q y
  obtain_dep ⟨F,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := B)
    (fun q qa => by
      obtain_dep ⟨v,av⟩ := exists_ q qa
      exact ⟨v k,(sat q (v k)).mpr ⟨v,av,rfl⟩⟩)
    (fun q qa x y hx hy => by
      obtain_dep ⟨v,av,ex⟩ := (sat q x).mp hx
      obtain_dep ⟨w,aw,ey⟩ := (sat q y).mp hy
      exact ex.symm.trans ((unique q qa av aw).trans ey))
    (fun q y qa h => by
      obtain_dep ⟨v,⟨D,code,own,_,_⟩,eq⟩ := (sat q y).mp h
      have dB : M.mem D B := Rt_tuple_d.members_l code trB (trB A aB q qa) 0
      exact eq ▸ trB D dB (v k) (own k))
  exact ⟨F,fn.1,fn.2.1,fun q y => (read q y).trans (and_congr_right fun _ => sat q y)⟩

/-- 同一加强码的核验档案确定三个历史图及末高度。 -/
theorem cl_chain_archive_column_unique_l {ω Ω z p q P₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    {v w : Fin 19 → M.Domain} (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v)
    (b : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q w)
    (k : Fin 19) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10) : v k = w k := by
  obtain_dep ⟨_,v10,_,_,av,hv,lv,tv,sv,zv,kv,pv⟩ := cl_chain_archive_read_l Z hw P Q root a
  obtain_dep ⟨_,w10,_,_,aw,hw',lw,tw,sw,zw,kw,pw⟩ := cl_chain_archive_read_l Z hw P Q root b
  obtain_dep ⟨_,_,_,e3,e4,e5,_⟩ := co_history_unique_l Z wf hw zero P root av aw hv hw'
    lv lw sv sw tv tw zv zw kv kw pv pw
  rcases hk with eq | eq | eq | eq
  · exact eq.symm ▸ e3
  · exact eq.symm ▸ e4
  · exact eq.symm ▸ e5
  · exact eq.symm ▸ v10.trans w10.symm

/-- 统一收集原下降链中各份档案的模型表、箭头表、滤子表和末临界高度。 -/
theorem cl_chain_archive_column_l (CM : M.Models ZFC) {ω Ω z p A : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (upper : ∀ q, M.mem q A → ∃ Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q,
      Co_pmax_lt_d (ZFC.models_zf_l CM) P Q)
    (k : Fin 19) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10) :
    let Z := ZFC.models_zf_l CM
    ∃ F, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) A F ∧
      ∀ q y, Rd_entry_d q y F ↔ M.mem q A ∧ ∃ v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧ v k = y := by
  let ambient := ZFC.models_zf_l CM
  obtain_dep ⟨_,root⟩ := P.row_l ambient wf hw
  exact cl_chain_archive_collect_l ambient k (fun q qa => by
      obtain_dep ⟨Q,pq⟩ := upper q qa
      obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P Q pq
      exact ⟨v,av⟩)
    (fun q qa _ _ a b => by
      obtain_dep ⟨Q,_⟩ := upper q qa
      exact cl_chain_archive_column_unique_l ambient wf hw zero P Q root a b k hk)

/-- 比较有界档案和原加强复合给出的记录。末高度和末参数固定时，逐阶段确定原表。 -/
theorem cl_chain_archive_identify_l (CM : M.Models ZFC) {ω Ω z p q P₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (root : Co_row_d (ZFC.models_zf_l CM) ω P.c P.D P.R P.k.val P.J.val P₀)
    {v w : Fin 19 → M.Domain} (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v)
    (cert : Co_strength_check0_d w)
    (history : Co_trans_history_d (ZFC.models_zf_l CM) ω z P.c P.k.val P.J.val (w 1) (w 2) (w 3) (w 4) (w 5))
    (height : w 10 = Q.k.val) (leg : It_map_d (w 4) z Q.k.val (w 14))
    (crit : Rd_entry_d P.k.val Q.k.val (w 14)) (param : Rd_entry_d P.a.val Q.a.val (w 14)) :
    v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3 ∧ v 4 = w 4 ∧ v 5 = w 5 ∧
      v 11 = w 11 ∧ v 12 = w 12 ∧ v 13 = w 13 ∧ v 14 = w 14 := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨_,_,_,_,av,hv,lv,tv,sv,zv,kv,pv⟩ := cl_chain_archive_read_l Z hw P Q root a
  obtain_dep ⟨tw,sw⟩ := (co_member0_iff_l (ZF.modelsKP Z)).mp (show Co_member0_d (w 11) (w 12) (w 13) from cert.2.2.2.2.1)
  obtain_dep ⟨ha,_,h⟩ := co_history_unique_l Z wf hw zero P root av history hv
    (height ▸ (show M.SuccessorOf (w 1) (w 10) from cert.2.1)) lv
    (height ▸ (show Rd_entry_d (w 10) (w 11) (w 3) from cert.2.2.2.1))
    sv sw tv tw zv leg kv crit pv param
  exact ⟨ha,h⟩

/-- 任意实际旧档案都与实际更强条件的档案一致到旧末行。 -/
theorem cl_chain_archive_prefix_l (CM : M.Models ZFC) {ω Ω z p q r P₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (R : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z r)
    (root : Co_row_d (ZFC.models_zf_l CM) ω P.c P.D P.R P.k.val P.J.val P₀)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) (qr : Co_pmax_lt_d (ZFC.models_zf_l CM) Q R)
    {v w : Fin 19 → M.Domain} (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v)
    (b : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val r w) :
    ∀ i, M.mem i (v 1) → Co_history_stage_same_d i (v 3) (w 3) (v 4) (w 4) (v 5) (w 5) := by
  obtain_dep ⟨v',w',_,_,_,_,_,cv,cw,_,av,aw,vi,wi,vj,vk,va,wj,wk,wa,_,_,_,_,_,_,_,_,pre,_,_⟩ :=
    co_strength_transport_join_l CM wf hw zero P Q R pq qr
  obtain_dep ⟨v1,_,v3,v4,v5,_⟩ := cl_chain_archive_identify_l CM wf hw zero P Q root a cv av vi vj vk va
  obtain_dep ⟨_,_,w3,w4,w5,_⟩ := cl_chain_archive_identify_l CM wf hw zero P R root b cw aw wi wj wk wa
  simpa only [v1,v3,v4,v5,w3,w4,w5] using pre

/-- 三份规范档案的末腿精确交换，上方根腿对整份旧档案给出实际坐标像。 -/
theorem cl_chain_archive_join_l (CM : M.Models ZFC) {ω Ω z p q r P₀ Q₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (R : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z r)
    (root : Co_row_d (ZFC.models_zf_l CM) ω P.c P.D P.R P.k.val P.J.val P₀)
    (qroot : Co_row_d (ZFC.models_zf_l CM) ω Q.c Q.D Q.R Q.k.val Q.J.val Q₀)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) (qr : Co_pmax_lt_d (ZFC.models_zf_l CM) Q R)
    {v u w : Fin 19 → M.Domain}
    (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v)
    (b : Cl_chain_archive_d ω z Q.c Q.k.val Q.J.val Q.a.val r u)
    (c : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val r w) :
    (∃ t, It_map_d (w 4) Q.k.val R.k.val t ∧
      ∀ x y, Rd_entry_d x y t ↔ M.mem x (v 12) ∧ Rd_entry_d x y (u 14)) ∧
    Rd_entry_d (v 12) (w 12) (u 14) ∧ Rd_entry_d (v 14) (w 14) (u 14) := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨v',w',d,Y,S,e,t,av,aw,_,vh,wh,vi,wi,vj,vk,va,wj,wk,wa,sm,tr,_,ea,img,_,tail,read,_,
    ke,β,T,N,G,H,l,last,upper,ld,ze⟩ := co_strength_transport_join_l CM wf hw zero P Q R pq qr
  obtain_dep ⟨_,_,_,_,_,_,v12,_,v14⟩ := cl_chain_archive_identify_l CM wf hw zero P Q root a av vh vi vj vk va
  obtain_dep ⟨_,_,_,w4,_,_,w12,_,w14⟩ := cl_chain_archive_identify_l CM wf hw zero P R root c aw wh wi wj wk wa
  obtain_dep ⟨_,_,_,_,uh,end₀,tip,tu,mu,uj,uk,ua⟩ := cl_chain_archive_read_l Z hw Q R qroot b
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,eq⟩ := co_history_unique_l Z wf hw zero Q qroot uh upper end₀ last tip ld
    mu sm tu tr uj ze uk ke ua ea
  exact ⟨⟨t,w4.symm ▸ tail,fun x y => by simpa only [v12,eq] using read x y⟩,
    by simpa only [v12,w12,eq] using img 12,by simpa only [v14,w14,eq] using img 14⟩

end YesMetaZFC.SetTheory.Pmax
