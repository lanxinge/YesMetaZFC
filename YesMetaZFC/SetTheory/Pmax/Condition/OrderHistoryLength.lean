import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCounted
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive
import YesMetaZFC.SetTheory.Pmax.Condition.OrderNormalize
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointBase

/-! # 加强历史的实际长度等于上方条件的第一不可数序数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
section
variable (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

private theorem co_condition_ordinal_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (x : (smdl_structure_l I (R := P.R) P.src.1.2.1).Domain) :
    (smdl_structure_l I (R := P.R) P.src.1.2.1).IsOrdinal x ↔ M.IsOrdinal x.val := by
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let ρ : Env L 1 := ⟨fun _ => x,fun _ => x⟩
  exact (KP.ord0_sat_l P.kpD ρ .newest).symm.trans
    ((smem_delta_image_l I P.src P.transitive (KP.ord0_delta_l _) ρ).trans
      (KP.ord0_sat_l K₀ (image_env_l Subtype.val ρ) .newest))

/-- 实际遗传可数证书给出上方传递行内的根载体计数图。 -/
theorem co_hc_root_count_l {ω Ω z p d D R : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (src : Smem_d I d D R) (tr : M.TransitiveSet D)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (wD : M.mem ω D)
    (count : Kh_counted_in_d D ω p) : ∃ f, M.mem f D ∧ M.IsSetInjectionFromTo I f P.D ω := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem x y := smem_member_l I src.1 src.2 x y
  obtain_dep ⟨C,cQ,f,fQ,cover,pr,gf⟩ := count
  have xC := Rt_tuple_d.members_l P.code cover pr 0
  have xQ := tr C cQ P.D xC
  have ff := fn0_function_l K₀ gf.1
  have fi : M.IsSetInjectionFromTo I f C ω := ⟨ff,fun x y n xn yn =>
    gf.2 x (ff.input_mem_of_pairMember xn) y (ff.input_mem_of_pairMember yn) n (ff.output_mem_of_pairMember xn) xn yn⟩
  let X : L.Domain := ⟨P.D,xQ⟩
  let A : L.Domain := ⟨C,cQ⟩
  have sub : L.MemberSubset X A := fun x xx => (mem x A).mpr (cover P.D xC x.val ((mem x X).mp xx))
  obtain_dep ⟨e,ei⟩ := co_injection_restrict_l K sub ((co_injection_inside_l Z src tr K cQ wD fQ).mpr fi)
  exact ⟨e.val,e.property,(co_injection_inside_l Z src tr K xQ wD e.property).mp ei⟩

/-- 严格加强抬高条件的第一不可数序数。遗传可数证书在上方实际模型内把旧高度计数。 -/
theorem co_strength_height_strict_l {ω Ω z p q : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (pq : Co_pmax_lt_d Z P Q) : M.mem P.k.val Q.k.val := by
  let L := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let K := Q.kpD
  have xQ := pq.member_l Z
  have wQ : M.mem ω Q.D := Eq.mp (congrArg (fun i => M.mem i Q.D) Q.omega_eq) Q.w.property
  let w : L.Domain := ⟨ω,wQ⟩
  have ww : w = Q.w := Subtype.ext Q.omega_eq.symm
  let x : L.Domain := ⟨P.D,xQ⟩
  let k : L.Domain := ⟨P.k.val,Q.transitive P.D xQ _ P.k.property⟩
  have mem a b := smem_member_l I Q.src.1 Q.src.2 a b
  have ord := (co_condition_ordinal_l Z Q k).mpr ((co_condition_ordinal_l Z P P.k).mp P.height.1)
  obtain_dep ⟨f,fQ,fi⟩ := co_hc_root_count_l Z P Q.src Q.transitive Q.kpD wQ pq.1
  have sub : L.MemberSubset k x := fun a ha => (mem a x).mpr (P.transitive P.k.val P.k.property a.val ((mem a k).mp ha))
  have size : L.CardinalLessOrEqual (kp_pair_l K) k w := co_injection_restrict_l K sub
    ((co_injection_inside_l Z Q.src Q.transitive K xQ wQ fQ).mpr fi)
  exact (mem k Q.k).mp ((Q.height.2 k ord).mpr (ww ▸ size))

/-- 条件内部对自然数方块的实际编号。使用规范有限方块的图，保留原集合值。 -/
private theorem co_strength_omega_square_l {ω Ω z q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (Q : Co_pmax_condition_d Z ω Ω z q) :
    ∃ U C, M.mem U Q.D ∧ M.mem C Q.D ∧ M.IsCartesianProduct I U ω ω ∧ M.IsSetInjectionFromTo I C U ω := by
  let L := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := smem_full_l I Q.src Q.transitive
  let K := Q.kpD
  obtain_dep ⟨_,U,C,_,grid,fn,_,code,_⟩ := co_ad_base_exists_l Z wf K e ei ef hw Q.omega Q.omega_eq
  have inj : L.IsSetInjectionFromTo (kp_pair_l K) C U Q.w := by
    have g := fn0_function_l K fn
    refine ⟨g,fun p q n pn qn => ?_⟩
    obtain_dep ⟨a,_,b,_,pab⟩ := grid.1 p (g.input_mem_of_pairMember pn)
    obtain_dep ⟨a',_,b',_,qab⟩ := grid.1 q (g.input_mem_of_pairMember qn)
    have read {v x y : L.Domain} (tag : KPair_d L v x y) (vn : Rd_entry_d v n C) :=
      co_ad_pair_code_l Z (image_kpair_l e ef tag) (co_ad_pair_up_l e ei ef
        ((co_ad_pair_sat_l K Q.w v n).mpr (by
          obtain_dep ⟨W,h⟩ := code v (g.input_mem_of_pairMember vn) n (g.output_mem_of_pairMember vn) vn
          obtain_dep ⟨t,_,D,_,a,_,F,_,tw,sq,vD,vn'⟩ := h
          exact_pack ⟨t,D,a,F,tw,sq,vD,vn'⟩)))
    obtain_dep ⟨aa,bb⟩ := oc_pair_injective_l I Z (read pab pn) (read qab qn)
    exact kpair_unique_l L K.1 pab ((ei aa).symm ▸ (ei bb).symm ▸ qab)
  let ρ : Env L 2 := ⟨Fin.cases Q.w (fun _ => U),fun _ => Q.w⟩
  have product := (oc_grid_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mp
    ((smem_delta_image_l I Q.src Q.transitive (oc_grid_delta_l ..) ρ).mp
      ((oc_grid_sat_l K.1 ρ (.bound 0) (.bound 1)).mpr grid))
  have g := (oc_grid_read_l Z.1 (KP.exists_pair K₀)).mp product
  have j := (co_injection_inside_l Z Q.src Q.transitive K U.property Q.w.property C.property).mp inj
  exact_pack ⟨U.val,C.val,U.property,C.property,
    Eq.mp (congrArg (fun v => M.IsCartesianProduct I U.val v v) Q.omega_eq) g,
    Eq.mp (congrArg (fun v => M.IsSetInjectionFromTo I C.val U.val v) Q.omega_eq) j⟩

/-- 给定加强模型内的完整实际档案，精确识别末索引。并返回末索引以下各行的内部计数图。 -/
theorem co_strength_end_index_l {ω Ω z p q P₀ α T N G H B l d Y S j : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (row : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀) (counted : Kh_counted_in_d Q.D ω p)
    (diag : It_diagram_d I ω α T N G) (last : M.SuccessorOf α l)
    (lin : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T) (zc : Rd_entry_d z P.c N)
    (rows : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c N ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α N G z P.k.val P.J.val H) (limits : Il_input_limits_d Z α N G)
    (ld : Rd_entry_d l d N) (dst : Smem_d I d Y S) (zj : It_map_d G z l j)
    (height : Rd_entry_d P.k.val Q.k.val j)
    (aQ : M.mem α Q.D) (nQ : M.mem N Q.D) (gQ : M.mem G Q.D) (bQ : M.mem B Q.D)
    (cert : Co_history_eval0_d B α T N G H z P.k.val P.J.val) :
    l = Q.k.val ∧ (∀ i c X R, M.mem i l → Rd_entry_d i c N → Smdl_d I c X R →
      ∃ f, M.mem f Q.D ∧ M.IsSetInjectionFromTo I f X ω) ∧
      ∀ i, M.mem i l → ∃ f, M.mem f Q.D ∧ M.IsSetInjectionFromTo I f i ω := by
  let L := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let K := Q.kpD
  have wQ : M.mem ω Q.D := Eq.mp (congrArg (fun i => M.mem i Q.D) Q.omega_eq) Q.w.property
  let w : L.Domain := ⟨ω,wQ⟩
  have ww : Q.w = w := Subtype.ext Q.omega_eq
  have mem x y := smem_member_l I Q.src.1 Q.src.2 x y
  have ord := co_condition_ordinal_l Z Q
  have oΘ := (ord Q.k).mp Q.height.1
  have small i (ih : M.mem i Q.k.val) : ∃ g, M.mem g Q.D ∧ M.IsSetInjectionFromTo I g i ω := by
    let v : L.Domain := ⟨i,Q.transitive Q.k.val Q.k.property i ih⟩
    obtain_dep ⟨g,gi⟩ := (Q.height.2 v ((ord v).mpr (oΘ.mem ih))).mp ((mem v Q.k).mpr ih)
    have gi' : L.IsSetInjectionFromTo (kp_pair_l K) g v w := ww ▸ gi
    exact ⟨g.val,g.property,(co_injection_inside_l Z Q.src Q.transitive K v.property wQ g.property).mp gi'⟩
  obtain_dep ⟨e,eQ,ei⟩ := co_hc_root_count_l Z P Q.src Q.transitive Q.kpD wQ counted
  obtain_dep ⟨U,D,uQ,dQ,prod,num⟩ := co_strength_omega_square_l Z wf hw Q
  obtain_dep ⟨_,native⟩ := Q.row_l Z wf hw
  have alg := native.theory.algebra_l I K₀ Q.transitive Q.src
  have all := co_history_rows_counted_l Z wf hw zero Q.src Q.transitive K alg wQ uQ dQ prod num aQ nQ gQ bQ
    diag cert zc P.src.1 eQ ei oΘ small
  obtain_dep ⟨F,inc,read,_⟩ := co_history_regular_l Z hw diag lin zero zc row rows steps limits
  have eq : l = Q.k.val := by
    rcases (diag.order.ordinal.mem last.predecessor_mem).trichotomy Z.1 oΘ (KP.difference_exists_d K₀)
        (KP.intersection_exists_d K₀ l Q.k.val) with h | lt | gt
    · exact Z.1.eq_of_same_members _ _ h
    · obtain_dep ⟨s,sQ,si⟩ := all l d Y S last.predecessor_mem lt ld dst.1
      have yQ := (diag.elementary z l j P.c P.D P.R d Y S zj zc ld P.src.1 dst.1).1.1.output_mem_of_pairMember height
      -- 末行载体由完备档案的同一个共同界读出。
      obtain_dep ⟨⟨_,nB,_,_,_,_⟩,m,_,_,_,_⟩ := cert
      obtain_dep ⟨Y',yB,S',_,hs,_⟩ := m l last.predecessor_mem d (nB.bound_l ld).2 ld
      obtain_dep ⟨trY,sy⟩ := (co_member0_iff_l K₀).mp hs
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sy.1 dst.1
      have sub := trY Q.k.val yQ
      have hY : M.mem Y' Q.D := Q.transitive B bQ Y' yB
      let W : L.Domain := ⟨Y',hY⟩
      have sub' : L.MemberSubset Q.k W := fun x hx => (mem x W).mpr (sub x.val ((mem x Q.k).mp hx))
      have si' := (co_injection_inside_l Z Q.src Q.transitive K hY wQ sQ).mpr si
      have sm : L.CardinalLessOrEqual (kp_pair_l K) Q.k w := co_injection_restrict_l K sub' si'
      have sm' : L.CardinalLessOrEqual (kp_pair_l K) Q.k Q.w := ww.symm ▸ sm
      exact (KP.mem_irrefl_d K Q.k ((Q.height.2 Q.k Q.height.1).mpr sm')).elim
    · exact (co_critical_index_l Z inc ((read l Q.k.val).mpr ⟨last.predecessor_mem,j,zj,height⟩) gt).elim
  exact ⟨eq,fun i c X R il => all i c X R (diag.order.ordinal.transitive l last.predecessor_mem i il) (eq ▸ il),
    fun i il => small i (eq ▸ il)⟩

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每次实际加强都有一个在上方条件中完整可读的 κ 长迭代，κ 为上方条件的第一不可数序数。 -/
theorem co_strength_full_length_l {ω Ω z p q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q) (pq : Co_pmax_lt_d Z P Q) :
    ∃ α T N G H B d Y S j J', M.SuccessorOf α Q.k.val ∧ It_diagram_d I ω α T N G ∧
      Rd_entry_d z P.c N ∧ Rd_entry_d Q.k.val d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z Q.k.val j ∧
      Rd_entry_d P.k.val Q.k.val j ∧ Rd_entry_d P.a.val Q.a.val j ∧ Rd_entry_d P.J.val J' j ∧
      Co_ns_trace0_d J' Y Q.J.val ∧ M.mem α Q.D ∧ M.mem T Q.D ∧ M.mem N Q.D ∧ M.mem G Q.D ∧
      M.mem H Q.D ∧ M.mem B Q.D ∧ M.mem Y Q.D ∧ M.mem j Q.D ∧ Co_history_eval0_d B α T N G H z P.k.val P.J.val ∧
      (∀ i c X R, M.mem i Q.k.val → Rd_entry_d i c N → Smdl_d I c X R →
        ∃ f, M.mem f Q.D ∧ M.IsSetInjectionFromTo I f X ω) ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H ∧
      (∀ i c X R f, Rd_entry_d i c N → M.TransitiveSet X → Smem_d I c X R →
        It_map_d G i Q.k.val f → M.mem X Q.D ∧ M.mem f Q.D) := by
  obtain_dep ⟨_,row⟩ := P.row_l Z wf hw
  obtain_dep ⟨α,T,N,G,H,l,d,Y,S,j,J',_,_,B,last,diag,lin,zc,steps,limits,ld,tr,sm,zj,jQ,yQ,ab,jJ,trace,aQ,_,_,rows,own,_,
    tQ,nQ,gQ,hQ,_,_,_,_,_,bQ,cert⟩ := co_strength_normalized_inside_l CM hw zero P Q row pq
  have h := co_strength_last_height_l Z hw P Q diag zc ld tr sm zj jJ trace
  obtain ⟨rfl,count,_⟩ := co_strength_end_index_l Z wf hw zero P Q row pq.1 diag last lin zc rows steps limits ld sm zj h aQ nQ gQ bQ cert
  have hist : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H :=
    ⟨diag,lin,zc,rows,steps,limits,fun _ _ h => cert.2.2.2.1.index_l h⟩
  exact_pack ⟨α,T,N,G,H,B,d,Y,S,j,J',last,diag,zc,ld,tr,sm,zj,h,ab,jJ,trace,aQ,tQ,nQ,gQ,hQ,bQ,yQ,jQ,cert,count,hist,own⟩

end YesMetaZFC.SetTheory.Pmax
