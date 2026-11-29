import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryLength
import YesMetaZFC.SetTheory.Pmax.Condition.OrderPrefixFixed

/-! # 沿下一次实际加强运输整份有界历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Co_strength_check0_d / co_strength_check0_m (v:19) in M using K, K.1 :=
  ⟪Co_history_eval0_d(v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7] ,v[8] ) ∧
    KP.succ0_sat_l(v[1] ,v[10] ) ∧ rd_entry0_sat_l(v[6] ,v[9] ,v[3] ) ∧
    rd_entry0_sat_l(v[10] ,v[11] ,v[3] ) ∧ Co_member0_d(v[11] ,v[12] ,v[13] ) ∧
    It_map0_d(v[4] ,v[6] ,v[10] ,v[14] ) ∧
    rd_entry0_sat_l(v[8] ,v[15] ,v[14] ) ∧ rd_entry0_sat_l(v[16] ,v[17] ,v[14] ) ∧
    Co_ns_trace0_d(v[15] ,v[12] ,v[18] )⟫

theorem co_strength_check0_delta_l {n} (v : Fin 19 → Term n) :
    (co_strength_check0_m v).IsDelta0 := by
  refine .conj (co_history_eval0_delta_l ..) (.conj (KP.succ0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (co_member0_delta_l ..) ?_))))
  exact .conj (it_map0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (co_ns_trace0_delta_l ..)))

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 由原加强的实际 HC 证书固定根参数及根模型码，同时把证书搬进新行。 -/
theorem co_strength_root_fixed_l {ω Ω z p d Y S b W V e : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (ty : M.TransitiveSet Y) (sy : Smem_d I d Y S)
    (wY : M.mem ω Y) (count : Kh_counted_in_d Y ω p) (c₀Y : M.mem P.c Y)
    (trW : M.TransitiveSet W) (sw : Smem_d I b W V) (em : Smap_d I ω d b Y W e) :
    Rd_entry_d z z e ∧ Rd_entry_d P.k.val P.k.val e ∧ Rd_entry_d P.J.val P.J.val e ∧
      Rd_entry_d P.c P.c e ∧ Rd_entry_d P.a.val P.a.val e ∧ Kh_counted_in_d W ω p := by
  obtain ⟨o,eo,oω⟩ := hw.1.1
  have zω : M.mem z ω := (Z.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (empty x))) ▸ oω
  have zz := em.natural_l Z hw ty trW sy sw wY z zω
  obtain ⟨C,cQ,h,hQ,cover⟩ := count
  have fn := fn0_function_l kp cover.2.2.1
  have inj : M.IsSetInjectionFromTo I h C ω := ⟨fn,fun a b i ai bi =>
    cover.2.2.2 a (fn.input_mem_of_pairMember ai) b (fn.input_mem_of_pairMember bi) i
      (fn.output_mem_of_pairMember ai) ai bi⟩
  obtain ⟨cc,fix,h',h'W,hi⟩ := em.countable_fixed_l Z hw ty trW sy sw wY cQ cover.1 hQ inj
  have insideRoot := Rt_tuple_d.members_l P.code cover.1 cover.2.1
  have dC : M.mem P.D C := insideRoot 0
  have iC : M.mem P.J.val C := insideRoot 1
  have aC : M.mem P.a.val C := insideRoot 2
  have κC := cover.1 P.D dC P.k.val P.k.property
  have r₀Q := (P.src.1.1.mem_l M ty c₀Y).2
  obtain ⟨c',_,ce⟩ := em.1.1.2.2 P.c c₀Y
  obtain ⟨R',_,re⟩ := em.1.1.2.2 P.R r₀Q
  let ρ : Env M 3 := ⟨fun i => [P.c,P.D,P.R].get i,fun _ => P.c⟩
  let η : Env M 3 := ⟨fun i => [c',P.D,R'].get i,fun _ => c'⟩
  have chart := (co_member0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    ((smap_delta_l I Z hw ty trW sy sw em (co_member0_m (.bound 0) (.bound 1) (.bound 2))
      (co_member0_m_freeClosed _ _ _ rfl rfl rfl) (co_member0_delta_l ..) ρ η
      (Fin.cases ce (Fin.cases (fix _ dC) (Fin.cases re (fun i => Fin.elim0 i))))).mp
      ((co_member0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr
        ((co_member0_iff_l kp).mpr ⟨P.transitive,P.src⟩)))
  have cfix : Rd_entry_d P.c P.c e :=
    (smem_unique_l I Z.1 ((co_member0_iff_l kp).mp chart).2 P.src).1 ▸ ce
  exact ⟨zz,fix _ κC,fix _ iC,cfix,fix _ aC,C,em.1.1.output_mem_of_pairMember cc,h',h'W,
    cover.1,cover.2.1,fn0_of_function_l kp hi.1,fun a _ b _ n _ an bn => hi.2 a b n an bn⟩

/-- 任意两次严格加强之间运输第一份完整有界检查。
    根模型及其参数按原可数传递覆盖固定，运输后的末理想与上方实际理想迹串接。 -/
theorem co_strength_check_move_l {ω Ω z p q r P₀ : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q) (R : Co_pmax_condition_d Z ω Ω z r)
    (row : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    (pq : Co_pmax_lt_d Z P Q) (qr : Co_pmax_lt_d Z Q R) :
    ∃ w : Fin 19 → M.Domain, (∀ i, M.mem (w i) R.D) ∧ Kh_counted_in_d R.D ω p ∧
      Co_strength_check0_d w ∧ w 6 = z ∧ w 7 = P.k.val ∧ w 8 = P.J.val ∧ w 9 = P.c ∧
      w 16 = P.a.val ∧ w 17 = R.a.val ∧ Co_ns_trace0_d (w 15) (w 12) R.J.val ∧
      (WellFounded M.mem → ∃ v : Fin 19 → M.Domain, ∃ b W V e,
        Co_strength_check0_d v ∧ v 6 = z ∧ v 7 = P.k.val ∧ v 8 = P.J.val ∧ v 9 = P.c ∧ v 10 = Q.k.val ∧ v 17 = Q.a.val ∧
        Rd_entry_d P.k.val Q.k.val (v 14) ∧ Rd_entry_d P.a.val Q.a.val (v 14) ∧
        (∀ n, Rd_entry_d (v n) (w n) e) ∧ Smem_d I b W V ∧ M.TransitiveSet W ∧
        Smap_d I ω Q.c b Q.D W e ∧ Rd_entry_d Q.k.val R.k.val e ∧
        (∀ i, M.mem i Q.k.val → Rd_entry_d i i e ∧ Co_history_stage_same_d i (v 3) (w 3) (v 4) (w 4) (v 5) (w 5) ∧
          ∀ c D S, Rd_entry_d i c (v 3) → Smdl_d I c D S → ∀ x, M.mem x D → Rd_entry_d x x e) ∧
        ∃ α T N G H l, M.SuccessorOf α l ∧ It_diagram_d I ω α T N G ∧
          (∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T) ∧ Rd_entry_d z Q.c N ∧
          Il_input_successors_d Z ω α N G z Q.k.val Q.J.val H ∧ Il_input_limits_d Z α N G ∧
          Rd_entry_d l b N ∧ It_map_d G z l e) := by
  obtain ⟨α,T,N,G,H,i,d,Y,S,j,J',_,_,B,hα,diag,lin,zc,steps,limits,id,trY,sy,zj,jQ,yQ,ab,jJ,low,aQ,_,_,rows,_,_,
    tQ,nQ,gQ,hQ,_,_,_,_,_,bQ,checked⟩ := co_strength_normalized_inside_l CM hw empty P Q row pq
  obtain ⟨β,T₁,Q₁,G₁,H₁,l,b,W,V,e,K,βl,upper,line,zb,stp,lim,lb,trW,sw,ze,_,wR,par,ideal,high⟩ := qr.2
  have em := upper.elementary z l e Q.c Q.D Q.R b W V ze zb lb Q.src.1 sw.1
  have wQ : M.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  have ⟨zQ,cQ⟩ := rd_entry_transitive_l Q.transitive nQ zc
  obtain ⟨zz,kfix,jfix,cfix,afix,countW⟩ := co_strength_root_fixed_l CM hw empty P Q.transitive Q.src wQ pq.1 cQ trW sw em
  have dQ := (rd_entry_transitive_l Q.transitive nQ id).2
  have sQ := (sy.1.1.mem_l M Q.transitive dQ).2
  have jm := diag.elementary z i j P.c P.D P.R d Y S zj zc id P.src.1 sy.1
  have j'Q := Q.transitive Y yQ J' (jm.1.1.output_mem_of_pairMember jJ)
  let u : Fin 19 → {x : M.Domain // M.mem x Q.D} := fun b =>
    [⟨B,bQ⟩,⟨α,aQ⟩,⟨T,tQ⟩,⟨N,nQ⟩,⟨G,gQ⟩,⟨H,hQ⟩,⟨z,zQ⟩,
      ⟨P.k.val,em.1.1.input_mem_of_pairMember kfix⟩,⟨P.J.val,em.1.1.input_mem_of_pairMember jfix⟩,⟨P.c,cQ⟩,
      ⟨i,Q.transitive α aQ i hα.predecessor_mem⟩,⟨d,dQ⟩,⟨Y,yQ⟩,⟨S,sQ⟩,⟨j,jQ⟩,⟨J',j'Q⟩,
      ⟨P.a.val,em.1.1.input_mem_of_pairMember afix⟩,Q.a,Q.J].get b
  let v : Fin 19 → M.Domain := fun b => (u b).val
  have cert : Co_strength_check0_d v :=
    ⟨checked,hα,zc,id,(co_member0_iff_l kp).mpr ⟨trY,sy⟩,it_map0_iff_l.mpr zj,jJ,ab,low⟩
  obtain ⟨w,img⟩ := Classical.axiomOfChoice (fun b => by
    obtain ⟨x,_,hx⟩ := em.1.1.2.2 (v b) (u b).property
    exact (show ∃ x, Rd_entry_d (v b) x e from ⟨x,hx⟩))
  let ρ : Env M 19 := ⟨v,fun _ => B⟩
  let η : Env M 19 := ⟨w,fun _ => B⟩
  let t : Fin 19 → Term 19 := .bound
  have checked' := (co_strength_check0_sat_l kp η t).mp
    ((smap_delta_l I Z hw Q.transitive trW Q.src sw em (co_strength_check0_m t)
      (co_strength_check0_m_freeClosed _ (fun _ => rfl)) (co_strength_check0_delta_l t) ρ η img).mp
      ((co_strength_check0_sat_l kp ρ t).mpr cert))
  have yW : M.mem (w 12) W := em.1.1.output_mem_of_pairMember (img 12)
  have lastIdeal : w 18 = K := em.1.1.1.2 _ _ _ (img 18) ideal
  have low' : Co_ns_trace0_d (w 15) (w 12) K := lastIdeal ▸ checked'.2.2.2.2.2.2.2.2
  have trace : Co_ns_trace0_d (w 15) (w 12) R.J.val :=
    ⟨fun a ha => let h := low'.1 a ha; ⟨h.1,(high.1 a h.2).2⟩,
      fun a ay h => low'.2 a ay (high.2 a (trW _ yW _ ay) h)⟩
  have wsub := R.transitive W wR
  obtain ⟨C,cW,h',h'W,cover⟩ := countW
  have counted : Kh_counted_in_d R.D ω p :=
    ⟨C,wsub _ cW,h',wsub _ h'W,cover⟩
  refine ⟨w,fun n => wsub _ (em.1.1.output_mem_of_pairMember (img n)),counted,checked',
    em.1.1.1.2 _ _ _ (img 6) zz,em.1.1.1.2 _ _ _ (img 7) kfix,
    em.1.1.1.2 _ _ _ (img 8) jfix,em.1.1.1.2 _ _ _ (img 9) cfix,
    em.1.1.1.2 _ _ _ (img 16) afix,em.1.1.1.2 _ _ _ (img 17) par,trace,?_⟩
  intro wf
  have kq := co_strength_last_height_l Z hw P Q diag zc id trY sy zj jJ low
  have kr := co_strength_last_height_l Z hw Q R upper zb lb trW sw ze ideal high
  obtain ⟨ei,counts,small⟩ := co_strength_end_index_l Z wf hw empty P Q row pq.1 diag hα lin zc rows steps limits
    id sy zj kq aQ nQ gQ bQ checked
  have fixed k (ki : M.mem k i) : Rd_entry_d k k e := by
    obtain ⟨s,sQ,si⟩ := small k ki
    exact (em.countable_fixed_l Z hw Q.transitive trW Q.src sw wQ
      (Q.transitive α aQ k (diag.order.ordinal.transitive i hα.predecessor_mem k ki))
      (diag.order.ordinal.mem (diag.order.ordinal.transitive i hα.predecessor_mem k ki)).transitive sQ si).1
  have h : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := checked'.1
  have common := co_transport_counted_prefix_l Z hw Q.transitive trW Q.src sw em wQ hα.predecessor_mem diag lin checked
    (img 3) (img 4) (img 5) (fn0_function_l kp h.1.2.1).1 (fn0_function_l kp h.1.2.2.1).1
    (h.2.2.2.1.function_l kp) fixed counts (fun _ _ ku => (checked.2.2.2.1.index_l ku).2)
  exact ⟨v,b,W,V,e,cert,rfl,rfl,rfl,rfl,ei,rfl,kq,ab,img,sw,trW,em,kr,
    fun k kk => ⟨fixed k (ei.symm ▸ kk),common k (ei.symm ▸ kk)⟩,
    β,T₁,Q₁,G₁,H₁,l,βl,upper,line,zb,stp,lim,lb,ze⟩

end YesMetaZFC.SetTheory.Pmax
