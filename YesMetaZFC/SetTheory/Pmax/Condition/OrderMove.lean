import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix
import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryLength

section _merged_0_OrderPrefixFixed
/-! # 运输完整档案时逐点保留遗传可数的历史行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 原过渡表的边在两个索引及图取代入值后保持。 -/
theorem co_map_move_l {ω c d X Y R S j G G' i i' k k' f f' : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (gg : Rd_entry_d G G' j) (ii : Rd_entry_d i i' j) (kk : Rd_entry_d k k' j) (ff : Rd_entry_d f f' j) :
    It_map_d G i k f ↔ It_map_d G' i' k' f' := by
  let ρ : Env M 4 := ⟨fun n => [G,i,k,f].get n,fun _ => G⟩
  let η : Env M 4 := ⟨fun n => [G',i',k',f'].get n,fun _ => G'⟩
  let φ := it_map0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have h := smap_delta_l I Z hw xt yt mx my map φ (it_map0_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (it_map0_delta_l ..) ρ η (Fin.cases gg (Fin.cases ii (Fin.cases kk (Fin.cases ff (fun n => Fin.elim0 n)))))
  have read (ξ : Env M 4) := it_map0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  exact it_map0_iff_l.symm.trans ((read ρ).symm.trans (h.trans ((read η).trans it_map0_iff_l)))

/-- 对上方模型内部可数的旧行，档案运输保留原模型码、所有入边与原滤子。 -/
theorem co_transport_counted_prefix_l {ω c d X Y R S e α T N G H B z κ J l N' G' H' : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y e)
    (wX : M.mem ω X) (lα : M.mem l α)
    (a : It_diagram_d I ω α T N G) (lin : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (cert : Co_history_eval0_d B α T N G H z κ J)
    (nn : Rd_entry_d N N' e) (gg : Rd_entry_d G G' e) (hh : Rd_entry_d H H' e)
    (models : M.IsSetFunction I N') (arrows : M.IsSetFunction I G') (filters : M.IsSetFunction I H')
    (index : ∀ i, M.mem i l → Rd_entry_d i i e)
    (count : ∀ i c D V, M.mem i l → Rd_entry_d i c N → Smdl_d I c D V →
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f D ω)
    (shape : ∀ i U, Rd_entry_d i U H → ∃ k, M.SuccessorOf i k) :
    ∀ i, M.mem i l → Co_history_stage_same_d i N N' G G' H H' ∧
      ∀ b D V, Rd_entry_d i b N → Smdl_d I b D V → ∀ x, M.mem x D → Rd_entry_d x x e := by
  obtain_dep ⟨⟨_,nB,_,_,_,_⟩,chart,_,uf,succ,_⟩ := cert
  have active {i} (il : M.mem i l) := a.order.ordinal.transitive l lα i il
  have fixed {i b D V} (il : M.mem i l) (ib : Rd_entry_d i b N) (sm : Smdl_d I b D V) :
      M.mem D X ∧ Rd_entry_d D D e ∧ (∀ x, M.mem x D → Rd_entry_d x x e) ∧ Rd_entry_d b b e := by
    have bX := (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember nn) ib).2
    have coords := sm.1.mem_l M xt bX
    obtain_dep ⟨A,_,W,_,c',_⟩ := chart i (active il) b (nB.bound_l ib).2 ib
    obtain_dep ⟨tr,sm'⟩ := (co_member0_iff_l K).mp c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm sm'.1
    obtain_dep ⟨f,fX,fi⟩ := count i b D V il ib sm
    obtain_dep ⟨aa,point,_⟩ := map.countable_fixed_l Z hw xt yt mx my wX coords.1 tr fX fi
    have rel : M.IsSetRelationOn I V D := ⟨sm.2.2.1,fun x y xy =>
      let h := (sm'.2 x y).mp xy; ⟨h.1,h.2.1⟩⟩
    have ww := map.fixed_relation_l Z hw xt yt mx my aa point coords.2 rel
    exact ⟨coords.1,aa,point,map.fixed_pair_l Z hw xt yt mx my bX sm.1 aa ww⟩
  have filterFix {i U} (il : M.mem i l) (iu : Rd_entry_d i U H) : Rd_entry_d U U e := by
    obtain_dep ⟨k,sk⟩ := shape i U iu
    have ki := sk.predecessor_mem
    obtain_dep ⟨b,_,D,_,V,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_,kb,co,_,_,_,_,_,_,iu',raw,_⟩ := succ i (active il) k ki sk
    obtain_dep ⟨_,sm⟩ := (co_member0_iff_l K).mp co
    obtain_dep ⟨_,aa,point,_⟩ := fixed ((a.order.ordinal.mem lα).transitive i il k ki) kb sm.1
    obtain_dep ⟨q,_,gen⟩ := raw
    have eq := (uf.function_l K).2 i u U iu' iu
    subst U
    exact map.fixed_subset_l Z hw xt yt mx my aa point
      (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember hh) iu').2 gen.2.1
  intro i il
  refine ⟨?_,fun b D V ib sm => (fixed il ib sm).2.2.1⟩
  refine ⟨?_,?_,?_⟩
  · obtain_dep ⟨b,D,V,ib,sm⟩ := a.model_l Z (active il)
    have ib' := (map.entry_l Z hw xt yt mx my (index i il) (fixed il ib sm).2.2.2 nn).mp ib
    exact fun c => ⟨fun ic => (a.model_function.2 i b c ib ic) ▸ ib',fun ic => (models.2 i b c ib' ic) ▸ ib⟩
  · intro k ki f
    have kl := ki.elim (fun eq => eq.symm ▸ il) ((a.order.ordinal.mem lα).transitive i il k)
    have order : Rd_entry_d k i T := ki.elim (fun eq => eq.symm ▸ a.order.refl i (active il)) (lin k i (active il))
    obtain_dep ⟨g,kg⟩ := a.map_l Z order
    obtain_dep ⟨b,D,V,kb,sm⟩ := a.model_l Z (active kl)
    obtain_dep ⟨b',D',V',ib,sm'⟩ := a.model_l Z (active il)
    obtain_dep ⟨_,t,point,_⟩ := fixed kl kb sm
    obtain_dep ⟨dx,_,point',_⟩ := fixed il ib sm'
    have fn := (a.elementary k i g b D V b' D' V' kg kb ib sm sm').1.1
    have gX : M.mem g X := by
      obtain_dep ⟨p,_,pg⟩ := kg
      exact (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember gg) pg).2
    have fix := map.fixed_function_l Z hw xt yt mx my t point dx gX (fn0_of_function_l K fn)
      (fun x y xy => point' y (fn.output_mem_of_pairMember xy))
    have kg' := (co_map_move_l Z hw xt yt mx my map gg (index k kl) (index i il) fix).mp kg
    exact ⟨fun h => a.map_unique_l Z kg h ▸ kg',fun h => by
      obtain_dep ⟨p,tag,pg⟩ := kg'
      obtain_dep ⟨q,tag',qh⟩ := h
      exact (arrows.2 p g f pg (kpair_unique_l M Z.1 tag' tag ▸ qh)) ▸ kg⟩
  · intro U
    constructor
    · intro iu
      exact (map.entry_l Z hw xt yt mx my (index i il) (filterFix il iu) hh).mp iu
    · intro iu
      let φ := rd_entry0_m (.bound (2 : Fin 3)) .newest (.bound 1)
      let ρ : Env M 2 := ⟨Fin.cases H (fun _ => i),fun _ => i⟩
      let η : Env M 2 := ⟨Fin.cases H' (fun _ => i),fun _ => i⟩
      have back := map.exists_delta_l Z hw xt yt mx my φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
        (rd_entry0_delta_l ..) ρ η (Fin.cases hh (fun _ => index i il))
      have uY := (rd_entry_transitive_l yt (map.1.1.output_mem_of_pairMember hh) iu).2
      obtain_dep ⟨v,_,iv⟩ := back.mpr ⟨U,uY,(rd_entry0_sat_l Z.1 ..).mpr iu⟩
      have iv₀ : Rd_entry_d i v H := (rd_entry0_sat_l Z.1 ..).mp iv
      have iv' := (map.entry_l Z hw xt yt mx my (index i il) (filterFix il iv₀) hh).mp iv₀
      exact filters.2 i v U iv' iu ▸ iv₀

end YesMetaZFC.SetTheory.Pmax
end _merged_0_OrderPrefixFixed

section _merged_1_OrderMove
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 由原加强的实际 HC 证书固定根参数及根模型码，同时把证书搬进新行。 -/
theorem co_strength_root_fixed_l {ω Ω z p d Y S b W V e : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (ty : M.TransitiveSet Y) (sy : Smem_d I d Y S)
    (wY : M.mem ω Y) (count : Kh_counted_in_d Y ω p) (c₀Y : M.mem P.c Y)
    (trW : M.TransitiveSet W) (sw : Smem_d I b W V) (em : Smap_d I ω d b Y W e) :
    Rd_entry_d z z e ∧ Rd_entry_d P.k.val P.k.val e ∧ Rd_entry_d P.J.val P.J.val e ∧
      Rd_entry_d P.c P.c e ∧ Rd_entry_d P.a.val P.a.val e ∧ Kh_counted_in_d W ω p := by
  obtain_dep ⟨o,eo,oω⟩ := hw.1.1
  have zω : M.mem z ω := (Z.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (empty x))) ▸ oω
  have zz := em.natural_l Z hw ty trW sy sw wY z zω
  obtain_dep ⟨C,cQ,h,hQ,cover⟩ := count
  have fn := fn0_function_l kp cover.2.2.1
  have inj : M.IsSetInjectionFromTo I h C ω := ⟨fn,fun a b i ai bi =>
    cover.2.2.2 a (fn.input_mem_of_pairMember ai) b (fn.input_mem_of_pairMember bi) i
      (fn.output_mem_of_pairMember ai) ai bi⟩
  obtain_dep ⟨cc,fix,h',h'W,hi⟩ := em.countable_fixed_l Z hw ty trW sy sw wY cQ cover.1 hQ inj
  have insideRoot := Rt_tuple_d.members_l P.code cover.1 cover.2.1
  have dC : M.mem P.D C := insideRoot 0
  have iC : M.mem P.J.val C := insideRoot 1
  have aC : M.mem P.a.val C := insideRoot 2
  have κC := cover.1 P.D dC P.k.val P.k.property
  have r₀Q := (P.src.1.1.mem_l M ty c₀Y).2
  obtain_dep ⟨c',_,ce⟩ := em.1.1.2.2 P.c c₀Y
  obtain_dep ⟨R',_,re⟩ := em.1.1.2.2 P.R r₀Q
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
  exact_pack ⟨zz,fix _ κC,fix _ iC,cfix,fix _ aC,C,em.1.1.output_mem_of_pairMember cc,h',h'W,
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
  obtain_dep ⟨α,T,N,G,H,i,d,Y,S,j,J',_,_,B,hα,diag,lin,zc,steps,limits,id,trY,sy,zj,jQ,yQ,ab,jJ,low,aQ,_,_,rows,_,_,
    tQ,nQ,gQ,hQ,_,_,_,_,_,bQ,checked⟩ := co_strength_normalized_inside_l CM hw empty P Q row pq
  obtain_dep ⟨β,T₁,Q₁,G₁,H₁,l,b,W,V,e,K,βl,upper,line,zb,stp,lim,lb,trW,sw,ze,_,wR,par,ideal,high⟩ := qr.2
  have em := upper.elementary z l e Q.c Q.D Q.R b W V ze zb lb Q.src.1 sw.1
  have wQ : M.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  have ⟨zQ,cQ⟩ := rd_entry_transitive_l Q.transitive nQ zc
  obtain_dep ⟨zz,kfix,jfix,cfix,afix,countW⟩ := co_strength_root_fixed_l CM hw empty P Q.transitive Q.src wQ pq.1 cQ trW sw em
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
    obtain_dep ⟨x,_,hx⟩ := em.1.1.2.2 (v b) (u b).property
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
  obtain_dep ⟨C,cW,h',h'W,cover⟩ := countW
  have counted : Kh_counted_in_d R.D ω p :=
    ⟨C,wsub _ cW,h',wsub _ h'W,cover⟩
  refine_pack ⟨w,fun n => wsub _ (em.1.1.output_mem_of_pairMember (img n)),counted,checked',
    em.1.1.1.2 _ _ _ (img 6) zz,em.1.1.1.2 _ _ _ (img 7) kfix,
    em.1.1.1.2 _ _ _ (img 8) jfix,em.1.1.1.2 _ _ _ (img 9) cfix,
    em.1.1.1.2 _ _ _ (img 16) afix,em.1.1.1.2 _ _ _ (img 17) par,trace,?_⟩
  intro wf
  have kq := co_strength_last_height_l Z hw P Q diag zc id trY sy zj jJ low
  have kr := co_strength_last_height_l Z hw Q R upper zb lb trW sw ze ideal high
  obtain_dep ⟨ei,counts,small⟩ := co_strength_end_index_l Z wf hw empty P Q row pq.1 diag hα lin zc rows steps limits
    id sy zj kq aQ nQ gQ bQ checked
  have fixed k (ki : M.mem k i) : Rd_entry_d k k e := by
    obtain_dep ⟨s,sQ,si⟩ := small k ki
    exact (em.countable_fixed_l Z hw Q.transitive trW Q.src sw wQ
      (Q.transitive α aQ k (diag.order.ordinal.transitive i hα.predecessor_mem k ki))
      (diag.order.ordinal.mem (diag.order.ordinal.transitive i hα.predecessor_mem k ki)).transitive sQ si).1
  have h : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := checked'.1
  have common := co_transport_counted_prefix_l Z hw Q.transitive trW Q.src sw em wQ hα.predecessor_mem diag lin checked
    (img 3) (img 4) (img 5) (fn0_function_l kp h.1.2.1).1 (fn0_function_l kp h.1.2.2.1).1
    (h.2.2.2.1.function_l kp) fixed counts (fun _ _ ku => (checked.2.2.2.1.index_l ku).2)
  exact_pack ⟨v,b,W,V,e,cert,rfl,rfl,rfl,rfl,ei,rfl,kq,ab,img,sw,trW,em,kr,
    fun k kk => ⟨fixed k (ei.symm ▸ kk),common k (ei.symm ▸ kk)⟩,
    β,T₁,Q₁,G₁,H₁,l,βl,upper,line,zb,stp,lim,lb,ze⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_OrderMove
