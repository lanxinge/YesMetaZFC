import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledAdvance

/-! # 实际线性前缀列的相容并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp
local_alias "ι" => Fin.natAdd (m := 4) 2

structure Co_sequence_d (ω Ω z c₀ κ₀ J₀ S F δ : M.Domain) : Prop where
  indexed : M.IsSequenceOfLength I F δ
  row : ∀ i r, Rd_entry_d i r F → ∃ v : Fin 6 → M.Domain, Rt_tuple_d v r ∧
    M.SuccessorOf (v 0) i ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  keep : ∀ i j r s (v w : Fin 6 → M.Domain), M.mem i j → Rd_entry_d i r F → Rd_entry_d j s F →
    Rt_tuple_d v r → Rt_tuple_d w s → Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) (w 2) (w 3) (w 4) (w 5)

theorem Co_sequence_d.read_l {ω Ω z c₀ κ₀ J₀ S F δ i r : M.Domain} {v : Fin 6 → M.Domain}
    (seq : Co_sequence_d Z ω Ω z c₀ κ₀ J₀ S F δ) (ir : Rd_entry_d i r F) (code : Rt_tuple_d v r) :
    M.SuccessorOf (v 0) i ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  obtain_dep ⟨w,cw,hw⟩ := seq.row i r ir
  exact rt_tuple_inj_l cw code ▸ hw

theorem co_keeps_refl_l {δ Q G H E : M.Domain} : Co_keeps_d δ Q G H E Q G H E :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem Co_keeps_d.trans_l {δ a Q G H E q g h e q' g' h' e' : M.Domain}
    (sub : M.MemberSubset δ a) (first : Co_keeps_d δ Q G H E q g h e)
    (last : Co_keeps_d a q g h e q' g' h' e') : Co_keeps_d δ Q G H E q' g' h' e' :=
  ⟨fun i hi b => (last.1 i (sub i hi) b).trans (first.1 i hi b),
    fun i j f hj => (last.2.1 i j f (sub j hj)).trans (first.2.1 i j f hj),
    fun i hi u => (last.2.2.1 i (sub i hi) u).trans (first.2.2.1 i hi u),
    fun i hi u => (last.2.2.2 i (sub i hi) u).trans (first.2.2.2 i hi u)⟩

theorem co_successor_prefix_l {δ i a : M.Domain} (E : Extensional M)
    (oδ : M.IsOrdinal δ) (iδ : M.mem i δ) (sa : M.SuccessorOf a i) :
    M.MemberSubset a δ := fun j ja => ((sa j).mp ja).elim (oδ.transitive i iδ j) (fun eq =>
      (E.eq_of_same_members j i eq).symm ▸ iδ)

section
variable (a : Fin 4)
private set_predicate Co_column_d / co_column_m[a] (C x) in M :=
  ⟪∃ v : 6, ∃ r ∈ C, rt_tuple_sat_l(v,r) ∧ x ∈ v[⌜ι a⌝ₛ]⟫
end

/-- 对实际值域取四表的并。极限检验和调度判据在其原目标的前缀中兑现。 -/
theorem co_sequence_union_l {ω Ω z c₀ κ₀ J₀ S F δ : M.Domain}
    (lim : M.IsLimitOrdinal δ) (seq : Co_sequence_d Z ω Ω z c₀ κ₀ J₀ S F δ) :
    ∃ T Q G H E, Co_history_d Z ω Ω z c₀ κ₀ J₀ S δ T Q G H E ∧
      ∀ i r (v : Fin 6 → M.Domain), Rd_entry_d i r F → Rt_tuple_d v r →
        Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) Q G H E := by
  obtain_dep ⟨C,range⟩ := ZF.exists_range_of_setFunction Z I seq.indexed.2.1 seq.indexed.2.2
  obtain_dep ⟨B,bt,BC,_⟩ := ZF.tc_exists_l I Z C
  have collect (a : Fin 4) : ∃ U, ∀ x, M.mem x U ↔ Co_column_d a C x := by
    let φ : UnarySchema 1 := {code := closedₛ co_column_m a (.bound 1) .newest}
    let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
    obtain_dep ⟨U,us⟩ := ZF.separation_exists_d Z φ ρ B
    have sat x : φ.denote ρ x ↔ Co_column_d a C x := readₛ co_column_sat_l a (hE := Z.1) ..
    refine ⟨U,fun x => (us x).trans ((and_congr_right fun _ => sat x).trans ⟨And.right,fun q => ⟨?_,q⟩⟩)⟩
    obtain_dep ⟨v,r,hr,code,hx⟩ := q
    exact bt _ (Rt_tuple_d.members_l code bt (bt C BC r hr) (ι a)) x hx
  obtain_dep ⟨U,us⟩ := Classical.axiomOfChoice collect
  have inside {i r} {v : Fin 6 → M.Domain} (ir : Rd_entry_d i r F) (code : Rt_tuple_d v r) : M.MemberSubset (v 0) δ :=
    co_successor_prefix_l Z.1 lim.1 ((seq.indexed.2.2 i).mpr ⟨r,ir⟩) (seq.read_l Z ir code).1
  have entry a i x : Rd_entry_d i x (U a) ↔ ∃ j r, ∃ v : Fin 6 → M.Domain,
      Rd_entry_d j r F ∧ Rt_tuple_d v r ∧ Rd_entry_d i x (v (ι a)) := by
    refine ⟨fun ⟨p,pair,hp⟩ => ?_,fun ⟨j,r,v,jr,cv,p,pair,hp⟩ =>
      ⟨p,pair,(us a p).mpr ⟨v,r,(range r).mpr ⟨j,jr⟩,cv,hp⟩⟩⟩
    obtain_dep ⟨v,r,hr,cv,pv⟩ := (us a p).mp hp
    obtain_dep ⟨j,jr⟩ := (range r).mp hr
    exact_pack ⟨j,r,v,jr,cv,p,pair,pv⟩
  have map i j f : It_map_d (U 1) i j f ↔ ∃ l r, ∃ v : Fin 6 → M.Domain,
      Rd_entry_d l r F ∧ Rt_tuple_d v r ∧ It_map_d (v 3) i j f := by
    refine ⟨fun ⟨p,pair,pf⟩ => ?_,fun ⟨l,r,v,lr,cv,p,pair,pf⟩ =>
      ⟨p,pair,(entry 1 p f).mpr ⟨l,r,v,lr,cv,pf⟩⟩⟩
    obtain_dep ⟨l,r,v,lr,cv,pf⟩ := (entry 1 p f).mp pf
    exact_pack ⟨l,r,v,lr,cv,p,pair,pf⟩
  have cover i (iδ : M.mem i δ) : ∃ r, ∃ v : Fin 6 → M.Domain, Rd_entry_d i r F ∧ Rt_tuple_d v r ∧ M.mem i (v 0) := by
    obtain_dep ⟨r,ir⟩ := (seq.indexed.2.2 i).mp iδ
    obtain_dep ⟨v,cv,len,_⟩ := seq.row i r ir
    exact ⟨r,v,ir,cv,len.predecessor_mem⟩
  have compare {i j r s} {v w : Fin 6 → M.Domain} (ir : Rd_entry_d i r F) (js : Rd_entry_d j s F)
      (cv : Rt_tuple_d v r) (cw : Rt_tuple_d w s) :
      ∃ l t, ∃ x : Fin 6 → M.Domain, Rd_entry_d l t F ∧ Rt_tuple_d x t ∧
        Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) (x 2) (x 3) (x 4) (x 5) ∧
        Co_keeps_d (w 0) (w 2) (w 3) (w 4) (w 5) (x 2) (x 3) (x 4) (x 5) := by
    rcases lim.1.wellOrder.linear.compare i ((seq.indexed.2.2 i).mpr ⟨r,ir⟩)
        j ((seq.indexed.2.2 j).mpr ⟨s,js⟩) with eq | ij | ji
    · have e := Z.1.eq_of_same_members i j eq
      subst j
      have e := seq.indexed.2.1.2 i r s ir js
      subst s
      have eq := rt_tuple_inj_l cv cw
      subst w
      exact_pack ⟨i,r,v,ir,cv,co_keeps_refl_l,co_keeps_refl_l⟩
    · exact_pack ⟨j,s,w,js,cw,seq.keep i j r s v w ij ir js cv cw,co_keeps_refl_l⟩
    · exact_pack ⟨i,r,v,ir,cv,co_keeps_refl_l,seq.keep j i s r w v ji js ir cw cv⟩
  have table {i r} {v : Fin 6 → M.Domain} (ir : Rd_entry_d i r F) (cv : Rt_tuple_d v r) :
      ∀ a, M.IsSetFunction I (v (ι a)) := by
    obtain_dep ⟨diag,_,_,_,ef,_,_,steps,_,_⟩ := (seq.read_l Z ir cv).2
    exact Fin.cases diag.model_function (Fin.cases diag.map_function (Fin.cases steps.1
      (Fin.cases ef (fun a => Fin.elim0 a))))
  have push {i r} {v w : Fin 6 → M.Domain} (ir : Rd_entry_d i r F) (cv : Rt_tuple_d v r)
      (k : Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) (w 2) (w 3) (w 4) (w 5)) :
      ∀ a p x, Rd_entry_d p x (v (ι a)) → Rd_entry_d p x (w (ι a)) := by
    obtain_dep ⟨diag,_,_,_,_,eb,hb,_,_,_⟩ := (seq.read_l Z ir cv).2
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a))))
    · intro p x px
      exact (k.1 p ((diag.model_domain p).mpr ⟨x,px⟩) x).mpr px
    · intro p x px
      obtain_dep ⟨i,j,pair⟩ := diag.order.relation p ((diag.map_domain p).mpr ⟨x,px⟩)
      have ij : It_map_d (v 3) i j x := ⟨p,pair,px⟩
      obtain_dep ⟨q,qp,qx⟩ := (k.2.1 i j x (diag.order.bound i j (diag.map_bound_l Z ij)).2).mpr ij
      exact kpair_unique_l M Z.1 qp pair ▸ qx
    · intro p x px
      exact (k.2.2.1 p (hb p x px).1 x).mpr px
    · intro p x px
      exact (k.2.2.2 p (eb p x px).1 x).mpr px
  have uf a : M.IsSetFunction I (U a) := by
    refine ⟨fun p hp => ?_,fun k x y kx ky => ?_⟩
    · obtain_dep ⟨v,r,hr,cv,pv⟩ := (us a p).mp hp
      obtain_dep ⟨i,ir⟩ := (range r).mp hr
      exact (table ir cv a).1 p pv
    · obtain_dep ⟨i,r,v,ir,cv,ix⟩ := (entry a k x).mp kx
      obtain_dep ⟨j,s,w,js,cw,jy⟩ := (entry a k y).mp ky
      obtain_dep ⟨l,t,u,lt,cu,kv,kw⟩ := compare ir js cv cw
      exact (table lt cu a).2 k x y (push ir cv kv a k x ix) (push js cw kw a k y jy)
  have old {i r} {v : Fin 6 → M.Domain} (ir : Rd_entry_d i r F) (cv : Rt_tuple_d v r) :
      Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) (U 0) (U 1) (U 2) (U 3) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro k hk x
      refine ⟨fun h => ?_,fun h => (entry 0 k x).mpr ⟨i,r,v,ir,cv,h⟩⟩
      obtain_dep ⟨j,s,w,js,cw,hs⟩ := (entry 0 k x).mp h
      obtain_dep ⟨_,_,_,_,_,kv,kw⟩ := compare ir js cv cw
      exact (kv.1 k hk x).mp (push js cw kw 0 k x hs)
    · intro k l f hl
      refine ⟨fun h => ?_,fun h => (map k l f).mpr ⟨i,r,v,ir,cv,h⟩⟩
      obtain_dep ⟨j,s,w,js,cw,hs⟩ := (map k l f).mp h
      obtain_dep ⟨_,_,_,_,_,kv,kw⟩ := compare ir js cv cw
      have diag := (seq.read_l Z js cw).2.1
      exact (kv.2.1 k l f hl).mp ((kw.2.1 k l f (diag.order.bound k l (diag.map_bound_l Z hs)).2).mpr hs)
    · intro k hk x
      refine ⟨fun h => ?_,fun h => (entry 2 k x).mpr ⟨i,r,v,ir,cv,h⟩⟩
      obtain_dep ⟨j,s,w,js,cw,hs⟩ := (entry 2 k x).mp h
      obtain_dep ⟨_,_,_,_,_,kv,kw⟩ := compare ir js cv cw
      exact (kv.2.2.1 k hk x).mp (push js cw kw 2 k x hs)
    · intro k hk x
      refine ⟨fun h => ?_,fun h => (entry 3 k x).mpr ⟨i,r,v,ir,cv,h⟩⟩
      obtain_dep ⟨j,s,w,js,cw,hs⟩ := (entry 3 k x).mp h
      obtain_dep ⟨_,_,_,_,_,kv,kw⟩ := compare ir js cv cw
      exact (kv.2.2.2 k hk x).mp (push js cw kw 3 k x hs)
  obtain_dep ⟨T,ord,order,_⟩ := it_linear_order_l kp lim.1
  have linear i j (jδ : M.mem j δ) (ij : M.mem i j) := (order i j).mpr ⟨lim.1.transitive j jδ i ij,jδ,.inr ij⟩
  have dom i : M.mem i δ ↔ ∃ x, Rd_entry_d i x (U 0) := by
    refine ⟨fun hi => ?_,fun ⟨x,ix⟩ => ?_⟩
    · obtain_dep ⟨r,v,ir,cv,hi⟩ := cover i hi
      obtain_dep ⟨x,ix⟩ := ((seq.read_l Z ir cv).2.1.model_domain i).mp hi
      exact ⟨x,(old ir cv).1 i hi x |>.mpr ix⟩
    · obtain_dep ⟨j,r,v,jr,cv,ix⟩ := (entry 0 i x).mp ix
      exact inside jr cv i (((seq.read_l Z jr cv).2.1.model_domain i).mpr ⟨x,ix⟩)
  have gd p : M.mem p T ↔ ∃ f, Rd_entry_d p f (U 1) := by
    refine ⟨fun hp => ?_,fun ⟨f,pf⟩ => ?_⟩
    · obtain_dep ⟨i,j,pair⟩ := ord.relation p hp
      obtain_dep ⟨iδ,jδ,ij⟩ := (order i j).mp ⟨p,pair,hp⟩
      obtain_dep ⟨r,v,jr,cv,jv⟩ := cover j jδ
      obtain_dep ⟨d,lin,_⟩ := (seq.read_l Z jr cv).2
      have ed := ij.elim (fun eq => eq.symm ▸ d.order.refl j jv) (lin i j jv)
      obtain_dep ⟨f,if'⟩ := d.map_l Z ed
      obtain_dep ⟨q,pq,qf⟩ := ((old jr cv).2.1 i j f jv).mpr if'
      exact ⟨f,kpair_unique_l M Z.1 pq pair ▸ qf⟩
    · obtain_dep ⟨l,r,v,lr,cv,pf⟩ := (entry 1 p f).mp pf
      have d := (seq.read_l Z lr cv).2.1
      obtain_dep ⟨i,j,pair⟩ := d.order.relation p ((d.map_domain p).mpr ⟨f,pf⟩)
      have e := d.map_bound_l Z (show It_map_d (v 3) i j f from ⟨p,pair,pf⟩)
      obtain_dep ⟨iv,jv⟩ := d.order.bound i j e
      obtain_dep ⟨q,qp,qt⟩ := (order i j).mpr ⟨inside lr cv i iv,inside lr cv j jv,d.order.forward i j e⟩
      exact kpair_unique_l M Z.1 qp pair ▸ qt
  have base {i j f} (ijf : It_map_d (U 1) i j f) : Rd_entry_d i j T := by
    obtain_dep ⟨p,pair,pf⟩ := ijf
    exact ⟨p,pair,(gd p).mpr ⟨f,pf⟩⟩
  have earlier {i j l r} {v : Fin 6 → M.Domain} (lr : Rd_entry_d l r F) (cv : Rt_tuple_d v r) (jv : M.mem j (v 0))
      (e : Rd_entry_d i j T) : M.mem i (v 0) := by
    rcases ord.forward i j e with h | h
    · exact h.symm ▸ jv
    · exact (seq.read_l Z lr cv).2.1.order.ordinal.transitive j jv i h
  have d : It_diagram_d I ω δ T (U 0) (U 1) := by
    refine_pack ⟨ord,uf 0,dom,?_,uf 1,gd,?_,?_,?_⟩
    · intro i c ic
      obtain_dep ⟨j,r,v,jr,cv,ic⟩ := (entry 0 i c).mp ic
      exact (seq.read_l Z jr cv).2.1.models i c ic
    · intro i j f c X R b Y W ijf ic jb src dst
      obtain_dep ⟨r,v,jr,cv,jv⟩ := cover j (ord.bound i j (base ijf)).2
      have k := old jr cv
      exact (seq.read_l Z jr cv).2.1.elementary i j f c X R b Y W ((k.2.1 i j f jv).mp ijf)
        ((k.1 i (earlier jr cv jv (base ijf)) c).mp ic) ((k.1 j jv b).mp jb) src dst
    · intro i f if' x y xy
      obtain_dep ⟨j,r,v,jr,cv,oldArrow⟩ := (map i i f).mp if'
      exact (seq.read_l Z jr cv).2.1.identity i f oldArrow x y xy
    · intro i j l f g h ijf jlg ilh x y u xy yu
      obtain_dep ⟨r,v,lr,cv,lv⟩ := cover l (ord.bound j l (base jlg)).2
      have k := (old lr cv).2.1
      exact (seq.read_l Z lr cv).2.1.comp i j l f g h ((k i j f (earlier lr cv lv (base jlg))).mp ijf)
        ((k j l g lv).mp jlg) ((k i l h lv).mp ilh) x y u xy yu
  have zc : Rd_entry_d z c₀ (U 0) := by
    obtain ⟨i,iδ⟩ := lim.2.1
    obtain_dep ⟨r,v,ir,cv,_⟩ := cover i iδ
    exact (entry 0 z c₀).mpr ⟨i,r,v,ir,cv,(seq.read_l Z ir cv).2.2.2.1⟩
  have eb i e (ie : Rd_entry_d i e (U 3)) : M.mem i δ ∧ M.mem i Ω := by
    obtain_dep ⟨j,r,v,jr,cv,ie⟩ := (entry 3 i e).mp ie
    obtain_dep ⟨_,_,_,_,_,eb,_,_,_,_⟩ := (seq.read_l Z jr cv).2
    exact ⟨inside jr cv i (eb i e ie).1,(eb i e ie).2⟩
  have hb i h (ih : Rd_entry_d i h (U 2)) : M.mem i δ ∧ ∃ k, M.SuccessorOf i k := by
    obtain_dep ⟨j,r,v,jr,cv,ih⟩ := (entry 2 i h).mp ih
    obtain_dep ⟨_,_,_,_,_,_,hb,_,_,_⟩ := (seq.read_l Z jr cv).2
    exact ⟨inside jr cv i (hb i h ih).1,(hb i h ih).2⟩
  refine_pack ⟨T,U 0,U 1,U 2,U 3,⟨d,linear,zc,?_,uf 3,eb,hb,⟨uf 2,?_⟩,?_,?_⟩,fun i r v ir cv => old ir cv⟩
  · intro i iδ
    obtain_dep ⟨r,v,ir,cv,iv⟩ := cover i iδ
    obtain_dep ⟨_,_,_,stage,_,_,_,_,_,_⟩ := (seq.read_l Z ir cv).2
    obtain_dep ⟨c,X,R,ic,tr,sm,enum⟩ := stage i iv
    refine_pack ⟨c,X,R,(entry 0 i c).mpr ⟨i,r,v,ir,cv,ic⟩,tr,sm,fun iΩ => ?_⟩
    obtain_dep ⟨e,f,ie,fn,inj,onto⟩ := enum iΩ
    exact_pack ⟨e,f,(entry 3 i e).mpr ⟨i,r,v,ir,cv,ie⟩,fn,inj,onto⟩
  · intro i j iδ si
    obtain_dep ⟨r,v,ir,cv,iv⟩ := cover i iδ
    obtain_dep ⟨diag,_,_,_,_,_,_,steps,_,_⟩ := (seq.read_l Z ir cv).2
    have k := old ir cv
    have jv := diag.order.ordinal.transitive i iv j si.predecessor_mem
    obtain_dep ⟨h,ih,step⟩ := steps.2 i j iv si
    exact ⟨h,(k.2.2.1 i iv h).mpr ih,fun p a J c X R b Y W f zp ka jJ jc src ib dst jf =>
      step p a J c X R b Y W f ((k.2.1 z j p jv).mp zp) ka jJ ((k.1 j jv c).mp jc) src
        ((k.1 i iv b).mp ib) dst ((k.2.1 j i f iv).mp jf)⟩
  · intro i c X R iδ il ic src x xX
    obtain_dep ⟨r,v,ir,cv,iv⟩ := cover i iδ
    obtain_dep ⟨_,_,_,_,_,_,_,_,limits,_⟩ := (seq.read_l Z ir cv).2
    have k := old ir cv
    obtain_dep ⟨j,ji,f,y,jf,yx⟩ := limits i c X R iv il ((k.1 i iv c).mp ic) src x xX
    exact_pack ⟨j,ji,f,y,(k.2.1 j i f iv).mpr jf,yx⟩
  · intro i j iδ si p a J c X R f zp ka jJ jc src jf
    obtain_dep ⟨r,v,ir,cv,iv⟩ := cover i iδ
    obtain_dep ⟨diag,_,_,_,_,_,_,_,_,schedule⟩ := (seq.read_l Z ir cv).2
    have k := old ir cv
    have jv := diag.order.ordinal.transitive i iv j si.predecessor_mem
    obtain_dep ⟨h,b,ih,ab,lt,fix,req,trace⟩ := schedule i j iv si p a J c X R f
      ((k.2.1 z j p jv).mp zp) ka jJ ((k.1 j jv c).mp jc) src ((k.2.1 j i f iv).mp jf)
    exact_pack ⟨h,b,(k.2.2.1 i iv h).mpr ih,ab,lt,fix,fun A hA => req A
      ((co_seed_request_prefix_l Z diag jv k.2.1 (fun i e hi => k.2.2.2 i hi e)).mp hA),trace⟩

end YesMetaZFC.SetTheory.Pmax
