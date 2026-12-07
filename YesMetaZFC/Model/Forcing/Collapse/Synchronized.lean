import YesMetaZFC.Model.Forcing.Collapse.NameCode
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.CantorBernstein

/-! # 两次有限序列坍缩的同长稠密图 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Descriptive SetTheory.Internal SetTheory.InnerModel
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Fs_sync_d / fs_sync_m (f d e p v) in M using I :=
  ⟪∃ t q r, fseq_recode_sat_l(f,p,t) ∧ fseq_recode_sat_l(d,t,q) ∧
    fseq_recode_sat_l(e,t,r) ∧ kpair0_sat_l(v,q,r)⟫

/-- 字母双射逐坐标把单一坍缩送到积条件的同长部分。反映序，且像稠密。 -/
theorem fseq_sync_dense_l {ω X Y A B P Q R S C U L f : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I L X Y)
    (ix : ∃ x, M.mem x X) (iy : ∃ y, M.mem y Y)
    (bij : M.IsSetBijectionFromTo I f A L)
    (ps : Fseq_space_d I ω X P) (qs : Fseq_space_d I ω Y Q)
    (bs : Fseq_space_d I ω A B)
    (rp : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (rq : ∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset q p)
    (rb : ∀ p q, Entry_d M p q U ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {T : M.Domain} (prod : Prod_d Z P R Q S C T) (O : Cond_order_d M C T C) :
    ∃ F, Dmap_d B U B C T C F := by
  obtain_dep ⟨d,e,fd,fe,read⟩ := cl_pair_maps_l Z pair
  obtain_dep ⟨K,ks⟩ := ZF.fseq_space_exists_l I Z hw L
  obtain_dep ⟨G,zip,graph,_⟩ := ZF.fseq_recode_l I Z hw bs ks bij
  let ρ : Env M 3 := ⟨fun i => [f,d,e].get i,fun _ => f⟩
  let φ : BinarySchema 3 := { code := closedₛ fs_sync_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat p v : φ.denote ρ p v ↔ Fs_sync_d Z f d e p v := readₛ fs_sync_sat_l Z (hE := Z.1) ..
  have unwrap {p v} (hp : M.mem p B) (hv : Fs_sync_d Z f d e p v) :
      ∃ t q r n, M.mem n ω ∧ M.IsSetFunctionFromTo I t n L ∧
        M.IsSetFunctionFromTo I q n X ∧ M.IsSetFunctionFromTo I r n Y ∧
        Fseq_recode_d I f p t ∧ Fseq_recode_d I d t q ∧ Fseq_recode_d I e t r ∧ KPair_d M v q r := by
    obtain_dep ⟨n,hn,fp⟩ := (bs p).mp hp
    obtain_dep ⟨t,q,r,pt,tq,tr,vr⟩ := hv
    have ft := pt.function_l I Z bij.1.1 fp
    exact_pack ⟨t,q,r,n,hn,ft,tq.function_l I Z fd ft,tr.function_l I Z fe ft,pt,tq,tr,vr⟩
  obtain_dep ⟨F,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := C)
    (fun p hp => by
      obtain_dep ⟨n,_,fp⟩ := (bs p).mp hp
      obtain_dep ⟨t,ft,pt⟩ := ZF.fseq_compose_l I Z bij.1.1 fp
      obtain_dep ⟨q,_,tq⟩ := ZF.fseq_compose_l I Z fd ft
      obtain_dep ⟨r,_,tr⟩ := ZF.fseq_compose_l I Z fe ft
      obtain_dep ⟨v,hv⟩ := (I).total q r
      exact ⟨v,(sat p v).mpr ⟨t,q,r,pt,tq,tr,hv⟩⟩)
    (fun p _ v w hv hw₀ => by
      obtain_dep ⟨t,q,r,pt,tq,tr,vr⟩ := (sat p v).mp hv
      obtain_dep ⟨t',q',r',pt',tq',tr',wr⟩ := (sat p w).mp hw₀
      obtain rfl := pt.unique_l I Z.1 pt'
      obtain rfl := tq.unique_l I Z.1 tq'
      obtain rfl := tr.unique_l I Z.1 tr'
      exact (I).unique vr wr)
    (fun p v hp hv => by
      obtain_dep ⟨_,q,r,n,hn,_,fq,fr,_,_,_,vr⟩ := unwrap hp ((sat p v).mp hv)
      exact (prod.pair v).mpr ⟨q,(ps q).mpr ⟨n,hn,fq⟩,r,(qs r).mpr ⟨n,hn,fr⟩,vr⟩)
  have edge p v : Entry_d M p v F ↔ M.mem p B ∧ Fs_sync_d Z f d e p v :=
    (values p v).trans (and_congr_right fun _ => sat p v)
  have reflects {n t t' q q' r r'} (ft : M.IsSetFunctionFromTo I t n L)
      (tq : Fseq_recode_d I d t q) (tr : Fseq_recode_d I e t r)
      (tq' : Fseq_recode_d I d t' q') (tr' : Fseq_recode_d I e t' r')
      (ft' : M.IsSetFunction I t') (l : M.MemberSubset q q') (s : M.MemberSubset r r') : M.MemberSubset t t' := by
    intro z hz
    obtain_dep ⟨i,a,ia⟩ := ft.1.1 z hz
    have ia₀ : Entry_d M i a t := ⟨z,ia,hz⟩
    obtain_dep ⟨x,hx,y,hy,ax⟩ := (pair a).mp (ft.output_mem_of_pairMember ia₀)
    have ax₀ := read a x y ((pair a).mpr ⟨x,hx,y,hy,ax⟩) ax
    have transport {k u v b} (c : Fseq_recode_d I k t u) (c' : Fseq_recode_d I k t' v)
        (h : M.MemberSubset u v) (ab : Entry_d M a b k) : ∃ a', Entry_d M i a' t' ∧ Entry_d M a' b k := by
      obtain_dep ⟨w,iw,hw⟩ := (c.2 i b).mpr ⟨a,ia₀,ab⟩
      exact (c'.2 i b).mp ⟨w,iw,h w hw⟩
    obtain_dep ⟨a',ia',ax'⟩ := transport tq tq' l ax₀.1
    obtain_dep ⟨a'',ia'',ay''⟩ := transport tr tr' s ax₀.2
    have e₀ := ft'.2 i a' a'' ia' ia''
    subst a''
    obtain_dep ⟨u,_,v,_,pair'⟩ := (pair a').mp (fd.input_mem_of_pairMember ax')
    have h := read a' u v (fd.input_mem_of_pairMember ax') pair'
    have ex := fd.1.2 a' u x h.1 ax'
    have ey := fe.1.2 a' v y h.2 ay''
    subst u v
    obtain rfl := (I).unique ax pair'
    obtain_dep ⟨z',iz',hz'⟩ := ia'
    exact ((I).unique ia iz').symm ▸ hz'
  refine ⟨F,dmap_of_order_l O (fun p hp _ => (fn.2.2 p hp).imp fun _ h => h.2)
    (fun p v pv => ⟨⟨fn.input_mem_of_pairMember pv,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B
      (eq ▸ fn.input_mem_of_pairMember pv)⟩,fn.output_mem_of_pairMember pv,fun eq =>
        KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ fn.output_mem_of_pairMember pv)⟩)
    fn.1.2 ?_ ?_⟩
  · intro p p' v v' pv pv'
    obtain_dep ⟨hp,h⟩ := (edge p v).mp pv
    obtain_dep ⟨hp',h'⟩ := (edge p' v').mp pv'
    obtain_dep ⟨t,q,r,n,hn,ft,fq,fr,pt,tq,tr,vr⟩ := unwrap hp h
    obtain_dep ⟨t',q',r',m,hm,ft',fq',fr',pt',tq',tr',vr'⟩ := unwrap hp' h'
    have hq := (ps q).mpr ⟨n,hn,fq⟩
    have hr := (qs r).mpr ⟨n,hn,fr⟩
    have hq' := (ps q').mpr ⟨m,hm,fq'⟩
    have hr' := (qs r').mpr ⟨m,hm,fr'⟩
    have iff₀ := prod.pair_order_l Z (fn.output_mem_of_pairMember pv) (fn.output_mem_of_pairMember pv') vr vr'
    constructor
    · intro vv
      obtain_dep ⟨l,s⟩ := iff₀.mp vv
      have sub := reflects ft' tq' tr' tq tr ft.1 ((rp q q').mp l).2.2 ((rq r r').mp s).2.2
      obtain_dep ⟨_,_,fp'⟩ := (bs p').mp hp'
      exact (rb p p').mpr ⟨hp,hp',(pt'.subset_l I bij.1 fp' pt).mpr sub⟩
    · intro pp
      have sub := pt'.mono_l I pt ((rb p p').mp pp).2.2
      exact iff₀.mpr ⟨(rp q q').mpr ⟨hq,hq',tq'.mono_l I tq sub⟩,
        (rq r r').mpr ⟨hr,hr',tr'.mono_l I tr sub⟩⟩
  · intro v hv _
    obtain_dep ⟨q,hq,r,hr,vr⟩ := (prod.pair v).mp hv
    obtain_dep ⟨n,hn,fq⟩ := (ps q).mp hq
    obtain_dep ⟨m,hm,fr⟩ := (qs r).mp hr
    have pad {X p n m} (inh : ∃ a, M.mem a X) (hn : M.mem n ω) (hm : M.mem m ω)
        (fp : M.IsSetFunctionFromTo I p n X) (nm : M.MemberSubset n m) :
        ∃ q, M.IsSetFunctionFromTo I q m X ∧ M.MemberSubset p q := by
      obtain_dep ⟨a,ha⟩ := inh
      obtain_dep ⟨f,ff,pf,_⟩ := ds_extend_l I Z hw hn fp ha
      obtain_dep ⟨q,fq,qf,_⟩ := ds_prefix_l I Z hw ff hm
      exact ⟨q,fq,ds_prefix_mono_l I fp fq.1 pf qf nm⟩
    have synchronized : ∃ k q' r', M.mem k ω ∧ M.IsSetFunctionFromTo I q' k X ∧
        M.IsSetFunctionFromTo I r' k Y ∧ M.MemberSubset q q' ∧ M.MemberSubset r r' := by
      let ord := hw.isOrdinal (ZF.modelsKP Z)
      rcases ord.wellOrder.linear.compare n hn m hm with eq | lt | gt
      · have same := Z.1.eq_of_same_members n m eq
        exact_pack ⟨m,q,r,hm,same ▸ fq,fr,fun _ h => h,fun _ h => h⟩
      · obtain_dep ⟨q',fq',sub⟩ := pad ix hn hm fq ((ord.mem hm).transitive.memberSubset lt)
        exact_pack ⟨m,q',r,hm,fq',fr,sub,fun _ h => h⟩
      · obtain_dep ⟨r',fr',sub⟩ := pad iy hm hn fr ((ord.mem hn).transitive.memberSubset gt)
        exact_pack ⟨n,q,r',hn,fq,fr',fun _ h => h,sub⟩
    obtain_dep ⟨k,q',r',hk,fq',fr',l,s⟩ := synchronized
    obtain_dep ⟨t,ft,tq,tr⟩ := cl_pair_word_l Z pair fd fe read
      (fn0_of_function_l (ZF.modelsKP Z) fq') (fn0_of_function_l (ZF.modelsKP Z) fr')
    obtain_dep ⟨p,hp,pt⟩ := zip.2 t ((ks t).mpr ⟨k,hk,ft⟩)
    obtain_dep ⟨w,wr⟩ := (I).total q' r'
    have hq' := (ps q').mpr ⟨k,hk,fq'⟩
    have hr' := (qs r').mpr ⟨k,hk,fr'⟩
    have hw' := (prod.pair w).mpr ⟨q',hq',r',hr',wr⟩
    exact ⟨p,w,(edge p w).mpr ⟨hp,t,q',r',((graph p t).mp pt).2,tq,tr,wr⟩,
      (prod.pair_order_l Z hw' hv wr vr).mpr ⟨(rp q' q).mpr ⟨hq',hq,l⟩,(rq r' r).mpr ⟨hr',hr,s⟩⟩⟩

/-- 小字母表注入大无限基数时，原积泛型的名字商与大坍缩商在地面上同构。 -/
theorem fseq_product_extension_l {ω X Y P Q R S C T : M.Domain}
    (hw : M.IsOmega ω) (ix : ∃ x, M.mem x X) (inf : M.IsInfiniteCardinal I ω Y)
    (size : M.CardinalLessOrEqual I X Y) (ps : Fseq_space_d I ω X P) (qs : Fseq_space_d I ω Y Q)
    (rp : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (rq : ∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset q p)
    (prod : Prod_d Z P R Q S C T) (O : Cond_order_d M C T C) (L : Cond_order_d M Q S Q)
    {G : M.Domain → Prop} (g : Generic_d M C T C G) :
    ∃ F, Dmap_d Q S Q C T C F ∧ Generic_d M Q S Q (Pull_generic_d M F G) ∧
      Miso_over_d (extension_l M Z Q S Q (Pull_generic_d M F G)) (extension_l M Z C T C G)
        (Gval_d M Q S Q (Pull_generic_d M F G)) (Gval_d M C T C G) := by
  obtain_dep ⟨A,pair⟩ := ZF.exists_cartesianProduct Z I X Y
  obtain_dep ⟨x,hx⟩ := ix
  have ident := ZF.exists_inclusionInjection Z I (show M.MemberSubset Y Y from fun _ h => h)
  have small := ZF.infinite_product_l I Z hw inf size ident pair
  -- 固定一个小字母，给大字母表到积字母表的反向单射。
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let φ : BinarySchema 1 := { code := closedₛ kpair0_m .newest (.bound 2) (.bound 1) }
  have sat a b : φ.denote ρ a b ↔ KPair_d M b x a := readₛ kpair0_sat_l Z.1 ..
  have into := ZF.exists_setInjectionFromTo_of_denote Z I φ ρ (source := Y) (target := A)
    (fun a _ => ((I).total x a).imp fun b hb => (sat a b).mpr hb)
    (fun a _ _ _ p q => (I).unique ((sat a _).mp p) ((sat a _).mp q))
    (fun a b ha hb => (pair b).mpr ⟨x,hx,a,ha,(sat a b).mp hb⟩)
    (fun a b v _ _ ha hb => ((I).injective ((sat a v).mp ha) ((sat b v).mp hb)).2)
  obtain_dep ⟨f,bijection⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I into small
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,is⟩ := inf.2
  obtain_dep ⟨y,hy,_⟩ := is.1.2.2 o ho
  obtain_dep ⟨F,map⟩ := fseq_sync_dense_l Z hw pair ⟨x,hx⟩ ⟨y,hy⟩ bijection ps qs qs rp rq rq prod O
  obtain_dep ⟨b,hb⟩ := g.inhabited
  have reg := map.regular_l O
  have hit := reg.dense_hit_l Z O g hb (fun q hq => map.dense q hq.1 hq.2.1)
  exact ⟨F,map,reg_generic_l L O Z reg g hit,map.ground_l Z L O g⟩

end YesMetaZFC.Model.Forcing.Internal
