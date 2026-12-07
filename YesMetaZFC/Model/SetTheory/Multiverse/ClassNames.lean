import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Names.SequenceForcing

/-! # 可定义类力迫的实际名字求值

地模型的传递副本在观察者中是集合。观察者对全部地名字做成员递归，得到
传递值域。每个地面支撑的局部值图本身也是名字值，由坐标配对名称产生。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v

noncomputable def Cv_supp_d (M : Structure.{u}) (P : M.Domain → Prop) (S : M.Domain) : Prop :=
  ∀ t, M.mem t S → ∀ z, M.mem z t → ∃ s p, KPair_d M z s p ∧ M.mem s S ∧ P p

theorem cv_supp_image_l {M : Structure.{u}} {N : Structure.{v}} (K : M.Models KP) (E : Extensional N)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    {P : M.Domain → Prop} {Q : N.Domain → Prop} (h : ∀ p, P p ↔ Q (e p)) (S : M.Domain) :
    Cv_supp_d M P S ↔ Cv_supp_d N Q (e S) := by
  have mem {x y} := image_member_l e inj full (a := x) (b := y)
  constructor
  · intro supp t ht z hz
    obtain ⟨t₀,ht₀,rfl⟩ := (full S t).mp ht
    obtain ⟨z₀,hz₀,rfl⟩ := (full t₀ z).mp hz
    obtain_dep ⟨s,p,pair,hs,hp⟩ := supp t₀ ht₀ z₀ hz₀
    exact ⟨e s,e p,image_kpair_l e full pair,mem.mpr hs,(h p).mp hp⟩
  · intro supp t ht z hz
    obtain_dep ⟨s,p,pair,hs,hp⟩ := supp (e t) (mem.mpr ht) (e z) (mem.mpr hz)
    obtain_dep ⟨s₀,p₀,code,rfl,rfl⟩ := image_kpair_pull_l K E e inj full pair
    exact ⟨s₀,p₀,code,mem.mp hs,(h p₀).mpr hp⟩

noncomputable def Cv_name_d {V : Mv_bg_m.{u}} (K : V.world_m) (P : V.model.Domain) (t : K.native_l.Domain) : Prop :=
  ∃ S : K.native_l.Domain, V.model.mem t.val S.val ∧ Supp_d V.model P S.val

structure Cv_model_d {V : Mv_bg_m.{u}} (K L : V.world_m) (P H F : V.model.Domain) : Prop where
  transitive : V.model.TransitiveSet L.carrier
  smem : Smem_d V.pair_l L.code L.carrier L.rel
  ground : ∀ a : K.native_l.Domain, V.model.mem a.val L.carrier
  total : ∀ t : K.native_l.Domain, Cv_name_d K P t →
    ∃ x : L.native_l.Domain, V.model.PairMember V.pair_l t.val x.val F
  unique : ∀ (t : K.native_l.Domain) x y, V.model.PairMember V.pair_l t.val x F →
    V.model.PairMember V.pair_l t.val y F → x = y
  onto : ∀ x : L.native_l.Domain, ∃ t : K.native_l.Domain, Cv_name_d K P t ∧
    V.model.PairMember V.pair_l t.val x.val F
  check : ∀ b a t : K.native_l.Domain, V.model.mem b.val H → Check_d K.native_l b a t →
    V.model.PairMember V.pair_l t.val a.val F
  value : ∀ (t : K.native_l.Domain) x, V.model.PairMember V.pair_l t.val x F → ∀ y,
    V.model.mem y x ↔ ∃ s b : K.native_l.Domain, Entry_d K.native_l s b t ∧ V.model.mem b.val H ∧
      V.model.PairMember V.pair_l s.val y F
  local_graph : ∀ S : K.native_l.Domain, Supp_d V.model P S.val → ∃ f : L.native_l.Domain,
    (∀ a x, Entry_d V.model a x f.val ↔ ∃ t : K.native_l.Domain,
      K.native_l.mem t S ∧ t.val = a ∧ V.model.PairMember V.pair_l t.val x F) ∧
    ∀ z, V.model.mem z f.val → ∃ a x, KPair_d V.model z a x

theorem cv_model_l (V : Mv_bg_m.{u}) (K : V.world_m) (Z : K.native_l.Models ZF)
    (tr : V.model.TransitiveSet K.carrier) (sm : Smem_d V.pair_l K.code K.carrier K.rel)
    {P H : V.model.Domain} (pK : V.model.MemberSubset P K.carrier)
    (hP : V.model.MemberSubset H P) (hH : ∃ b, V.model.mem b H)
    {n} (χ : UnarySchema n) (η : Env K.native_l n)
    (cond : ∀ p : K.native_l.Domain, χ.denote η p ↔ V.model.mem p.val P) :
    ∃ (L : V.world_m) (F : V.model.Domain), Cv_model_d K L P H F := by
  let J := V.pair_l
  let KP₀ := ZF.modelsKP V.zf
  let KP₁ := ZF.modelsKP Z
  let I := kp_pair_l KP₁
  let e : K.native_l.Domain → V.model.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l J sm tr
  have mem {x y} := image_member_l e ei full (a := x) (b := y)
  have edge := image_entry_iff_l e ei full (KP.exists_pair KP₁) V.zf.1
  have support (S : K.native_l.Domain) :
      Cv_supp_d K.native_l (fun b => V.model.mem b.val P) S ↔ Supp_d V.model P S.val :=
    cv_supp_image_l KP₁ V.zf.1 e ei full (Q := fun b => V.model.mem b P) (fun _ => Iff.rfl) S
  let ρ : Env V.model 2 := ⟨fun i => [K.carrier,P].get i,fun _ => P⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (.conj (.mem (.bound 1) .newest) (supp_m (.bound 3) .newest))) }
  obtain_dep ⟨A,hA⟩ := ZF.separation_exists_d V.zf ψ ρ K.carrier
  have src a (aA : V.model.mem a A) : V.model.mem a K.carrier := ((hA a).mp aA).1
  have name (t : K.native_l.Domain) : V.model.mem t.val A ↔ Cv_name_d K P t := by
    have read : ψ.denote ρ t.val ↔ ∃ S, V.model.mem S K.carrier ∧ V.model.mem t.val S ∧ Supp_d V.model P S := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff,supp_sat_l V.model V.zf.1]
      rfl
    exact (hA t.val).trans ((and_iff_right t.property).trans (read.trans
      ⟨fun ⟨S,hS,tS,hs⟩ => ⟨⟨S,hS⟩,tS,hs⟩,fun ⟨S,tS,hs⟩ => ⟨S.val,S.property,tS,hs⟩⟩))
  have from_set {B t : K.native_l.Domain} (sub : ∀ b, K.native_l.mem b B → V.model.mem b.val P)
      (nt : Name_d K.native_l B t) : V.model.mem t.val A := by
    obtain_dep ⟨S,tS,hS⟩ := nt
    exact (name t).mpr ⟨S,mem.mpr tS,(support S).mp (fun s hs z hz => by
      obtain_dep ⟨u,b,p,hu,hb⟩ := hS s hs z hz
      exact ⟨u,b,p,hu,sub b hb⟩)⟩
  obtain ⟨b₀,hb₀⟩ := hH
  let b : K.native_l.Domain := ⟨b₀,pK _ (hP _ hb₀)⟩
  obtain ⟨B₀,single⟩ := KP.exists_singleton KP₁ b
  have bB := (single b).mpr rfl
  have Bsub x (h : K.native_l.mem x B₀) : V.model.mem x.val P :=
    ((single x).mp h).symm ▸ hP _ hb₀
  have nonempty : ∃ a, V.model.mem a A := by
    obtain_dep ⟨t,_,nt,_⟩ := zf_check_l K.native_l Z bB b
    exact ⟨t.val,from_set Bsub nt⟩
  obtain_dep ⟨R,X,F,edges,ev⟩ := nv_eval_exists_l V.zf H A
  obtain_dep ⟨t,ht⟩ := nonempty
  obtain_dep ⟨x,hx,_⟩ := ev.function.2.1 t ht
  obtain_dep ⟨c,Lr,lc,lr⟩ := smdl_membership_l J V.zf ⟨x,hx⟩
  let L : V.world_m := ⟨c,X,Lr,lc⟩
  have total' (t : K.native_l.Domain) (ht : V.model.mem t.val A) :
      ∃ x : L.native_l.Domain, V.model.PairMember J t.val x.val F := by
    obtain_dep ⟨x,hx,tx⟩ := ev.function.2.1 t.val ht
    exact ⟨⟨x,hx⟩,tx⟩
  have unique (t x y : V.model.Domain) :
      V.model.PairMember J t x F → V.model.PairMember J t y F → x = y :=
    (fn0_function_l KP₀ ev.function).1.2 t x y
  have value (t : K.native_l.Domain) x (tx : V.model.PairMember J t.val x F) y :
      V.model.mem y x ↔ ∃ s a : K.native_l.Domain, Entry_d K.native_l s a t ∧ V.model.mem a.val H ∧
        V.model.PairMember J s.val y F := by
    refine ((ev.graph_l.2 _ _ tx).2.2 y).trans ⟨?_,?_⟩
    · rintro ⟨s,sA,st,sy⟩
      obtain_dep ⟨_,_,a,aH,sa⟩ := (edges.read _ _).mp st
      let s₀ : K.native_l.Domain := ⟨s,src s sA⟩
      let a₀ : K.native_l.Domain := ⟨a,pK _ (hP _ aH)⟩
      exact ⟨s₀,a₀,(edge s₀ a₀ t).mpr sa,aH,sy⟩
    · rintro ⟨s,a,sa,aH,sy⟩
      have sA := (ev.function.bound_l sy).1
      exact ⟨s.val,sA,(edges.read _ _).mpr ⟨sA,(ev.function.bound_l tx).1,a.val,aH,(edge s a t).mp sa⟩,sy⟩
  have ck_name (b a t : K.native_l.Domain) (bh : V.model.mem b.val H) (ct : Check_d K.native_l b a t) :
      V.model.mem t.val A := by
    obtain_dep ⟨B,single⟩ := KP.exists_singleton KP₁ b
    exact from_set (fun x hx => ((single x).mp hx).symm ▸ hP _ bh)
      (check_name_l K.native_l (check_range_l K.native_l Z) ((single b).mpr rfl) ct)
  -- 对地对象作观察者内部的成员归纳。规范名字图把每个前驱送到对应的子名字。
  have check (b a t : K.native_l.Domain) (bh : V.model.mem b.val H) (ct : Check_d K.native_l b a t) :
      V.model.PairMember J t.val a.val F := by
    obtain_dep ⟨t',tt'⟩ := total' t (ck_name b a t bh ct)
    obtain_dep ⟨G,graph,ag⟩ := ct
    let ρ : Env V.model 2 := ⟨fun i => [G.val,F].get i,fun _ => F⟩
    let θ : UnarySchema 2 := {code := closedₛ .forallE (.forallE (.imp
      (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 3)) (.imp
      (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))))}
    have read a : θ.denote ρ a ↔ ∀ t x, V.model.PairMember J a t G.val → V.model.PairMember J t x F → x = a := by
      simp only [θ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
        Formula.satisfies_orderedPairMem_iff J, Formula.satisfies_extensionalEq_iff_eq V.zf.1]
      rfl
    have recover a (ih : ∀ y, V.model.mem y a → θ.denote ρ y) : θ.denote ρ a := (read a).mpr (by
      intro t x ag tx
      obtain_dep ⟨a₀,t₀,ag₀,rfl,rfl⟩ := image_entry_pull_l KP₁ V.zf.1 e ei full ag
      have step := graph.2 _ _ ag₀
      apply V.zf.1.eq_of_same_members x a₀.val
      intro y
      constructor
      · intro yx
        obtain_dep ⟨s,p,sp,_,sy⟩ := (value t₀ x tx y).mp yx
        obtain_dep ⟨pair,hp,hpt⟩ := sp
        obtain_dep ⟨r,s',ra,rs,hp'⟩ := (step.2 pair).mp hpt
        obtain ⟨rfl,_⟩ := kpair_injective_l K.native_l hp hp'
        have eq := (read r.val).mp (ih r.val (mem.mpr ra)) s.val y ((edge r s G).mp rs) sy
        exact eq.symm ▸ mem.mpr ra
      · intro ya
        obtain ⟨r,ra,rfl⟩ := (full a₀ y).mp ya
        obtain_dep ⟨s,rs⟩ := step.1 r ra
        obtain_dep ⟨v,sv⟩ := total' s (ck_name b r s bh ⟨G,graph,rs⟩)
        have eq := (read r.val).mp (ih r.val (mem.mpr ra)) s.val v.val ((edge r s G).mp rs) sv
        obtain_dep ⟨pair,sp⟩ := I.total s b
        exact (value t₀ x tx r.val).mpr ⟨s,b,⟨pair,sp,(step.2 pair).mpr ⟨r,s,ra,rs,sp⟩⟩,bh,eq ▸ sv⟩)
    have ind := check_ind_l V.model V.zf θ ρ recover
    have eq := (read a.val).mp (ind a.val) t.val t'.val ((edge a t G).mp ag) tt'
    exact eq ▸ tt'
  have ground (a : K.native_l.Domain) : V.model.mem a.val L.carrier := by
    obtain_dep ⟨t,ct,_,_⟩ := zf_check_l K.native_l Z bB a
    exact (ev.function.bound_l (check b a t hb₀ ct)).2
  refine_pack ⟨L,F,ev.transitive,⟨lc,lr⟩,ground,fun t h => total' t ((name t).mpr h),
    fun t => unique t.val,?_,check,value,?_⟩
  · intro x
    obtain_dep ⟨t,ht,tx⟩ := ev.onto x.val x.property
    exact ⟨⟨t,src t ht⟩,(name ⟨t,src t ht⟩).mp ht,tx⟩
  · intro S hS
    -- 在地面中收集该支撑实际用到的条件，另纳入一个已接受条件。
    obtain ⟨Y₁,h₁⟩ := KP.exists_union KP₁ S
    obtain ⟨Y₂,h₂⟩ := KP.exists_union KP₁ Y₁
    obtain ⟨Y₃,h₃⟩ := KP.exists_union KP₁ Y₂
    obtain_dep ⟨Y,hY⟩ := KP.exists_unionOfTwo KP₁ B₀ Y₃
    obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z χ η Y
    have bD := (hD b).mpr ⟨(hY b).mpr (.inl bB),(cond b).mpr (hP _ hb₀)⟩
    have dP x (h : K.native_l.mem x D) := (cond x).mp ((hD x).mp h).2
    have ds : Supp_d K.native_l D S := by
      intro t tS q qt
      obtain_dep ⟨s,p,sp,sS,pP⟩ := (support S).mpr hS t tS q qt
      obtain_dep ⟨a,v,hs₀,vp,qv⟩ := sp
      have q₁ := (h₁ q).mpr ⟨t,tS,qt⟩
      have v₂ := (h₂ v).mpr ⟨q,q₁,(qv v).mpr (.inr rfl)⟩
      have p₃ := (h₃ p).mpr ⟨v,v₂,(vp p).mpr (.inr rfl)⟩
      exact ⟨s,p,⟨a,v,hs₀,vp,qv⟩,sS,(hD p).mpr ⟨(hY p).mpr (.inr p₃),(cond p).mpr pP⟩⟩
    let η₀ : Env K.native_l 0 := ⟨Fin.elim0,fun _ => S⟩
    have id x y : BinarySchema.identityValue.denote η₀ x y ↔ x = y :=
      Formula.denote_identityValue_iff Z.1 η₀ x y
    obtain_dep ⟨j,hj,je⟩ := ZF.exists_setFunctionFromTo_of_denote Z I BinarySchema.identityValue η₀
      (source := S) (target := S) (fun x _ => ⟨x,(id x x).mpr rfl⟩)
      (fun x _ y z hy hz => ((id x y).mp hy).symm.trans ((id x z).mp hz))
      (fun x y hx hy => (id x y).mp hy ▸ hx)
    have jrow x y : Entry_d K.native_l x y j ↔ K.native_l.mem x S ∧ x = y :=
      (je x y).trans (and_congr_right fun _ => id x y)
    have jname x y (xy : Entry_d K.native_l x y j) : Name_d K.native_l D y := by
      obtain_dep ⟨hx,eq⟩ := (jrow x y).mp xy
      exact ⟨S,eq ▸ hx,ds⟩
    -- 将恒等图的第 i 项装配成有序对名称，其值为地对象 i 与名字 i 的值。
    obtain_dep ⟨t,nt⟩ := nseq_exists_l K.native_l Z bD hj jname
    obtain_dep ⟨f,tf⟩ := total' t (from_set dP nt.1)
    have pair_val {r s v : K.native_l.Domain} {x y z : V.model.Domain}
        (hv : Npair_d K.native_l D r s v) (rx : V.model.PairMember J r.val x F)
        (sy : V.model.PairMember J s.val y F) (vz : V.model.PairMember J v.val z F) :
        Pair_d V.model z x y := by
      intro w
      refine (value v z vz w).trans ⟨?_,?_⟩
      · rintro ⟨t,p,⟨q,qp,qv⟩,_,tw⟩
        rcases (hv q).mp qv with ⟨k,_,qr | qs⟩
        · exact .inl (unique _ _ _ ((kpair_injective_l K.native_l qp qr).1 ▸ tw) rx)
        · exact .inr (unique _ _ _ ((kpair_injective_l K.native_l qp qs).1 ▸ tw) sy)
      · rintro (rfl | rfl)
        · obtain_dep ⟨q,qp⟩ := I.total r b
          exact ⟨r,b,⟨q,qp,(hv q).mpr ⟨b,bD,.inl qp⟩⟩,hb₀,rx⟩
        · obtain_dep ⟨q,qp⟩ := I.total s b
          exact ⟨s,b,⟨q,qp,(hv q).mpr ⟨b,bD,.inr qp⟩⟩,hb₀,sy⟩
    have kval {r s v : K.native_l.Domain} {x y z : V.model.Domain}
        (nr : Name_d K.native_l D r) (ns : Name_d K.native_l D s) (hv : Nkpair_d K.native_l D r s v)
        (rx : V.model.PairMember J r.val x F) (sy : V.model.PairMember J s.val y F)
        (vz : V.model.PairMember J v.val z F) : KPair_d V.model z x y := by
      obtain_dep ⟨a,c,ha,hc,hd⟩ := hv
      obtain_dep ⟨u,au⟩ := total' a (from_set dP (npair_name_l K.native_l Z nr nr ha))
      obtain_dep ⟨w,cw⟩ := total' c (from_set dP (npair_name_l K.native_l Z nr ns hc))
      exact ⟨u.val,w.val,fun q => (pair_val ha rx rx au q).trans ⟨fun h => h.elim (fun e => e) (fun e => e),Or.inl⟩,
        pair_val hc rx sy cw,pair_val hd au cw vz⟩
    have members z : V.model.mem z f.val ↔ ∃ i : K.native_l.Domain, ∃ y,
        K.native_l.mem i S ∧ V.model.PairMember J i.val y F ∧ KPair_d V.model z i.val y := by
      refine (value t f.val tf z).trans ⟨?_,?_⟩
      · rintro ⟨q,p,qp,_,qz⟩
        obtain_dep ⟨_,i,s,c,is,cc,cq⟩ := (nt.2 q p).mp qp
        obtain ⟨hi,rfl⟩ := (jrow i s).mp is
        have ni : Name_d K.native_l D i := ⟨S,hi,ds⟩
        obtain_dep ⟨y,iy⟩ := total' i (from_set dP ni)
        exact ⟨i,y.val,hi,iy,kval (check_name_l K.native_l (check_range_l K.native_l Z) bD cc)
          ni cq (check b i c hb₀ cc) iy qz⟩
      · rintro ⟨i,y,hi,iy,zy⟩
        have ni : Name_d K.native_l D i := ⟨S,hi,ds⟩
        obtain_dep ⟨c,cc,nc,_⟩ := zf_check_l K.native_l Z bD i
        obtain_dep ⟨q,cq⟩ := nkpair_l K.native_l Z D c i
        obtain_dep ⟨z',qz'⟩ := total' q (from_set dP (nkpair_name_l K.native_l Z nc ni cq))
        have zq : z'.val = z := kpair_unique_l V.model V.zf.1
          (kval nc ni cq (check b i c hb₀ cc) iy qz') zy
        exact ⟨q,b,(nt.2 q b).mpr ⟨bD,i,i,c,(jrow i i).mpr ⟨hi,rfl⟩,cc,cq⟩,hb₀,zq ▸ qz'⟩
    refine ⟨f,fun a x => ⟨?_,?_⟩,fun z hz => ?_⟩
    · rintro ⟨q,p,qp⟩
      obtain_dep ⟨i,y,hi,iy,qi⟩ := (members q).mp qp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l V.model qi p
      exact ⟨i,hi,rfl,iy⟩
    · rintro ⟨i,hi,rfl,iy⟩
      obtain_dep ⟨q,qp⟩ := J.total i.val x
      exact ⟨q,qp,(members q).mpr ⟨i,x,hi,iy,qp⟩⟩
    · obtain_dep ⟨i,y,_,_,hp⟩ := (members z).mp hz
      exact ⟨i.val,y,hp⟩

end YesMetaZFC.SetTheory.Multiverse
