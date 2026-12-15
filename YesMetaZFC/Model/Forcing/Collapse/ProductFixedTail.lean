import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison
import YesMetaZFC.Tactic.Witness.Let

/-! # 固定有限前缀的原样截头及尾块坍缩 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP Z))

private theoremₛ mem_ne_self_l {M : Structure.{u}} (hZF : M.Models ZF) {D p : M.Domain}
    (hmem : M.mem p D) : p ≠ D :=
  fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ hmem)

theoremₛ Fp_prefix_d.fixed_tail_l {ω A n l C R P T W}
    (short : Fp_prefix_d Z ω A n C R) (long : Fp_prefix_d Z ω A l P T)
    (hw : M.IsOmega ω) (hl : M.mem l ω) (fa : M.IsSetFunctionFromTo I A ω W)
    (nl : M.MemberSubset n l) :
    ∃ b d D U J V F, M.mem b C ∧ (∀ q, M.mem q C → Entry_d M q b R) ∧
      Ft_order_d Z n b P D U ∧ M.mem d D ∧ (∀ q, M.mem q D → Entry_d M q d U) ∧
      Prod_d Z C R D U J V ∧ Cond_order_d M J V J ∧
      Dmap_d J V J P T P F ∧
      (∀ v p, Entry_d M v p F ↔ M.mem v J ∧ ∃ q t, KPair_d M v q t ∧ Ft_join_d n q t p) := by
  obtain_dep ⟨d,dP,top⟩ := long.top_l Z hw hl fa
  obtain_dep ⟨b,bd,fb⟩ := ((long.conditions d).mp dP).restrict_l Z nl
  have bC := (short.conditions b).mpr fb
  have topC q (hq : M.mem q C) : Entry_d M q b R := by
    obtain_dep ⟨p,fp,cut,_,_⟩ := ((long.conditions d).mp dP).splice_l Z ((short.conditions q).mp hq) nl
    have pd := ((long.order p d).mp (top p ((long.conditions p).mpr fp))).2.2
    refine (short.order q b).mpr ⟨hq,bC,fun i x ix => ?_⟩
    have ix' := (bd.2 i x).mp ix
    obtain_dep ⟨y,iy,xy⟩ := pd i x ix'.2
    exact ⟨y,(cut.2 i y).mpr ⟨ix'.1,iy⟩,xy⟩
  obtain_dep ⟨D,U,tail⟩ := ft_order_l Z n b P
  have dD := (tail.conditions d).mpr ⟨dP,bd⟩
  have topD q (hq : M.mem q D) : Entry_d M q d U :=
    (tail.order q d).mpr ⟨hq,dD,((long.order q d).mp (top q ((tail.conditions q).mp hq).1)).2.2⟩
  obtain_dep ⟨J,V,prod,OJ⟩ := product_order_l Z (short.order_l Z) (tail.order_l Z)
  have join q (hq : M.mem q C) t (ht : M.mem t D) : ∃ p, M.mem p P ∧ Ft_join_d n q t p := by
    obtain_dep ⟨tP,cut⟩ := (tail.conditions t).mp ht
    obtain_dep ⟨p,fp,data⟩ := ((long.conditions t).mp tP).join_l Z ((short.conditions q).mp hq) fb.domain cut
    exact ⟨p,(long.conditions p).mpr fp,data⟩
  letₛ (point) F := ⟪v ∈ J ↦ p ∈ P | ∃ q t, KPair_d(v, q, t) ∧ Ft_join_d(n, q, t, p)⟫ using I with fn, graph
  case value =>
    intro v hv
    obtain_dep ⟨q,hq,t,ht,pair⟩ := (prod.pair v).mp hv
    obtain_dep ⟨p, hp'', jp⟩ := join q hq t ht
    refine ⟨p, hp'', ⟨q,t,pair,jp⟩, ?_⟩
    intro p' ⟨q',t',qt',jp'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair qt'
    exact jp.unique_l Z.1 jp'
  have ordered {v v' p p'} (vp : Entry_d M v p F) (vp' : Entry_d M v' p' F) :
      Entry_d M p p' T ↔ Entry_d M v v' V := by
    obtain_dep ⟨hv,q,t,qt,jp⟩ := (graph _ _).mp vp
    obtain_dep ⟨hv',q',t',qt',jp'⟩ := (graph _ _).mp vp'
    obtain_dep ⟨hq,ht⟩ := prod.components_l Z hv qt
    obtain_dep ⟨hq',ht'⟩ := prod.components_l Z hv' qt'
    have le := jp.order_l Z jp' ((short.conditions q).mp hq).domain ((short.conditions q').mp hq').domain
      ((tail.conditions t).mp ht).2 ((tail.conditions t').mp ht').2
    apply (long.order p p').trans
    apply Iff.trans (and_iff_right (fn.output_mem_of_pairMember vp))
    apply Iff.trans (and_iff_right (fn.output_mem_of_pairMember vp'))
    apply le.trans
    exact (and_congr ((short.order q q').trans ⟨fun h => h.2.2,fun h => ⟨hq,hq',h⟩⟩).symm
      ((tail.order t t').trans ⟨fun h => h.2.2,fun h => ⟨ht,ht',h⟩⟩).symm).trans
        (prod.pair_order_l Z hv hv' qt qt').symm
  have onto p (hp : M.mem p P) : ∃ v, Entry_d M v p F := by
    obtain_dep ⟨q,t,fq,_,ft,cut,data⟩ := ((long.conditions p).mp hp).tail_split_l Z fb nl
    have hq := (short.conditions q).mpr fq
    have ht := (tail.conditions t).mpr ⟨(long.conditions t).mpr ft,cut⟩
    obtain_dep ⟨v,pair⟩ := I.total q t
    exact ⟨v,(graph v p).mpr ⟨(prod.pair v).mpr ⟨q,hq,t,ht,pair⟩,q,t,pair,data⟩⟩
  exact_pack ⟨b,d,D,U,J,V,F,bC,topC,tail,dD,topD,prod,OJ,
    dmap_of_order_l (long.order_l Z) (fun v hv _ => (fn.2.2 v hv).imp fun _ h => h.2)
      (fun v p vp => ⟨⟨fn.input_mem_of_pairMember vp,mem_ne_self_l Z (fn.input_mem_of_pairMember vp)⟩,
        fn.output_mem_of_pairMember vp,mem_ne_self_l Z (fn.output_mem_of_pairMember vp)⟩) fn.1.2
      (fun _ _ _ _ => ordered)
      (fun p hp _ => by obtain_dep ⟨v,vp⟩ := onto p hp; exact ⟨v,p,vp,(long.order_l Z).refl p hp⟩),
    graph⟩

/-- 固定前 n 行仍允许在末行执行原满射的输入和输出加强。 -/
theoremₛ Ft_order_d.last_certificate_l {ω A n l k P T b D U κ}
    (long) (tail : Ft_order_d Z n b P D U)
    (hw) (hn : M.mem k ω) (hl) (succ : M.SuccessorOf l k)
    (fa : M.IsSetFunction I A) (letter : Entry_d M k κ A) (inh : ∃ x, M.mem x κ)
    (kn : ¬ M.mem k n) (nl)
    (fb : Fp_at_d I ω A n b) :
    Csurj_d Z D U D k ω κ := by
  have source := long.last_certificate_l Z hw hn hl succ fa letter inh
  have size {p} (hp : M.mem p D) := ((tail.conditions p).mp hp).1
  have patch {p q} (hp : M.mem p D) (qp : Below_d M P T P q p) :
      ∃ r, Below_d M D U D r p ∧ ∀ s, Entry_d M k s q → Entry_d M k s r := by
    obtain_dep ⟨r,fr,cut,_,read⟩ := ((long.conditions q).mp qp.1).splice_l Z fb nl
    have rD := (tail.conditions r).mpr ⟨(long.conditions r).mpr fr,cut⟩
    have rp : Fp_le_d I r p := by
      intro i a ia
      by_cases hi : M.mem i n
      · have ib := (((tail.conditions p).mp hp).2.2 i a).mpr ⟨hi,ia⟩
        exact ⟨a,(read i a).mpr (Or.inl ib),fun _ h => h⟩
      · obtain_dep ⟨s,is,as⟩ := ((long.order q p).mp qp.2.2).2.2 i a ia
        exact ⟨s,(read i s).mpr (Or.inr ⟨hi,is⟩),as⟩
    exact ⟨r,⟨rD,mem_ne_self_l Z rD,(tail.order r p).mpr ⟨rD,hp,rp⟩⟩,
      fun s is => (read k s).mpr (Or.inr ⟨kn,is⟩)⟩
  have lift {p} (hp : M.mem p D) {Q : M.Domain → M.Domain → Prop}
      (src : ∃ q, Below_d M P T P q p ∧ ∃ s y, Entry_d M k s q ∧ Q y s) :
      ∃ r, Below_d M D U D r p ∧ ∃ s y, Entry_d M k s r ∧ Q y s := by
    obtain_dep ⟨q,qp,s,y,qs,hy⟩ := src; obtain_dep ⟨r,rp,read⟩ := patch hp qp
    exact ⟨r,rp,s,y,read s qs,hy⟩
  refine_pack ⟨fun p hp => source.blocks p (size hp),fun p hp => source.rows p (size hp),
    fun p hp s ps => source.function p (size hp) s ps,
    (fun p q pq => let ⟨hp,hq,le⟩ := (tail.order p q).mp pq; source.order p q ((long.order p q).mpr ⟨size hp,size hq,le⟩)),
    fun x hx p hp _ => lift (Q := fun y s => Entry_d M x y s) hp (source.input x hx p (size hp) (mem_ne_self_l Z (size hp))),
    fun y hy p hp _ => lift (Q := fun x s => Entry_d M x y s) hp (source.output y hy p (size hp) (mem_ne_self_l Z (size hp)))⟩

variable {N : Structure.{v}}

/-- 末坐标证书只量化旧条件、旧坐标和旧序关系，沿成员满包含保留。 -/
theoremₛ Csurj_d.image_l (zN : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {B R z i X Y} (c : Csurj_d Z B R z i X Y) :
    Csurj_d zN (e B) (e R) (e z) (e i) (e X) (e Y) := by
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) zN.1
  have member {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry {x y : N.Domain} {f : M.Domain} (h : Entry_d N x y (e f)) :
      ∃ a b, Entry_d M a b f ∧ e a = x ∧ e b = y := by
    obtain_dep ⟨p,px,hp⟩ := h
    obtain ⟨v,hv,rfl⟩ := (ef f p).mp hp
    balance via [image_kpair_pull_l (ZF.modelsKP Z) zN.1 e ei ef px]
  have below {p q : M.Domain} (h : Below_d M B R z p q) : Below_d N (e B) (e R) (e z) (e p) (e q) :=
    ⟨member.mpr h.1,fun eq => h.2.1 (ei eq),(ee _ _ _).mp h.2.2⟩
  refine_pack ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨p,hpB,rfl⟩ := (ef B p).mp hp
    have ff := c.blocks p hpB
    exact ⟨fun q hq => by
      obtain ⟨v,hv,rfl⟩ := (ef p q).mp hq
      obtain_dep ⟨x,y,pair⟩ := ff.1 v hv
      exact ⟨e x,e y,image_kpair_l e ef pair⟩,
      fun a b c ab ac => by
        obtain_dep ⟨x,y,hxy,rfl,rfl⟩ := entry ab
        obtain_dep ⟨x',z,hxz,eq,rfl⟩ := entry ac
        cases ei eq
        exact congrArg e (ff.2 x y z hxy hxz)⟩
  · intro p hp
    obtain ⟨p,hpB,rfl⟩ := (ef B p).mp hp
    obtain_dep ⟨s,ps⟩ := c.rows p hpB
    exact ⟨e s,(ee _ _ _).mp ps⟩
  · intro p hp s ps
    obtain ⟨p,hpB,rfl⟩ := (ef B p).mp hp
    obtain_dep ⟨a,b,ab,eq,rfl⟩ := entry ps
    cases ei eq
    exact image_pfn_l (hN := zN.1) (pairN := KP.exists_pair (ZF.modelsKP zN)) e ei ef (c.function p hpB b ab)
  · intro p q pq s t ps qt
    obtain_dep ⟨x,y,xy,rfl,rfl⟩ := entry pq
    obtain_dep ⟨i₀,s,xs,ei₀,rfl⟩ := entry ps
    obtain_dep ⟨i₁,t,yt,ei₁,rfl⟩ := entry qt
    cases ei ei₀; cases ei ei₁
    balance [Iff.mpr, image_subset_iff_l, c.order]
  · intro x hx p hp ne
    obtain ⟨x,xX,rfl⟩ := (ef X x).mp hx; obtain ⟨p,pB,rfl⟩ := (ef B p).mp hp
    obtain_dep ⟨q,qp,s,y,qs,xy⟩ := c.input x xX p pB (fun eq => ne (congrArg e eq))
    exact_pack ⟨e q,below qp,e s,e y,(ee _ _ _).mp qs,(ee _ _ _).mp xy⟩
  · intro y hy p hp ne
    obtain ⟨y,yY,rfl⟩ := (ef Y y).mp hy; obtain ⟨p,pB,rfl⟩ := (ef B p).mp hp
    obtain_dep ⟨q,qp,s,x,qs,xy⟩ := c.output y yY p pB (fun eq => ne (congrArg e eq))
    exact_pack ⟨e q,below qp,e s,e x,(ee _ _ _).mp qs,(ee _ _ _).mp xy⟩

end YesMetaZFC.Model.Forcing.Internal

