import YesMetaZFC.Model.SetTheory.Multiverse.ClassDefinition
import YesMetaZFC.Model.SetTheory.Multiverse.Forcing
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 把地集合压到 ω 上的可定义类力迫

条件是定义域有界于 ω 的部分函数，取值可为任意地对象。序为反向包含。
稠密性保证每个地对象被命中，同时任意两个已接受条件在重合的坐标上一致。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal
universe u

section Syntax
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (E : Extensional M)

set_predicate Mv_collapse_cond_d / mv_collapse_cond_m (p) in M using I,E :=
  ⟪Formula.satisfies_isFunction_iff(p) ∧ ∃ w n, Formula.satisfies_isOmega_iff(w) ∧ n ∈ w ∧
    ∀ i x, Formula.satisfies_orderedPairMem_iff(i,x,p) → i ∈ n⟫

set_predicate Mv_collapse_le_d / mv_collapse_le_m (p q) in M using I,E :=
  ⟪mv_collapse_cond_sat_l(p) ∧ mv_collapse_cond_sat_l(q) ∧ q ⊆ p⟫

private set_predicate Mv_collapse_hit_d / mv_collapse_hit_m (p a) in M using I,E :=
  ⟪mv_collapse_cond_sat_l(p) ∧ ∃ i, Formula.satisfies_orderedPairMem_iff(i,a,p)⟫
end Syntax

section Native
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

theorem mv_collapse_bound_l {p w : M.Domain} (hw : M.IsOmega w) :
    Mv_collapse_cond_d I p ↔ M.IsSetFunction I p ∧
      ∃ n, M.mem n w ∧ ∀ i x, M.PairMember I i x p → M.mem i n := by
  refine ⟨fun ⟨f,v,n,hv,hn,b⟩ => ?_,fun ⟨f,n,hn,b⟩ => ⟨f,w,n,hw,hn,b⟩⟩
  have eq := K.1.eq_of_same_members v w (fun x => ⟨hv.2 w hw.1 x,hw.2 v hv.1 x⟩)
  exact ⟨f,n,eq ▸ hn,b⟩

theorem mv_collapse_empty_l {b w : M.Domain} (hw : M.IsOmega w) (hb : ∀ t, ¬ M.mem t b) : Mv_collapse_cond_d I b := by
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  exact (mv_collapse_bound_l K hw).mpr ⟨⟨fun t h => (hb t h).elim,
    fun _ _ _ ⟨t,_,h⟩ _ => (hb t h).elim⟩,n,hn,fun _ _ ⟨t,_,h⟩ => (hb t h).elim⟩

theorem mv_collapse_cell_l {w i a t p : M.Domain} (hw : M.IsOmega w) (hi : M.mem i w)
    (ht : (I).Codes t i a) (hp : M.IsSingletonOf p t) :
    Mv_collapse_cond_d I p ∧ ∀ j x, M.PairMember I j x p ↔ j = i ∧ x = a := by
  have row j x : M.PairMember I j x p ↔ j = i ∧ x = a := by
    constructor
    · rintro ⟨c,hc,cp⟩
      exact (I).injective (((hp c).mp cp) ▸ hc) ht
    · rintro ⟨rfl,rfl⟩
      exact ⟨t,ht,(hp t).mpr rfl⟩
  obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
  refine ⟨(mv_collapse_bound_l K hw).mpr ⟨⟨?_,?_⟩,n,hn,?_⟩,row⟩
  · intro c hc
    exact ⟨i,a,((hp c).mp hc).symm ▸ ht⟩
  · exact fun j x y jx jy => ((row j x).mp jx).2.trans ((row j y).mp jy).2.symm
  · exact fun j x h => ((row j x).mp h).1.symm ▸ s.predecessor_mem

private theorem mv_collapse_extend_l {p w : M.Domain} (hw : M.IsOmega w) (hp : Mv_collapse_cond_d I p) (a : M.Domain) :
    ∃ q, Mv_collapse_cond_d I q ∧ M.MemberSubset p q ∧ ∃ i, M.PairMember I i a q := by
  obtain_dep ⟨h,n,hn,bound⟩ := (mv_collapse_bound_l K hw).mp hp
  obtain_dep ⟨t,ht⟩ := (I).total n a
  obtain_dep ⟨c,hc⟩ := KP.exists_singleton K t
  obtain_dep ⟨f,cell⟩ := mv_collapse_cell_l K hw hn ht hc
  obtain_dep ⟨q,hq⟩ := KP.exists_unionOfTwo K p c
  obtain_dep ⟨s,ns,hs⟩ := hw.1.2 n hn
  have row i x : M.PairMember I i x q ↔ M.PairMember I i x p ∨ M.PairMember I i x c := by
    constructor
    · rintro ⟨v,hv,vq⟩
      exact ((hq v).mp vq).imp (fun vp => ⟨v,hv,vp⟩) (fun vc => ⟨v,hv,vc⟩)
    · rintro (⟨v,hv,vp⟩ | ⟨v,hv,vc⟩)
      · exact ⟨v,hv,(hq v).mpr (.inl vp)⟩
      · exact ⟨v,hv,(hq v).mpr (.inr vc)⟩
  refine ⟨q,(mv_collapse_bound_l K hw).mpr ⟨⟨?_,?_⟩,s,hs,?_⟩,
    fun t ht => (hq t).mpr (.inl ht),n,(row n a).mpr (.inr ((cell n a).mpr ⟨rfl,rfl⟩))⟩
  · intro z hz
    exact ((hq z).mp hz).elim (h.1 z) (f.1.1 z)
  · intro i x y ix iy
    rcases (row i x).mp ix with ix | ix <;> rcases (row i y).mp iy with iy | iy
    · exact h.2 i x y ix iy
    · exact (KP.mem_irrefl_d K n (((cell i y).mp iy).1 ▸ bound i x ix)).elim
    · exact (KP.mem_irrefl_d K n (((cell i x).mp ix).1 ▸ bound i y iy)).elim
    · exact f.1.2 i x y ix iy
  · intro i x ix
    rcases (row i x).mp ix with ip | ic
    · exact (ns i).mpr (.inl (bound i x ip))
    · exact ((cell i x).mp ic).1.symm ▸ ns.predecessor_mem
end Native

section Coded
variable (B : Mv_bg_m.{u}) (M : B.world_m) (Z : M.native_l.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem mv_collapse_poset_l {w : M.native_l.Domain} (hw : M.native_l.IsOmega w) :
    ∃ P : Mv_poset_m M B.omega,
      (∀ p : M.native_l.Domain, B.model.mem p.val P.carrier ↔ Mv_collapse_cond_d I p) ∧
      (∀ p q : M.native_l.Domain, B.model.PairMember B.pair_l p.val q.val P.order ↔ Mv_collapse_le_d I p q) := by
  let φ : Formula 1 2 := mv_collapse_cond_m (𝒞 := kpair_convention_l) (.bound 0)
  let ψ : Formula 1 3 := mv_collapse_le_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
  obtain_dep ⟨A,hA,ar⟩ := mv_define_l B M w φ (mv_collapse_cond_m_freeClosed _ rfl)
  obtain_dep ⟨R,hR,rr⟩ := mv_define_rel_l B M w ψ (mv_collapse_le_m_freeClosed _ _ rfl rfl)
  have cond (p : M.native_l.Domain) : B.model.mem p.val A ↔ Mv_collapse_cond_d I p :=
    (ar p).trans (mv_collapse_cond_sat_l I Z.1 _ (.bound 0))
  have ord (p q : M.native_l.Domain) : B.model.PairMember B.pair_l p.val q.val R ↔ Mv_collapse_le_d I p q :=
    (rr p q).trans (mv_collapse_le_sat_l I Z.1 _ (.bound 0) (.bound 1))
  have inM p (hp : B.model.mem p A) : B.model.mem p M.carrier :=
    let ⟨_,_,_,_,h⟩ := hA
    ((h p).mp hp).1
  have bounds p q (h : B.model.PairMember B.pair_l p q R) :
      B.model.mem p A ∧ B.model.mem q A := by
    obtain_dep ⟨_,_,_,_,_,hr⟩ := hR
    obtain_dep ⟨hp,hq,_⟩ := (hr p q).mp h
    have h' := (ord ⟨p,hp⟩ ⟨q,hq⟩).mp h
    exact ⟨(cond ⟨p,hp⟩).mpr h'.1,(cond ⟨q,hq⟩).mpr h'.2.1⟩
  obtain_dep ⟨b,hb⟩ := KP.exists_empty K
  have bc := mv_collapse_empty_l K hw hb
  refine ⟨⟨A,R,hA,hR,⟨b.val,(cond b).mpr bc⟩,bounds,?_,?_⟩,cond,ord⟩
  · intro p hp
    let x : M.native_l.Domain := ⟨p,inM p hp⟩
    have h := (cond x).mp hp
    exact (ord x x).mpr ⟨h,h,fun _ t => t⟩
  · intro p q r pq qr
    let x : M.native_l.Domain := ⟨p,inM p (bounds p q pq).1⟩
    let y : M.native_l.Domain := ⟨q,inM q (bounds p q pq).2⟩
    let z : M.native_l.Domain := ⟨r,inM r (bounds q r qr).2⟩
    have h := (ord x y).mp pq
    have g := (ord y z).mp qr
    exact (ord x z).mpr ⟨h.1,g.2.1,fun t ht => h.2.2 t (g.2.2 t ht)⟩

variable {B M Z}

/-- 泛型的单值性与命中性直接由实际类稠密性推出。 -/
theorem mv_collapse_generic_l {w : M.native_l.Domain} (hw : M.native_l.IsOmega w)
    (P : Mv_poset_m M B.omega) (cond : ∀ p : M.native_l.Domain, B.model.mem p.val P.carrier ↔ Mv_collapse_cond_d I p)
    (ord : ∀ p q : M.native_l.Domain, B.model.PairMember B.pair_l p.val q.val P.order ↔ Mv_collapse_le_d I p q)
    {G : B.model.Domain} (g : P.generic_d G) :
    (∀ b : M.native_l.Domain, (∀ t, ¬ M.native_l.mem t b) → B.model.mem b.val G) ∧
    (∀ a : M.native_l.Domain, ∃ i t p : M.native_l.Domain, M.native_l.mem i w ∧
      (I).Codes t i a ∧ M.native_l.IsSingletonOf p t ∧ B.model.mem p.val G) ∧
    ∀ i a b p q : M.native_l.Domain, B.model.mem p.val G → B.model.mem q.val G →
      M.native_l.PairMember I i a p → M.native_l.PairMember I i b q → a = b := by
  have inM p (hp : B.model.mem p P.carrier) : B.model.mem p M.carrier :=
    let ⟨_,_,_,_,read⟩ := P.conditions
    ((read p).mp hp).1
  have fromG (p : M.native_l.Domain) (hp : B.model.mem p.val G) := (cond p).mp (g.1 p.val hp)
  have lift {p q : M.native_l.Domain} (hp : B.model.mem p.val G) (hq : Mv_collapse_cond_d I q)
      (sub : M.native_l.MemberSubset q p) : B.model.mem q.val G :=
    g.2.2.1 p.val q.val hp ((ord p q).mpr ⟨fromG p hp,hq,sub⟩)
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain_dep ⟨p,hp⟩ := g.2.1
    exact lift (p := ⟨p,inM p (g.1 p hp)⟩) hp (mv_collapse_empty_l K hw hb) (fun t ht => (hb t ht).elim)
  · intro a
    let φ : Formula 1 2 := mv_collapse_hit_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
    obtain_dep ⟨D,hD,dr⟩ := mv_define_l B M a φ (mv_collapse_hit_m_freeClosed _ _ rfl rfl)
    have read (p : M.native_l.Domain) : B.model.mem p.val D ↔ Mv_collapse_hit_d I p a :=
      (dr p).trans (mv_collapse_hit_sat_l I Z.1 _ (.bound 0) (.bound 1))
    have sub p (hp : B.model.mem p D) : B.model.mem p P.carrier := by
      obtain_dep ⟨_,_,_,_,code⟩ := hD
      let q : M.native_l.Domain := ⟨p,((code p).mp hp).1⟩
      exact (cond q).mpr ((read q).mp hp).1
    have dense p (hp : B.model.mem p P.carrier) :
        ∃ q, B.model.mem q D ∧ B.model.PairMember B.pair_l q p P.order := by
      let r : M.native_l.Domain := ⟨p,inM p hp⟩
      have h := (cond r).mp hp
      obtain_dep ⟨q,hq,rq,hit⟩ := mv_collapse_extend_l K hw h a
      exact ⟨q.val,(read q).mpr ⟨hq,hit⟩,(ord q r).mpr ⟨hq,h,rq⟩⟩
    obtain_dep ⟨p,hp,hpd⟩ := g.2.2.2.2 D hD sub dense
    let r : M.native_l.Domain := ⟨p,inM p (g.1 p hp)⟩
    obtain_dep ⟨h,i,t,ht,tp⟩ := (read r).mp hpd
    obtain_dep ⟨n,nw,le⟩ := ((mv_collapse_bound_l K hw).mp h).2
    have iw := hw.transitive K n nw i (le i a ⟨t,ht,tp⟩)
    obtain_dep ⟨c,hc⟩ := KP.exists_singleton K t
    have cc := (mv_collapse_cell_l K hw iw ht hc).1
    exact_pack ⟨i,t,c,iw,ht,hc,lift (p := r) hp cc (fun t ht => ((hc t).mp ht).symm ▸ tp)⟩
  · intro i a b p q hp hq ip iq
    obtain_dep ⟨r,hr,rp,rq⟩ := g.2.2.2.1 p.val q.val hp hq
    let s : M.native_l.Domain := ⟨r,inM r (g.1 r hr)⟩
    have rcond := fromG s hr
    obtain_dep ⟨u,iu,up⟩ := ip
    obtain_dep ⟨v,iv,vq⟩ := iq
    exact rcond.1.2 i a b ⟨u,iu,((ord s p).mp rp).2.2 u up⟩
      ⟨v,iv,((ord s q).mp rq).2.2 v vq⟩
end Coded

end YesMetaZFC.SetTheory.Multiverse
