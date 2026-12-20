import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRaw

/-! # 在背景模型内构造变支撑代表的外延商

用代表的全部前驱作商点。相等表命中恰好等价于前驱集相等，
故商上的隶属可直接从任一代表读取。这里不需要良基性或代表选择函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {Ξ ω R η L a X Y N r D E c T S F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X Ξ r

variable (e : Extensional M) in
set_predicate Dj_gap_code_d / dj_gap_code_m (η X Ξ r p) in M using e :=
  ⟪∃ f ∈ Ξ, ∃ s, kpair0_sat_l(p,f,s) ∧ ∃ v ∈ η, ∃ δ, rd_entry0_sat_l(v,δ,r) ∧
    s ∈ δ ∧ Fn0_d(v,X,f)⟫

variable (e : Extensional M) in
set_predicate Dj_gap_edge_d / dj_gap_edge_m (r p q) in M using e :=
  ⟪∃ f s g t H K, kpair0_sat_l(p,f,s) ∧ kpair0_sat_l(q,g,t) ∧
    rd_entry0_sat_l(H,K,r) ∧ rd_entry0_sat_l(s,t,K) ∧
    ∀ i j, rd_entry0_sat_l(i,j,H) →
      ∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,g) ∧ x ∈ y⟫

structure Dj_gap_raw_d (η X Ξ r D E : M.Domain) : Prop where
  domain : ∀ p, M.mem p D ↔ ∃ x : Rep, KPair_d M p x.fn x.pt
  edge : ∀ ⦃p q⦄, Rd_entry_d p q E ↔ M.mem p D ∧ M.mem q D ∧ Dj_gap_edge_d r p q

theoremₛ Dj_gap_raw_d.test_l {x y : Rep} {p q}
    (h : Dj_gap_raw_d η X Ξ r D E) (px : KPair_d M p x.fn x.pt) (qy : KPair_d M q y.fn y.pt) :
    Rd_entry_d p q E ↔ x.test y M.mem := by
  rw [h.edge]
  constructor
  · rintro ⟨_,_,_,_,_,_,H,K,tag,tag',rest⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px tag
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qy tag'
    exact ⟨H,K,rest⟩
  · rintro ⟨H,K,rest⟩
    exact ⟨(h.domain p).mpr ⟨x,px⟩,(h.domain q).mpr ⟨y,qy⟩,x.fn,x.pt,y.fn,y.pt,H,K,px,qy,rest⟩

/-- F 是从代表对到商点的图，(T,S) 是编码结构 c 的载体和隶属关系。 -/
structure Dj_gap_quot_d (l : M.Models KP) (η X Ξ r c T S F : M.Domain) : Prop where
  model : Smdl_d (kp_pair_l l) c T S
  total : ∀ x : Rep, ∃ b, M.mem b T ∧ Dj_realize_d F x.fn x.pt b
  onto : ∀ b, M.mem b T → ∃ x : Rep, Dj_realize_d F x.fn x.pt b
  equal : ∀ {x y : Rep} {b d}, Dj_realize_d F x.fn x.pt b → Dj_realize_d F y.fn y.pt d →
    (b = d ↔ x.test y Eq)
  member : ∀ {x y : Rep} {b d}, Dj_realize_d F x.fn x.pt b → Dj_realize_d F y.fn y.pt d →
    (Rd_entry_d b d S ↔ x.test y M.mem)

include Z in
/-- 只给出映射图就能收集全部代表。早期壳的限制图无需满足完整提升条件。 -/
theoremₛ dj_gap_raw_l (η X Ξ r : M.Domain) : ∃ D E, Dj_gap_raw_d η X Ξ r D E := by
  obtainₛ A,ua := ⟪⋃ r⟫
  obtainₛ B,ub := ⟪⋃ A⟫
  obtainₛ U,un := ⟪⋃ B⟫
  obtainₛ V,prod := ⟪Ξ ×ₖ U⟫
  obtainₛ D,cut := ⟪p ∈ V | Dj_gap_code_d(η,X,Ξ,r,p)⟫
  obtainₛ E,_rel,edge := ⟪p,q ∈ D | Dj_gap_edge_d(r,p,q)⟫ using I
  refine ⟨D,E,fun p => (cut p).trans ⟨?_,?_⟩,fun _ _ => edge _ _⟩
  · rintro ⟨_,f,fx,s,tag,v,ve,δ,vd,sd,fn⟩
    exact ⟨⟨v,δ,f,s,ve,vd,sd,fx,fn⟩,tag⟩
  · rintro ⟨x,tag⟩
    obtain_dep ⟨q,hq,qr⟩ := x.move
    obtain_dep ⟨z,zq,dz⟩ := (kpair_union_l M hq x.image).mpr (.inr rfl)
    have db := (ub _).mpr ⟨z,(ua _).mpr ⟨q,qr,zq⟩,dz⟩
    have st := (un x.pt).mpr ⟨x.image,db,x.index⟩
    exact ⟨(prod p).mpr ⟨x.fn,x.member,x.pt,st,tag⟩,x.fn,x.member,x.pt,tag,
      x.dom,x.low,x.image,x.move,x.index,x.graph⟩

namespace Dj_family_d
variable (m : Dj_family_d k R η L a X N r Ξ)
include m

/-- 常值代表可取任意非空低界。 -/
theoremₛ constant_l {v δ b} (ve : M.mem v η) (mv : Rd_entry_d v δ r)
    (ne : ∃ s, M.mem s δ) (bx : M.mem b X) :
    ∃ x : Rep, x.dom = v ∧ Rs_const_d x.dom b x.fn := by
  obtain_dep ⟨s,sd⟩ := ne
  have vx := m.inside v ve
  obtain_dep ⟨f,fx,fn,read⟩ := source_constant_l k (ja_value_closed_l K m.ordinal m.level).1 vx bx
  exact ⟨⟨v,δ,f,s,ve,mv,sd,m.admit ve fx fn,fn⟩,rfl,fun i iv => (read i b).mpr ⟨iv,rfl⟩⟩

theoremₛ quotient_l (h : Dj_gap_raw_d η X Ξ r D E) :
    ∃ c T S F, Dj_gap_quot_d k η X Ξ r c T S F ∧ (Wf_rel_d T S ↔ Wf_rel_d D E) := by
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ (point) F,fn,row := ⟪p ∈ D ↦ B ∈ P | ∀ q, q ∈ B ↔ q ∈ D ∧ rd_entry0_sat_l(q,p,E)⟫ using I
  case value =>
    intro p _
    obtainₛ B,read := ⟪q ∈ D | rd_entry0_sat_l(q,p,E)⟫
    exact ⟨B,(pow B).mpr (fun q qb => ((read q).mp qb).1),read,
      fun C hc => Z.1.eq_of_same_members B C fun q => (read q).trans (hc q).symm⟩
  obtainₛ T,ran := ⟪ranₛ(F)⟫ via Z, fn
  obtainₛ S,rel,edge := ⟪b,d ∈ T | ∃ p ∈ d, rd_entry0_sat_l(p,b,F)⟫ using I
  have total (x : Rep) : ∃ b, M.mem b T ∧ Dj_realize_d F x.fn x.pt b := by
    obtain_dep ⟨p,px⟩ := I.total x.fn x.pt
    obtain_dep ⟨b,_,pb⟩ := fn.2.2 p ((h.domain p).mpr ⟨x,px⟩)
    exact ⟨b,(ran b).mpr ⟨p,pb⟩,p,px,pb⟩
  have onto b (bt : M.mem b T) : ∃ x : Rep, Dj_realize_d F x.fn x.pt b := by
    obtain_dep ⟨p,pb⟩ := (ran b).mp bt
    obtain_dep ⟨x,px⟩ := (h.domain p).mp (fn.input_mem_of_pairMember pb)
    exact ⟨x,p,px,pb⟩
  have pred {x : Rep} {b} (xb : Dj_realize_d F x.fn x.pt b) q :
      M.mem q b ↔ ∃ y : Rep, KPair_d M q y.fn y.pt ∧ y.test x M.mem := by
    obtain_dep ⟨p,px,pb⟩ := xb
    refine (((row p b).mp pb).2 q).trans ⟨?_,?_⟩
    · rintro ⟨qd,qp⟩
      obtain_dep ⟨y,qy⟩ := (h.domain q).mp qd
      exact ⟨y,qy,(h.test_l qy px).mp qp⟩
    · rintro ⟨y,qy,test⟩
      exact ⟨(h.domain q).mpr ⟨y,qy⟩,(h.test_l qy px).mpr test⟩
  have eq {x y : Rep} {b d} (xb : Dj_realize_d F x.fn x.pt b) (yd : Dj_realize_d F y.fn y.pt d) :
      b = d ↔ x.test y Eq := by
    constructor
    · rintro rfl
      obtain_dep ⟨p,px,pb⟩ := xb
      obtain_dep ⟨q,qy,qb⟩ := yd
      apply (m.ext_iff_l Z x y).mpr
      intro z
      obtain_dep ⟨s,sz⟩ := I.total z.fn z.pt
      have sd := (h.domain s).mpr ⟨z,sz⟩
      have check t (tb : Rd_entry_d t b F) := (((row t b).mp tb).2 s).trans (and_iff_right sd)
      exact (h.test_l sz px).symm.trans ((check p pb).symm.trans ((check q qb).trans (h.test_l sz qy)))
    · intro xy
      exact Z.1.eq_of_same_members b d fun p => (pred xb p).trans
        ((exists_congr fun z => and_congr_right fun _ => (m.subst_l Z xy z).1).trans (pred yd p).symm)
  obtain_dep ⟨v,ve⟩ := m.limit.2.1
  obtain_dep ⟨u,ue,lu,_⟩ := m.raise ve
  obtain_dep ⟨δ,G,w⟩ := m.window ue lu
  obtain_dep ⟨x,_,_⟩ := m.constant_l Z ue w.move w.ne (m.inside u ue)
  obtain_dep ⟨b,bt,_⟩ := total x
  obtain_dep ⟨c,tag⟩ := I.total T S
  have mem {x y : Rep} {b d} (xb : Dj_realize_d F x.fn x.pt b) (yd : Dj_realize_d F y.fn y.pt d) :
      Rd_entry_d b d S ↔ x.test y M.mem := by
    have bt : M.mem b T := xb.elim fun p hp => (ran b).mpr ⟨p,hp.2⟩
    have dt : M.mem d T := yd.elim fun p hp => (ran d).mpr ⟨p,hp.2⟩
    refine (edge b d).trans ⟨?_,?_⟩
    · rintro ⟨_,_,p,pd,pb⟩
      obtain_dep ⟨z,pz,zy⟩ := (pred yd p).mp pd
      have zx := (eq (x := z) ⟨p,pz,pb⟩ xb).mp rfl
      exact (m.subst_l Z zx y).2.mp zy
    · intro xy
      obtain_dep ⟨p,px,pb⟩ := xb
      exact ⟨bt,dt,p,(pred yd p).mpr ⟨x,px,xy⟩,pb⟩
  refine ⟨c,T,S,F,⟨⟨tag,⟨b,bt⟩,rel⟩,total,onto,@eq,@mem⟩,?_⟩
  have ft := (fn0_of_function_l k fn).retarget_l (C := T) fun p y py => (ran y).mpr ⟨p,py⟩
  apply wf_quotient_l Z ft (fun y => (ran y).mp)
  intro p q u v pu qv
  obtain_dep ⟨x,px⟩ := (h.domain p).mp (ft.bound_l pu).1
  obtain_dep ⟨y,qy⟩ := (h.domain q).mp (ft.bound_l qv).1
  exact (mem (x := x) (y := y) ⟨p,px,pu⟩ ⟨q,qy,qv⟩).trans (h.test_l px qy).symm

end Dj_family_d
end YesMetaZFC.SetTheory.InnerModel
