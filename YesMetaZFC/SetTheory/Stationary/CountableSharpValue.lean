import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Extension.Isomorphism
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 同一个实际泛型在任意满成员背景中的规范名字取值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

section
variable (k : Bool)

private set_predicate cs_atom_d / cs_atom_m (B R b p s t) in M using k :=
  ⟪if k then eq_force_sat_l(B, R, b, p, s, t) else mem_force_sat_l(B, R, b, p, s, t)⟫

end

variable (k : Bool) in
private set_predicate Cs_row_d / cs_row_m (B R b s t D) in M :=
  ⟪∀ p, p ∈ D ↔ (p ∈ B ∧ cs_atom_sat_l[k] (B, R, b, p, s, t))⟫

private theorem cs_atom_table_l (z : M.Models ZF) (k : Bool) (B R b S : M.Domain) :
    ∃ J D T, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) J S S ∧ Fn0_d J D T ∧
      ∀ a d, Rd_entry_d a d T → ∀ s t, KPair_d M a s t → ∀ p,
        M.mem p d ↔ M.mem p B ∧ cs_atom_d k B R b p s t := by
  let I := kp_pair_l (ZF.modelsKP z)
  let σ : Env M 3 := ⟨fun i => [B,R,b].get i,fun _ => B⟩
  obtain_dep ⟨J,prod⟩ := ZF.exists_cartesianProduct z I S S
  obtain_dep ⟨D,pow⟩ := ZF.exists_powerSet z B
  have read {n} (ρ : Env M n) (B R b p s t : Term n) : Formula.satisfies ρ (cs_atom_m k B R b p s t) ↔
      cs_atom_d k (B.eval ρ) (R.eval ρ) (b.eval ρ) (p.eval ρ) (s.eval ρ) (t.eval ρ) := by
    cases k <;> simp only [cs_atom_m,cs_atom_d,Bool.false_eq_true,ite_false,ite_true,eq_force_sat_l M z.1,mem_force_sat_l M z.1]
  let φ : BinarySchema 3 := { code := closedₛ .existsE (.existsE (.conj
    (kpair0_m (.bound 3) (.bound 1) .newest)
    (cs_row_m k (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest (.bound 2)))) }
  have sat a d : φ.denote σ a d ↔ ∃ s t, KPair_d M a s t ∧
      ∀ p, M.mem p d ↔ M.mem p B ∧ cs_atom_d k B R b p s t := by
    simp only [φ,schema_eval,cs_row_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      kpair0_sat_l z.1,read,Definitional.Term.eval_weaken]; rfl
  obtain_dep ⟨T,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ σ (source := J) (target := D) (by
    intro a ha
    obtain_dep ⟨s,_,t,_,st⟩ := (prod a).mp ha
    let ψ : UnarySchema 5 := { code := closedₛ cs_atom_m k (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4) (.bound 5) }
    let ρ : Env M 5 := ⟨fun i => [B,R,b,s,t].get i,fun _ => B⟩
    obtain_dep ⟨d,sep⟩ := ZF.separation_exists_d z ψ ρ B
    exact ⟨d,(sat a d).mpr ⟨s,t,st,fun p => (sep p).trans (and_congr_right fun _ => readₛ read ..)⟩⟩) (by
      intro a _ d u hd hu
      obtain_dep ⟨s,t,st,hs⟩ := (sat a d).mp hd
      obtain_dep ⟨s',t',st',ht⟩ := (sat a u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M st' st
      exact z.1.eq_of_same_members d u fun p => (hs p).trans (ht p).symm) (by
        intro a d _ h
        obtain_dep ⟨_,_,_,read⟩ := (sat a d).mp h
        exact (pow d).mpr fun p hp => ((read p).mp hp).1)
  refine_pack ⟨J,D,T,prod,fn0_of_function_l (ZF.modelsKP z) fn,?_⟩
  intro a d ad s t st
  obtain_dep ⟨s',t',st',read⟩ := (sat a d).mp ((law a d).mp ad).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M st' st
  exact read

private theorem cs_accepted_atoms_l (z : M.Models ZF) (zE : E.Models ZF)
    {B R b S : M.Domain} (O : Cond_order_d M B R b) {G : M.Domain → Prop} (gen : Generic_d M B R b G)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H : E.Domain} (hits : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x) (k : Bool) :
    ∃ V, (∀ x y, Rd_entry_d x y V → E.mem x (e S) ∧ E.mem y (e S)) ∧
      ∀ {s t : M.Domain} {x y : (extension_l M z B R b G).Domain}, M.mem s S → M.mem t S →
        Qval_d M B R b G s x → Qval_d M B R b G t y →
          (Rd_entry_d (e s) (e t) V ↔ if k then x = y else (extension_l M z B R b G).mem x y) := by
  obtain_dep ⟨J,D,T,prod,fn,read⟩ := cs_atom_table_l z k B R b S
  obtain_dep ⟨V,_,law⟩ := fe_selected_relation_l zE (e S) H (e T)
  have eM {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  refine ⟨V,fun x y v => ⟨((law x y).mp v).1,((law x y).mp v).2.1⟩,?_⟩
  intro s t x y hs ht sx ty
  have eq : Fe_selected_d H (e T) (e s) (e t) ↔ ∃ p, G p ∧ cs_atom_d k B R b p s t := by
    constructor
    · rintro ⟨a,d,p,code,ad,hp,pd⟩
      obtain_dep ⟨a,d,ad₀,rfl,rfl⟩ := (image_entries_l e ef (fn0_function_l (ZF.modelsKP z) fn).1.1 a d).mp ad
      obtain ⟨p,pg,rfl⟩ := (hits p).mp hp
      have code₀ := (image_kpair_iff_l (ZF.modelsKP z) zE.1 e ei ef).mpr code
      exact ⟨p,pg,((read a d ad₀ s t code₀ p).mp (eM.mp pd)).2⟩
    · rintro ⟨p,pg,pp⟩
      obtain_dep ⟨a,pair⟩ := (kp_pair_l (ZF.modelsKP z)).total s t
      obtain_dep ⟨d,_,ad⟩ := fn.2.1 a ((prod a).mpr ⟨s,hs,t,ht,pair⟩)
      exact_pack ⟨e a,e d,e p,image_kpair_l e ef pair,(ent _ _ _).mp ad,(hits _).mpr ⟨p,pg,rfl⟩,
        eM.mpr ((read a d ad s t pair p).mpr ⟨(gen.proper p pg).1,pp⟩)⟩
  rw [law,and_iff_right (eM.mpr hs),and_iff_right (eM.mpr ht),eq]
  cases k
  · exact qval_mem_forcing_l O z gen sx ty
  · exact qval_eq_l O z gen sx ty

/-- 每个地面名字支撑相对于同一个 H 具有实际传递取值图。 -/
private theorem cs_present_l (z : M.Models ZF) (zE : E.Models ZF)
    {B R b S : M.Domain} (O : Cond_order_d M B R b) {G : M.Domain → Prop} (g : Generic_d M B R b G)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H : E.Domain} (hits : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x) (supp : Supp_d M B S) :
    let N := extension_l M z B R b G
    ∃ Y F, Fn0_d (e S) Y F ∧
      (∀ {s t : M.Domain} {x y : N.Domain} {a d : E.Domain},
        Qval_d M B R b G s x → Qval_d M B R b G t y → Rd_entry_d (e s) a F → Rd_entry_d (e t) d F →
        (a = d ↔ x = y) ∧ (E.mem a d ↔ N.mem x y)) ∧
      ∀ {R : E.Domain}, Nv_edges_d H (e S) R → Wc_graph_d (e S) R F := by
  let N := extension_l M z B R b G
  let I := kp_pair_l (ZF.modelsKP zE)
  have em {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  have val (s : M.Domain) (hs : M.mem s S) : ∃ x, Qval_d M B R b G s x := name_value_l ⟨S,hs,supp⟩
  obtain_dep ⟨A,aq,eq⟩ := cs_accepted_atoms_l z zE (S := S) O g e ei ef hits true
  obtain_dep ⟨D,_,md⟩ := cs_accepted_atoms_l z zE (S := S) O g e ei ef hits false
  have generate {x : E.Domain} (hx : E.mem x (e S)) : ∃ s, M.mem s S ∧ e s = x ∧ ∃ y, Qval_d M B R b G s y := by
    obtain ⟨s,hs,rfl⟩ := (ef S x).mp hx
    exact ⟨s,hs,rfl,val s hs⟩
  have equiv : Qt_equiv_d (e S) A := by
    constructor
    · intro a ha
      obtain_dep ⟨s,hs,rfl,x,sx⟩ := generate ha
      exact (eq hs hs sx sx).mpr rfl
    · intro a b ab
      obtain_dep ⟨s,hs,rfl,x,sx⟩ := generate (aq a b ab).1
      obtain_dep ⟨t,ht,rfl,y,ty⟩ := generate (aq (e s) b ab).2
      exact (eq ht hs ty sx).mpr ((eq hs ht sx ty).mp ab).symm
    · intro a b c ab bc
      obtain_dep ⟨s,hs,rfl,x,sx⟩ := generate (aq a b ab).1
      obtain_dep ⟨t,ht,rfl,y,ty⟩ := generate (aq (e s) b ab).2
      obtain_dep ⟨u,hu,rfl,w,uw⟩ := generate (aq (e t) c bc).2
      exact (eq hs hu sx uw).mpr (((eq hs ht sx ty).mp ab).trans ((eq ht hu ty uw).mp bc))
  obtain_dep ⟨q,C,qt⟩ := qt_map_exists_l zE (e S) A
  obtain_dep ⟨L,_,law⟩ := fe_quotient_relation_l zE q C D
  have ker {s t x y a d} (sx : Qval_d M B R b G s x) (ty : Qval_d M B R b G t y)
      (sa : Rd_entry_d (e s) a q) (td : Rd_entry_d (e t) d q) : a = d ↔ x = y :=
    (qt.kernel_l zE.1 equiv sa td).trans
      (eq (em.mp (qt.function.bound_l sa).1) (em.mp (qt.function.bound_l td).1) sx ty)
  have rel {s t x y a d} (sx : Qval_d M B R b G s x) (ty : Qval_d M B R b G t y)
      (sa : Rd_entry_d (e s) a q) (td : Rd_entry_d (e t) d q) : Rd_entry_d a d L ↔ N.mem x y := by
    rw [law,and_iff_right (qt.function.bound_l sa).2,and_iff_right (qt.function.bound_l td).2]
    constructor
    · rintro ⟨c,f,ca,fd,cf⟩
      obtain_dep ⟨u,hu,rfl,w,uw⟩ := generate (qt.function.bound_l ca).1
      obtain_dep ⟨v,hv,rfl,w',vw⟩ := generate (qt.function.bound_l fd).1
      exact ((ker uw sx ca sa).mp rfl) ▸ ((ker vw ty fd td).mp rfl) ▸ (md hu hv uw vw).mp cf
    · intro h
      exact ⟨e s,e t,sa,td,(md (em.mp (qt.function.bound_l sa).1) (em.mp (qt.function.bound_l td).1) sx ty).mpr h⟩
  have representative {a} (ha : E.mem a C) : ∃ s, M.mem s S ∧ Rd_entry_d (e s) a q ∧ ∃ x, Qval_d M B R b G s x := by
    obtain_dep ⟨v,va⟩ := (qt.range a).mp ha
    obtain_dep ⟨s,hs,rfl,x,sx⟩ := generate (qt.function.bound_l va).1
    exact ⟨s,hs,va,x,sx⟩
  have wf : Wf_rel_d C L := by
    intro U sub hU
    let φ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
    let ρ : Env E 2 := ⟨fun i => [U,q].get i,fun _ => U⟩
    have sat t : φ.denote ρ t ↔ ∃ c, E.mem c U ∧ Rd_entry_d t c q := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l zE.1]; rfl
    obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d zE φ ρ (e S)
    have read t := (sep t).trans (and_congr_right fun _ => sat t)
    obtain_dep ⟨a,ha⟩ := hU
    obtain_dep ⟨t,ht,ta,_⟩ := representative (sub a ha)
    obtain_dep ⟨v,hv,min⟩ := entry_min_l zE ⟨e t,(read _).mpr ⟨em.mpr ht,a,ha,ta⟩⟩
    obtain_dep ⟨vS,c,hc,vc⟩ := (read v).mp hv
    obtain_dep ⟨t,ht,rfl,x,tx⟩ := generate vS
    refine ⟨c,hc,fun a ha ac => ?_⟩
    obtain_dep ⟨s,hs,sa,y,sy⟩ := representative (sub a ha)
    obtain_dep ⟨u,p,up,_,uy⟩ := (qval_mem_l O z g tx).mp ((rel sy tx sa vc).mp ac)
    have hu := (supp_entry_l M supp ht up).1
    obtain_dep ⟨d,_,ud⟩ := qt.function.2.1 (e u) (em.mpr hu)
    have same := (ker uy sy ud sa).mpr rfl
    exact min (e u) (e p) ((ent _ _ _).mp up) ((read _).mpr ⟨em.mpr hu,a,ha,same ▸ ud⟩)
  have ext : Wc_ext_d C L := by
    intro a aC d dC same
    obtain_dep ⟨s,hs,sa,x,sx⟩ := representative aC
    obtain_dep ⟨t,ht,td,y,ty⟩ := representative dC
    apply (ker sx ty sa td).mpr
    apply (extension_ext_l O z g).eq_of_same_members
    have sub {s t x y a d} (hs : M.mem s S) (sx : Qval_d M B R b G s x) (ty : Qval_d M B R b G t y)
        (sa : Rd_entry_d (e s) a q) (td : Rd_entry_d (e t) d q)
        (same : ∀ c, E.mem c C → (Rd_entry_d c a L ↔ Rd_entry_d c d L)) : N.MemberSubset x y := by
      intro w wx
      obtain_dep ⟨u,p,up,_,uw⟩ := (qval_mem_l O z g sx).mp wx
      have hu := (supp_entry_l M supp hs up).1
      obtain_dep ⟨c,cC,uc⟩ := qt.function.2.1 (e u) (em.mpr hu)
      exact (rel uw ty uc td).mp ((same c cC).mp ((rel uw sx uc sa).mpr wx))
    exact fun w => ⟨sub hs sx ty sa td same w,sub ht ty sx td sa (fun c hc => (same c hc).symm) w⟩
  obtain_dep ⟨Y,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP zE) (ZF.separates_l zE) wf ext
  obtain_dep ⟨F,comp⟩ := cp0_exists_l (ZF.modelsKP zE) qt.function iso.function
  have on {s y} (sy : Rd_entry_d (e s) y F) : ∃ c, Rd_entry_d (e s) c q ∧ Rd_entry_d c y f := by
    obtain_dep ⟨c,_,sc⟩ := qt.function.2.1 (e s) (comp.1.bound_l sy).1
    exact ⟨c,sc,(comp.value_l qt.function iso.function sc).mp sy⟩
  have out {s t x y a d} (sx : Qval_d M B R b G s x) (ty : Qval_d M B R b G t y)
      (sa : Rd_entry_d (e s) a F) (td : Rd_entry_d (e t) d F) : (a = d ↔ x = y) ∧ (E.mem a d ↔ N.mem x y) := by
    obtain_dep ⟨c,sc,ca⟩ := on sa
    obtain_dep ⟨b,tb,bd⟩ := on td
    have ⟨cC,aY⟩ := iso.function.bound_l ca
    have ⟨bC,dY⟩ := iso.function.bound_l bd
    exact ⟨(show a = d ↔ c = b from ⟨fun eq => iso.injective c cC b bC d dY (eq ▸ ca) bd,
      fun eq => (fn0_function_l (ZF.modelsKP zE) iso.function).1.2 b a d (eq ▸ ca) bd⟩).trans (ker sx ty sc tb),
      (iso.member c cC b bC a aY d dY ca bd).symm.trans (rel sx ty sc tb)⟩
  refine ⟨Y,F,comp.1,out,?_⟩
  intro R₀ edges
  refine ⟨fun p hp => (comp.1.1 p hp).elim fun a h => h.2.elim fun b h => ⟨a,b,h.2⟩,?_⟩
  intro a x ax
  have aS := (comp.1.bound_l ax).1
  obtain_dep ⟨t,ht,rfl,y,ty⟩ := generate aS
  refine ⟨aS,fun b hb _ => (comp.1.2.1 b hb).imp (fun y h => h.2),fun v => ⟨?_,?_⟩⟩
  · intro vx
    have vY := iso.transitive x ((comp.1.bound_l ax).2) v vx
    obtain_dep ⟨d,hd,dv⟩ := iso.onto v vY
    obtain_dep ⟨s,hs,sd,w,sw⟩ := representative hd
    have sv := (comp.value_l qt.function iso.function sd).mpr dv
    obtain_dep ⟨u,p,up,pg,uw⟩ := (qval_mem_l O z g ty).mp ((out sw ty sv ax).2.mp vx)
    have hu := (supp_entry_l M supp ht up).1
    obtain_dep ⟨q,_,uq⟩ := comp.1.2.1 (e u) (em.mpr hu)
    have same := (out uw sw uq sv).1.mpr rfl
    exact ⟨e u,em.mpr hu,(edges.read _ _).mpr ⟨em.mpr hu,aS,e p,(hits _).mpr ⟨p,pg,rfl⟩,(ent _ _ _).mp up⟩,same ▸ uq⟩
  · rintro ⟨u,uS,ut,uv⟩
    obtain_dep ⟨s,hs,rfl,w,sw⟩ := generate uS
    obtain_dep ⟨_,_,p,hp,edge⟩ := (edges.read _ _).mp ut
    obtain ⟨q,gq,rfl⟩ := (hits _).mp hp
    exact (out sw ty uv ax).2.mpr ((qval_mem_l O z g ty).mpr ⟨s,q,(ent _ _ _).mpr edge,gq,sw⟩)

private theorem cs_graph_restrict_l (z : M.Models ZF) (zE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {B S T : M.Domain} {G : M.Domain → Prop} {H R U F : E.Domain}
    (hits : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x) (supp : Supp_d M B S) (sub : M.MemberSubset S T)
    (rs : Nv_edges_d H (e S) R) (rt : Nv_edges_d H (e T) U) (big : Wc_graph_d (e T) U F) :
    ∃ F₀, Wc_graph_d (e S) R F₀ ∧ ∀ a x, Rd_entry_d a x F₀ ↔ E.mem a (e S) ∧ Rd_entry_d a x F := by
  let I := kp_pair_l (ZF.modelsKP zE)
  have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  have subs : E.MemberSubset (e S) (e T) := fun x hx => by
    obtain ⟨a,ha,rfl⟩ := (ef S x).mp hx
    exact em.mpr (sub a ha)
  have edge {a b} (bS : E.mem b (e S)) : Rd_entry_d a b R ↔ Rd_entry_d a b U := by
    constructor
    · intro ab
      obtain_dep ⟨aS,bS,h,hh,hentry⟩ := (rs.read a b).mp ab
      exact (rt.read a b).mpr ⟨subs a aS,subs b bS,h,hh,hentry⟩
    · intro ab
      obtain_dep ⟨aT,bT,p,ph,ap⟩ := (rt.read a b).mp ab
      obtain ⟨s,_,rfl⟩ := (ef T a).mp aT
      obtain ⟨t,tS,rfl⟩ := (ef S b).mp bS
      obtain ⟨p,_,rfl⟩ := (hits p).mp ph
      have src := (supp_entry_l M supp tS ((ent s p t).mpr ap)).1
      exact (rs.read _ _).mpr ⟨em.mpr src,em.mpr tS,e p,ph,ap⟩
  obtain_dep ⟨J,jr,law⟩ := ZF.exists_restriction zE I F (e S)
  refine ⟨J,⟨jr,?_⟩,law⟩
  intro a x ax
  obtain_dep ⟨aS,ax⟩ := (law a x).mp ax
  have step := (big.2 a x ax).2
  refine ⟨aS,fun b bS ba => (step.1 b (subs b bS) ((edge aS).mp ba)).imp fun y by₀ => (law b y).mpr ⟨bS,by₀⟩,?_⟩
  intro y
  apply (step.2 y).trans
  constructor
  · rintro ⟨b,bT,ba,by₀⟩
    have rs₀ := (edge aS).mpr ba
    have bS := ((rs.read b a).mp rs₀).1
    exact ⟨b,bS,rs₀,(law b y).mpr ⟨bS,by₀⟩⟩
  · rintro ⟨b,bS,ba,by₀⟩
    exact ⟨b,subs b bS,(edge aS).mp ba,((law b y).mp by₀).2⟩

/-- 实际 H 将原名字商满成员地呈示在背景模型中。
    每次只取包含所需名字的地面支撑，在该支撑上做内部坍塌。 -/
theorem cs_generic_image_l (z : M.Models ZF) (zE : E.Models ZF)
    {B R b : M.Domain} (O : Cond_order_d M B R b) {G : M.Domain → Prop} (g : Generic_d M B R b G)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H : E.Domain} (hits : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x) :
    let N := extension_l M z B R b G
    ∃ j : N.Domain → E.Domain, Function.Injective j ∧
      (∀ a x, E.mem x (j a) ↔ ∃ v, N.mem v a ∧ j v = x) ∧
      ∀ (k : M.Domain → N.Domain), (∀ a, Gval_d M B R b G a (k a)) → ∀ a,
        Acc M.mem a → j (k a) = e a := by
  let N := extension_l M z B R b G
  have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  let value (x : N.Domain) (y : E.Domain) := ∃ (S t : M.Domain) (R₀ F : E.Domain), Supp_d M B S ∧ M.mem t S ∧
    Qval_d M B R b G t x ∧ Nv_edges_d H (e S) R₀ ∧ Wc_graph_d (e S) R₀ F ∧ Rd_entry_d (e t) y F
  have some x : ∃ y, value x y := by
    obtain_dep ⟨t,⟨S,tS,supp⟩,tx⟩ := value_name_l x
    obtain_dep ⟨R,Y,F,edges,rec⟩ := nv_eval_exists_l zE H (e S)
    obtain_dep ⟨y,_,ty⟩ := rec.function.2.1 (e t) (em.mpr tS)
    exact_pack ⟨y,S,t,R,F,supp,tS,tx,edges,rec.graph_l,ty⟩
  have read {S T : M.Domain} {t : M.Domain} {R U f F x y : E.Domain}
      (small : Supp_d M B S) (sub : M.MemberSubset S T)
      (rs : Nv_edges_d H (e S) R) (rt : Nv_edges_d H (e T) U)
      (sf : Wc_graph_d (e S) R f) (tf : Wc_graph_d (e T) U F)
      (tx : Rd_entry_d (e t) x f) (ty : Rd_entry_d (e t) y F) : x = y := by
    obtain_dep ⟨q,qg,law⟩ := cs_graph_restrict_l z zE e ei ef hits small sub rs rt tf
    have wf : Wf_rel_d (e S) R := by
      intro A _ hA
      obtain_dep ⟨t,ht,min⟩ := entry_min_l zE hA
      exact ⟨t,ht,fun u hu ut => by
        obtain_dep ⟨_,_,p,_,up⟩ := (rs.read u t).mp ut
        exact min u p up hu⟩
    exact wc_value_unique_l zE.1 (ZF.separates_l zE) wf ⟨f,sf,tx⟩ ⟨q,qg,(law _ _).mpr ⟨(sf.2 _ _ tx).1,ty⟩⟩
  have merge {S T : M.Domain} (hs : Supp_d M B S) (ht : Supp_d M B T) :
      ∃ U, Supp_d M B U ∧ M.MemberSubset S U ∧ M.MemberSubset T U := by
    obtain_dep ⟨p,pair⟩ := KP.exists_pair (ZF.modelsKP z) S T
    obtain_dep ⟨U,union⟩ := KP.exists_union (ZF.modelsKP z) p
    have sU : M.MemberSubset S U := fun a ha => (union a).mpr ⟨S,(pair S).mpr (Or.inl rfl),ha⟩
    have tU : M.MemberSubset T U := fun a ha => (union a).mpr ⟨T,(pair T).mpr (Or.inr rfl),ha⟩
    refine ⟨U,?_,sU,tU⟩
    intro a ha b hb
    obtain_dep ⟨w,hw,aw⟩ := (union a).mp ha
    rcases (pair w).mp hw with rfl | rfl
    · obtain_dep ⟨x,p,pair,hs,hp⟩ := hs a aw b hb
      exact ⟨x,p,pair,sU _ hs,hp⟩
    · obtain_dep ⟨x,p,pair,ht,hp⟩ := ht a aw b hb
      exact ⟨x,p,pair,tU _ ht,hp⟩
  have compare {a b : N.Domain} {x y : E.Domain} (ax : value a x) (by₀ : value b y) :
      (x = y ↔ a = b) ∧ (E.mem x y ↔ N.mem a b) := by
    obtain_dep ⟨S,s,R,f,hs,sS,sa,rs,sf,sx⟩ := ax
    obtain_dep ⟨T,t,U,g',ht,tT,tb,rt,tf,ty⟩ := by₀
    obtain_dep ⟨V,hV,sV,tV⟩ := merge hs ht
    obtain_dep ⟨R',_,_,edges,_⟩ := nv_eval_exists_l zE H (e V)
    obtain_dep ⟨_,F,fn,law,graph⟩ := cs_present_l z zE O g e ei ef hits hV
    obtain_dep ⟨u,_,su⟩ := fn.2.1 (e s) (em.mpr (sV s sS))
    obtain_dep ⟨v,_,tv⟩ := fn.2.1 (e t) (em.mpr (tV t tT))
    have xu := read hs sV rs edges sf (graph edges) sx su
    have yv := read ht tV rt edges tf (graph edges) ty tv
    exact xu.symm ▸ yv.symm ▸ law sa tb su tv
  obtain_dep ⟨j,hj⟩ := Classical.axiomOfChoice some
  have ji : Function.Injective j := fun {a b} eq => ((compare (hj a) (hj b)).1).mp eq
  have jf (a : N.Domain) x : E.mem x (j a) ↔ ∃ v, N.mem v a ∧ j v = x := by
    constructor
    · intro hx
      obtain_dep ⟨S,t,R₀,F,supp,ht,ta,edges,graph,val⟩ := hj a
      obtain_dep ⟨s,sS,st,sx⟩ := ((graph.2 _ _ val).2.2 x).mp hx
      obtain ⟨u,hu,rfl⟩ := (ef S s).mp sS
      obtain_dep ⟨_,_,p,hp,up⟩ := (edges.read _ _).mp st
      obtain ⟨q,gq,rfl⟩ := (hits p).mp hp
      obtain_dep ⟨v,uv⟩ := name_value_l (R := R) (z := b) (U := G) ⟨S,hu,supp⟩
      have ux : value v x := ⟨S,u,R₀,F,supp,hu,uv,edges,graph,sx⟩
      exact ⟨v,(qval_mem_l O z g ta).mpr ⟨u,q,(image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1 _ _ _).mpr up,gq,uv⟩,
        (compare (hj v) ux).1.mpr rfl⟩
    · rintro ⟨v,va,rfl⟩
      exact (compare (hj v) (hj a)).2.mpr va
  refine ⟨j,ji,jf,?_⟩
  intro k kg a acc
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨k',ck,kf,_⟩ := check_map_l O z g hp
  have eq : k' = k := funext fun a => (gval_check_map_l O z g hp k' ck a (k a)).mp (kg a)
  subst k'
  induction acc with
  | intro a _ ih =>
    apply zE.1.eq_of_same_members
    intro x
    rw [jf]
    constructor
    · rintro ⟨v,va,rfl⟩
      obtain ⟨b,ba,rfl⟩ := (kf a v).mp va
      exact (ih b ba).symm ▸ em.mpr ba
    · intro hx
      obtain ⟨b,ba,rfl⟩ := (ef a x).mp hx
      exact ⟨k b,(kf a (k b)).mpr ⟨b,ba,rfl⟩,ih b ba⟩

end YesMetaZFC.SetTheory.Stationary
