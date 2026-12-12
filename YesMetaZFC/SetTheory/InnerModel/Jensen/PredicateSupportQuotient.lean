import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportReduct
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! # 第一主码的内部名字商

用第一归约上的对角查询分离名字域，再用相等查询分离等价关系。
隶属和谓词从同一归约下降到实际类集合。取值图给出商与原 Skolem 壳的双射。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_nq_edge_d / ra_nq_edge_m (N q B Q X Y v:7 w:7) in M using k, k.1 :=
  ⟪∃ P ∈ N, ∃ O ∈ N, rd_entry0_sat_l(P,X,q) ∧ rd_entry0_sat_l(O,Y,q) ∧
    (Ra_nr_d[true] (B,Q,P,O,rowₛ[v[0],v[1],v[2],v[3],v[4],v[5],v[6]]) ∨
      Formula.satisfies_extensionalEq_iff_eq(X,Y) ∧ Ra_nr_d[true] (B,Q,P,P,rowₛ[w[0],w[1],w[2],w[3],w[4],w[5],w[6]]))⟫

/-- 有定义的名字由第一主码的对角查询分离。 -/
theorem ra_nq_domain_l (Z : M.Models ZF) (ω ρ B Q : M.Domain) (v : Fin 7 → M.Domain) :
    ∃ N, ∀ P, M.mem P N ↔ M.mem P B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      Ra_nr_d (ZF.modelsKP Z) true B Q P P v := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ν : Env M 11 := ⟨fun j => [ω,ρ,B,Q,v 0,v 1,v 2,v 3,v 4,v 5,v 6].get j,fun _ => B⟩
  let φ : UnarySchema 11 := {code := closedₛ (.conj (finite_m kpair_convention_l (.bound 1) .newest)
    (.conj (Formula.subset .newest (.bound 2)) (ra_nr_m true (.bound 3) (.bound 4) .newest .newest
      (fun j => .bound ⟨5+j.val,by omega⟩)))) }
  have read P : φ.denote ν P ↔ Finite_d I ω P ∧ M.MemberSubset P ρ ∧ Ra_nr_d k true B Q P P v := by
    simp only [φ,schema_read,Formula.satisfies_conj_iff,finite_sat_l I Z.1,Formula.satisfies_subset_iff,ra_nr_sat_l k true]
    rfl
  obtain_dep ⟨N,spec⟩ := ZF.separation_exists_d Z φ ν B
  exact ⟨N,fun P => (spec P).trans (and_congr_right fun _ => read P)⟩

theorem ra_nq_equal_l (Z : M.Models ZF) (B Q N : M.Domain) (v : Fin 7 → M.Domain) :
    ∃ E, ∀ P O, Rd_entry_d P O E ↔ M.mem P N ∧ M.mem O N ∧ Ra_nr_d (ZF.modelsKP Z) true B Q P O v := by
  let k := ZF.modelsKP Z
  let η : Env M 9 := ⟨fun j => [B,Q,v 0,v 1,v 2,v 3,v 4,v 5,v 6].get j,fun _ => B⟩
  let ψ : BinarySchema 9 := {code := closedₛ (ra_nr_m true (.bound 2) (.bound 3) (.bound 1) .newest
    (fun j => .bound ⟨4+j.val,by omega⟩))}
  have read P O : ψ.denote η P O ↔ Ra_nr_d k true B Q P O v := readₛ ra_nr_sat_l k true ..
  obtain_dep ⟨E,_,spec⟩ := ZF.exists_setRelationOn_of_denote Z (kp_pair_l k) ψ η N
  exact ⟨E,fun P O => (spec P O).trans (and_congr_right fun _ => and_congr_right fun _ => read P O)⟩

/-- 从代表元上的隶属与谓词查询构造商的实际关系图。 -/
theorem ra_nq_edges_l (Z : M.Models ZF) (N q B Q X : M.Domain) (v w : Fin 7 → M.Domain) :
    ∃ S, M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) S X ∧
      ∀ U V, Rd_entry_d U V S ↔ M.mem U X ∧ M.mem V X ∧ ∃ P, M.mem P N ∧ ∃ O,
        M.mem O N ∧ Rd_entry_d P U q ∧ Rd_entry_d O V q ∧
        (Ra_nr_d (ZF.modelsKP Z) true B Q P O v ∨ U = V ∧ Ra_nr_d (ZF.modelsKP Z) true B Q P P w) := by
  let k := ZF.modelsKP Z
  let ξ : Env M 18 := ⟨fun j => [N,q,B,Q,v 0,v 1,v 2,v 3,v 4,v 5,v 6,w 0,w 1,w 2,w 3,w 4,w 5,w 6].get j,fun _ => N⟩
  let χ : BinarySchema 18 := {code := closedₛ (ra_nq_edge_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1)
    .newest (fun l => .bound ⟨6+l.val,by omega⟩) (fun l => .bound ⟨13+l.val,by omega⟩))}
  have read U V : χ.denote ξ U V ↔ Ra_nq_edge_d k N q B Q U V v w := readₛ ra_nq_edge_sat_l k ..
  obtain_dep ⟨S,rel,spec⟩ := ZF.exists_setRelationOn_of_denote Z (kp_pair_l k) χ ξ X
  exact ⟨S,rel,fun U V => (spec U V).trans (and_congr_right fun _ => and_congr_right fun _ => read U V)⟩

structure Ra_nq_d (k : M.Models KP) (ω B Q ρ N E q X c S j H A : M.Domain)
    (v : Pr_name_atom → Fin 7 → M.Domain) : Prop where
  parameters : ∀ o l, M.mem (v o l) B
  codes : ∀ o, Ra_fq_params_d k ω (v o)
  decisions : ∀ (o : Pr_name_atom) {P O}, M.mem P B → M.mem O B → Finite_d (kp_pair_l k) ω P → Finite_d (kp_pair_l k) ω O →
    M.MemberSubset P ρ → M.MemberSubset O ρ → (Ra_nr_d k false B Q P O (v o) ↔ ¬ Ra_nr_d k true B Q P O (v o))
  names : ∀ P, M.mem P N ↔ M.mem P B ∧ Finite_d (kp_pair_l k) ω P ∧ M.MemberSubset P ρ ∧ Ra_nr_d k true B Q P P (v .eq)
  equality : ∀ P O, Rd_entry_d P O E ↔ M.mem P N ∧ M.mem O N ∧ Ra_nr_d k true B Q P O (v .eq)
  equivalence : Qt_equiv_d N E
  classes : Qt_map_d N E q X
  model : Smdl_d (kp_pair_l k) c X S
  edges : ∀ U V, Rd_entry_d U V S ↔ M.mem U X ∧ M.mem V X ∧ ∃ P, M.mem P N ∧ ∃ O,
    M.mem O N ∧ Rd_entry_d P U q ∧ Rd_entry_d O V q ∧
    (Ra_nr_d k true B Q P O (v .mem) ∨ U = V ∧ Ra_nr_d k true B Q P P (v .mark))
  values : M.IsSetBijectionFromTo (kp_pair_l k) j X H
  query : ∀ {P O U V x y}, Rd_entry_d P U q → Rd_entry_d O V q → Rd_entry_d U x j → Rd_entry_d V y j →
    ∀ o sign, Ra_nr_d k sign B Q P O (v o) ↔ Ra_fq_sign_d sign (o.read_d A x y)
  atoms : ∀ {U V x y}, Rd_entry_d U x j → Rd_entry_d V y j → (Rd_entry_d U V S ↔ M.mem x y ∨ x = y ∧ M.mem x A)

/-- 用实际第一主码构造名字商。商上的两种原子由原层壳的取值双向保持。 -/
theorem Ra_r1_d.support_quotient_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S T γ L H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) :
    ∃ v N E q X c' S' j, Ra_nq_d (ZF.modelsKP Z) ω B Q ρ N E q X c' S' j H A v ∧
      ∀ {P x}, M.mem P B → Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P → M.MemberSubset P ρ →
        ((∃ U, Rd_entry_d P U q ∧ Rd_entry_d U x j) ↔ Ra_nv_val_d (ZF.modelsKP Z) A C L p P x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have wo := (ra_order_coherence_l (ZF.models_kpi_l Z) og hL).2.1
  have range := h.hull_support_l Z hw oa hC hs hρ og hL seed hull
  have query := h.support_queries_l Z hw oa hC hs hρ og hL seed hull
  obtain_dep ⟨ve,he,ce,eq⟩ := query .eq
  obtain_dep ⟨vm,hm,cm,mem⟩ := query .mem
  obtain_dep ⟨vp,hp,cp,mark⟩ := query .mark
  let v : Pr_name_atom → Fin 7 → M.Domain := fun o => match o with
    | .eq => ve
    | .mem => vm
    | .mark => vp
  have hv o : ∀ l, M.mem (v o l) B := by cases o <;> assumption
  have codes o : Ra_fq_params_d k ω (v o) := by cases o <;> assumption
  obtain_dep ⟨N,names⟩ := ra_nq_domain_l Z ω ρ B Q ve
  obtain_dep ⟨E,equality⟩ := ra_nq_equal_l Z B Q N ve
  let Val := Ra_nv_val_d k A C L p
  have read (o : Pr_name_atom) {P O} (pb : M.mem P B) (ob : M.mem O B) (pf : Finite_d I ω P) (ofin : Finite_d I ω O)
      (pr : M.MemberSubset P ρ) (orr : M.MemberSubset O ρ) (sign : Bool) :
      Ra_nr_d k sign B Q P O (v o) ↔ Ra_fq_sign_d sign (∃ u w, Val P u ∧ Val O w ∧ o.read_d A u w) := by
    cases o
    · balance [eq]
    · balance [mem]
    · balance [mark]
  have decide (o : Pr_name_atom) {P O} (pb : M.mem P B) (ob : M.mem O B) (pf : Finite_d I ω P) (ofin : Finite_d I ω O)
      (pr : M.MemberSubset P ρ) (orr : M.MemberSubset O ρ) : Ra_nr_d k false B Q P O (v o) ↔ ¬ Ra_nr_d k true B Q P O (v o) :=
    (read o pb ob pf ofin pr orr false).trans (not_congr (read o pb ob pf ofin pr orr true)).symm
  have dom {P} (pn : M.mem P N) : ∃ x, Val P x := by
    obtain_dep ⟨pb,pf,pr,cert⟩ := (names P).mp pn
    obtain_dep ⟨x,_,vx,_,_⟩ := (eq pb pb pf pf pr pr true).mp cert
    exact ⟨x,vx⟩
  have name_mem {P x} (pb : M.mem P B) (pf : Finite_d I ω P) (pr : M.MemberSubset P ρ) (vx : Val P x) : M.mem P N :=
    (names P).mpr ⟨pb,pf,pr,(eq pb pb pf pf pr pr true).mpr ⟨x,x,vx,vx,rfl⟩⟩
  let ζ : Env M 4 := ⟨fun j => [A,C,L,p].get j,fun _ => C⟩
  let θ : BinarySchema 4 := {code := closedₛ (ra_nv_val_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)}
  have rθ P x : θ.denote ζ P x ↔ Val P x := readₛ ra_nv_val_sat_l k ..
  obtain_dep ⟨f,ff,fread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I θ ζ (source := N) (target := H)
    (fun P pn => (dom pn).imp fun x hx => (rθ P x).mpr hx)
    (fun P _ x y hx hy => ((rθ P x).mp hx).unique_l Z hw wo ((rθ P y).mp hy))
    (fun P x pn hx => by
      obtain_dep ⟨pb,pf,pr,_⟩ := (names P).mp pn
      exact (range x).mpr ⟨P,pb,pf,pr,(rθ P x).mp hx⟩)
  have value P x := (fread P x).trans (and_congr_right fun _ => rθ P x)
  have onto x (hx : M.mem x H) : ∃ P, Rd_entry_d P x f := by
    obtain_dep ⟨P,pb,pf,pr,vx⟩ := (range x).mp hx
    exact ⟨P,(value P x).mpr ⟨name_mem pb pf pr vx,vx⟩⟩
  have test {P O x y} (px : Rd_entry_d P x f) (oy : Rd_entry_d O y f) (o : Pr_name_atom) (sign : Bool) :
      Ra_nr_d k sign B Q P O (v o) ↔ Ra_fq_sign_d sign (o.read_d A x y) := by
    obtain_dep ⟨pn,vx⟩ := (value P x).mp px
    obtain_dep ⟨on,vy⟩ := (value O y).mp oy
    obtain_dep ⟨pb,pf,pr,_⟩ := (names P).mp pn
    obtain_dep ⟨ob,ofin,orr,_⟩ := (names O).mp on
    exact (read o pb ob pf ofin pr orr sign).trans (ra_fq_sign_congr_l sign ⟨fun ⟨_,_,hu,hv,law⟩ => hu.unique_l Z hw wo vx ▸ hv.unique_l Z hw wo vy ▸ law,
      fun law => ⟨x,y,vx,vy,law⟩⟩)
  have atom {P O x y} (px : Rd_entry_d P x f) (oy : Rd_entry_d O y f) (o : Pr_name_atom) :
      Ra_nr_d k true B Q P O (v o) ↔ o.read_d A x y := test px oy o true
  have kernel {P O x y} (px : Rd_entry_d P x f) (oy : Rd_entry_d O y f) : Rd_entry_d P O E ↔ x = y :=
    (equality P O).trans ((and_iff_right (ff.input_mem_of_pairMember px)).trans
      ((and_iff_right (ff.input_mem_of_pairMember oy)).trans (atom px oy .eq)))
  have eqv : Qt_equiv_d N E := by
    constructor
    · intro P pn
      obtain_dep ⟨x,_,px⟩ := ff.2.2 P pn
      exact (kernel px px).mpr rfl
    · intro P O po
      obtain_dep ⟨pn,on,_⟩ := (equality P O).mp po
      obtain_dep ⟨x,_,px⟩ := ff.2.2 P pn
      obtain_dep ⟨y,_,oy⟩ := ff.2.2 O on
      exact (kernel oy px).mpr ((kernel px oy).mp po).symm
    · intro P O U po ou
      obtain_dep ⟨pn,on,_⟩ := (equality P O).mp po
      have un := ((equality O U).mp ou).2.1
      obtain_dep ⟨x,_,px⟩ := ff.2.2 P pn
      obtain_dep ⟨y,_,oy⟩ := ff.2.2 O on
      obtain_dep ⟨z,_,uz⟩ := ff.2.2 U un
      exact (kernel px uz).mpr (((kernel px oy).mp po).trans ((kernel oy uz).mp ou))
  obtain_dep ⟨q,X,classes⟩ := qt_map_exists_l Z N E
  obtain_dep ⟨j,fj,commute,_⟩ := qt_descend_l Z classes.function (fun U hu => (classes.range U).mp hu)
    (fn0_of_function_l k ff) (fun P O U x y pu ou px oy =>
      (kernel px oy).mp ((classes.kernel_l Z.1 eqv pu ou).mp rfl))
  have one (U : M.Domain) := (fn0_function_l k fj).1.2 U
  have repr {U x} (ux : Rd_entry_d U x j) : ∃ P, Rd_entry_d P U q ∧ Rd_entry_d P x f := by
    obtain_dep ⟨P,pu⟩ := (classes.range U).mp (fj.bound_l ux).1
    obtain_dep ⟨y,_,py⟩ := ff.2.2 P (classes.function.bound_l pu).1
    exact ⟨P,pu,one U y x (commute P U y pu py) ux ▸ py⟩
  have inj {U V x} (ux : Rd_entry_d U x j) (vx : Rd_entry_d V x j) : U = V := by
    obtain_dep ⟨P,pu,px⟩ := repr ux
    obtain_dep ⟨O,ov,ox⟩ := repr vx
    exact (classes.kernel_l Z.1 eqv pu ov).mpr ((kernel px ox).mpr rfl)
  have onto' x (hx : M.mem x H) : ∃ U, M.mem U X ∧ Rd_entry_d U x j := by
    obtain_dep ⟨P,px⟩ := onto x hx
    obtain_dep ⟨U,hU,pu⟩ := classes.function.2.1 P (ff.input_mem_of_pairMember px)
    exact ⟨U,hU,commute P U x pu px⟩
  have ph := hull.1 p ((seed p).mpr (.inr rfl))
  have nonempty := (onto' p ph).imp fun _ => And.left
  obtain_dep ⟨S',rel,edges⟩ := ra_nq_edges_l Z N q B Q X vm vp
  obtain_dep ⟨c',tag⟩ := I.total X S'
  have model : Smdl_d I c' X S' := ⟨tag,nonempty,rel⟩
  have get {P U x} (pu : Rd_entry_d P U q) (ux : Rd_entry_d U x j) : Rd_entry_d P x f := by
    obtain_dep ⟨t,_,pt⟩ := ff.2.2 P (classes.function.bound_l pu).1
    exact (one U t x (commute P U t pu pt) ux) ▸ pt
  have readValue {P x} (pB : M.mem P B) (pf : Finite_d I ω P) (pr : M.MemberSubset P ρ) :
      (∃ U, Rd_entry_d P U q ∧ Rd_entry_d U x j) ↔ Val P x := by
    refine ⟨fun ⟨U,pu,ux⟩ => ((value P x).mp (get pu ux)).2,fun vx => ?_⟩
    have pn := name_mem pB pf pr vx
    obtain_dep ⟨U,_,pu⟩ := classes.function.2.1 P pn
    exact ⟨U,pu,commute P U x pu ((value P x).mpr ⟨pn,vx⟩)⟩
  refine ⟨v,N,E,q,X,c',S',j,⟨hv,codes,decide,names,equality,eqv,classes,model,edges,
    ⟨⟨fn0_function_l k fj,fun _ _ _ ux vx => inj ux vx⟩,onto'⟩,
    fun pu ov ux vy => test (get pu ux) (get ov vy),?_⟩,readValue⟩
  intro U V x y ux vy
  have same : U = V ↔ x = y := ⟨fun e => one U x y ux (e.symm ▸ vy),fun e => inj ux (e.symm ▸ vy)⟩
  refine (edges U V).trans ⟨?_,?_⟩
  · rintro ⟨_,_,P,_,O,_,pu,ov,rel⟩
    have px := get pu ux
    have oy := get ov vy
    exact rel.elim (fun h => .inl ((atom px oy .mem).mp h))
      (fun ⟨e,mark⟩ => .inr ⟨same.mp e,(atom px px .mark).mp mark⟩)
  · intro rel
    obtain_dep ⟨P,pu,px⟩ := repr ux
    obtain_dep ⟨O,ov,oy⟩ := repr vy
    exact ⟨(fj.bound_l ux).1,(fj.bound_l vy).1,P,ff.input_mem_of_pairMember px,O,ff.input_mem_of_pairMember oy,pu,ov,
      rel.elim (fun h => .inl ((atom px oy .mem).mpr h))
        (fun ⟨e,m⟩ => .inr ⟨same.mpr e,(atom px px .mark).mpr m⟩)⟩

/-- 第一主码构造的商与规范核同构，包括原生内部公式的满足关系。 -/
theorem Ra_c1_d.master_quotient_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S H Y D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H Y D j b) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ v N E q X e V f e' W g, Ra_nq_d k ω B Q ρ N E q X e V f H A v ∧
      Spred_d I e' Y D W ∧ M.IsSetBijectionFromTo I g X Y ∧ Smap_d I ω e e' X Y g := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T,γ,L,seed,og,ord,hull⟩ := core.hull
  obtain_dep ⟨v,N,E,q,X,e,V,f,quot,_⟩ := h.support_quotient_l Z hw oa hC hs hρ og ord seed hull
  obtain_dep ⟨F,iso,_,mark⟩ := core.collapse
  obtain_dep ⟨e',W,_,_,hs',_,_⟩ := core.embedding
  let ff := quot.values
  let fg := iso.bijection_l k
  obtain_dep ⟨g,fn,spec⟩ := ZF.exists_compositionFunction Z I ff.1.1 fg.1.1
  have bij : M.IsSetBijectionFromTo I g X Y := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro U V y uy vy
      obtain_dep ⟨_,x,ux,xy⟩ := (spec U y).mp uy
      obtain_dep ⟨_,x',vx',x'y⟩ := (spec V y).mp vy
      exact ff.1.2 U V x ux ((fg.1.2 x x' y xy x'y).symm ▸ vx')
    · intro y hy
      obtain_dep ⟨x,_,xy⟩ := fg.2 y hy
      obtain_dep ⟨U,uX,ux⟩ := ff.2 x (fg.1.1.input_mem_of_pairMember xy)
      exact ⟨U,uX,(spec U y).mpr ⟨uX,x,ux,xy⟩⟩
  refine ⟨v,N,E,q,X,e,V,f,e',W,g,quot,hs',bij,smap_of_iso_l I Z hw quot.model hs'.1 bij ?_⟩
  intro U V y z uy vz
  obtain_dep ⟨_,x,ux,xy⟩ := (spec U y).mp uy
  obtain_dep ⟨_,t,vt,tz⟩ := (spec V z).mp vz
  have eq : x = t ↔ y = z := ⟨fun e => fg.1.1.1.2 t y z (e ▸ xy) tz,fun e => fg.1.2 x t z (e ▸ xy) tz⟩
  have pred : M.mem x A ↔ M.mem y D := ⟨fun hx => (mark y).mpr ⟨x,hx,xy⟩,fun hy => by
    obtain_dep ⟨w,hw,wy⟩ := (mark y).mp hy
    exact fg.1.2 w x y wy xy ▸ hw⟩
  have hy := fg.1.1.output_mem_of_pairMember xy
  have hz := fg.1.1.output_mem_of_pairMember tz
  exact (quot.atoms ux vt).trans ((or_congr (iso.member x t y z xy tz) (and_congr eq pred)).trans
    (((hs'.2.2 y z).trans ((and_iff_right hy).trans (and_iff_right hz))).symm))

end YesMetaZFC.SetTheory.InnerModel
