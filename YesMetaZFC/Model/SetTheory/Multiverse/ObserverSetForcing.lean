import YesMetaZFC.Model.SetTheory.Multiverse.ObserverForcingSyntax
import YesMetaZFC.Model.SetTheory.Multiverse.Embedding
import YesMetaZFC.Model.Forcing.TwoStep.Basic

section _merged_0_ObserverWorldSyntax
/-! # 世界族与内部观察的一阶公式 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal Surface
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate_rule mv_pairmem := Formula.satisfies_orderedPairMem_iff

set_predicate Mv_iso_formula_d / mv_iso_m (X R Y T j) in H using I, E :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(j, X, Y) ∧
    ∀ x y a b, mv_pairmem(x, a, j) → mv_pairmem(y, b, j) →
      (mv_pairmem(x, y, R) ↔ mv_pairmem(a, b, T))⟫

set_predicate Mv_family_formula_d / mv_family_m (p c) in H using I, E :=
  ⟪∃ X R, smdl_sat_l(c, X, R) ∧ ∃ d ∈ p, ∃ Y T j,
    smdl_sat_l(d, Y, T) ∧ Mv_iso_formula_d(X, R, Y, T, j)⟫

theorem mv_family_read_l (p : H.Domain) (M : Mv_code_m I) :
    Mv_family_formula_d I p M.code ↔ ∃ N : Mv_code_m I, H.mem N.code p ∧ M.iso_d N := by
  constructor
  · rintro ⟨X,R,k,d,h,Y,T,j,l,g⟩
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I M.spec k
    exact ⟨⟨d,Y,T,l⟩,h,j,g⟩
  · rintro ⟨N,h,j,g⟩
    exact_pack ⟨M.carrier,M.rel,M.spec,N.code,h,N.carrier,N.rel,j,N.spec,g⟩

set_predicate Mv_ill_formula_d / mv_ill_m (ω X R) in H using I, E :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, X) ∧
    ∀ i j x y, Formula.satisfies_isSuccessor_iff(j, i) → mv_pairmem(i, x, f) →
      mv_pairmem(j, y, f) → mv_pairmem(y, x, R)⟫

set_predicate Mv_omega_at_d / mv_omega_at_m (X R w) in H using I :=
  ⟪rr_rel_anchor_sat_l[⟨Formula.isOmega .newest, Formula.isOmega_freeClosed .newest rfl⟩]
    (X, R, rowₛ[w])⟫

set_predicate Mv_ill_omega_formula_d / mv_ill_omega_m (ω X R) in H using I, E :=
  ⟪∃ w ∈ X, Mv_omega_at_d(X, R, w) ∧
    ∃ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, X) ∧
      (∀ i x, mv_pairmem(i, x, f) → mv_pairmem(x, w, R)) ∧
      (∀ i j x y, Formula.satisfies_isSuccessor_iff(j, i) → mv_pairmem(i, x, f) →
        mv_pairmem(j, y, f) → mv_pairmem(y, x, R))⟫

theorem mv_omega_at_read_l (M : Mv_code_m I) (w : M.native_l.Domain) :
    Mv_omega_at_d I M.carrier M.rel w.val ↔ M.native_l.IsOmega w := by
  let ρ : Env M.native_l 1 := ⟨sp_cons w Fin.elim0,fun _ => w⟩
  have h : (fun i => (ρ.bound i).val) = sp_cons w.val Fin.elim0 :=
    funext (Fin.cases rfl (fun i => i.elim0))
  refine Iff.trans ?_ (Formula.satisfies_isOmega_iff ρ .newest)
  change Rr_denote_d I M.carrier M.rel (Formula.isOmega .newest) (sp_cons w.val Fin.elim0) ↔ _
  rw [← h]
  exact mv_rel_read_l I M _ (Formula.isOmega_freeClosed .newest rfl) ρ

theorem mv_ill_omega_read_l (M : Mv_code_m I) (ω : H.Domain) :
    Mv_ill_omega_formula_d I ω M.carrier M.rel ↔ M.ill_omega_d ω :=
  ⟨fun ⟨w,hw,h,f,e,r,s⟩ => ⟨⟨w,hw⟩,(mv_omega_at_read_l I M ⟨w,hw⟩).mp h,f,e,r,s⟩,
    fun ⟨w,h,f,e,r,s⟩ => ⟨w.val,w.property,(mv_omega_at_read_l I M w).mpr h,f,e,r,s⟩⟩

variable (b : Bool) in
set_predicate Mv_local_obs_d[b] / mv_local_obs_m[b] (w c X R) in H using I, E :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ smdl_sat_l(c, X, R) ∧
    (if b then Mv_ill_omega_formula_d(w, X, R) else Formula.satisfies_cardinalLessOrEqual_iff(X, w))⟫

set_predicate Mv_reads_formula_d / mv_reads_m (Y T A R X S) in H using I, E :=
  ⟪∃ U f, (∀ x, x ∈ U ↔ x ∈ Y ∧ mv_pairmem(x, A, T)) ∧
    Formula.satisfies_isBijectionFromTo_iff(f, U, X) ∧
    ∀ a ∈ Y, ∀ b ∈ Y, ∀ x y, mv_pairmem(a, x, f) → mv_pairmem(b, y, f) →
      (Mv_entry_at_d(Y, T, a, b, R) ↔ mv_pairmem(x, y, S))⟫

variable (b : Bool) in
set_predicate Mv_obs_formula_d[b] / mv_obs_m[b] (Y T X S) in H using I, E :=
  ⟪∃ w ∈ Y, ∃ c ∈ Y, ∃ A ∈ Y, ∃ R ∈ Y,
    rr_rel_anchor_sat_l[⟨mv_local_obs_m b (.bound 3) (.bound 2) (.bound 1) .newest,
      mv_local_obs_m_freeClosed b _ _ _ _ rfl rfl rfl rfl⟩] (Y,T,rowₛ[R,A,c,w]) ∧
    Mv_reads_formula_d(Y,T,A,R,X,S)⟫

variable {I}

theorem mv_reads_read_l (N M : Mv_code_m I) (Z : N.native_l.Models ZF)
    (K : Mv_code_m (kp_pair_l (ZF.modelsKP Z))) :
    Mv_reads_formula_d I N.carrier N.rel K.carrier.val K.rel.val M.carrier M.rel ↔
      N.reads_d (kp_pair_l (ZF.modelsKP Z)) K M := by
  have row (a b : N.native_l.Domain) :
      Mv_entry_at_d I N.carrier N.rel a.val b.val K.rel.val ↔
        N.native_l.PairMember (kp_pair_l (ZF.modelsKP Z)) a b K.rel :=
    mv_entry_at_read_l I N Z.1 a b K.rel
  have carrier x : (H.mem x N.carrier ∧ H.PairMember I x K.carrier.val N.rel) ↔
      ∃ a : N.native_l.Domain, a.val = x ∧ N.native_l.mem a K.carrier := by
    constructor
    · rintro ⟨hx,h⟩
      let a : N.native_l.Domain := ⟨x,hx⟩
      exact ⟨a,⟨rfl,h⟩⟩
    · rintro ⟨a,rfl,h⟩
      exact ⟨a.property,h⟩
  constructor
  · rintro ⟨U,f,u,j,r⟩
    exact ⟨U,f,fun x => (u x).trans (carrier x),j,fun a b x y ha hb =>
      (row a b).symm.trans (r a.val a.property b.val b.property x y ha hb)⟩
  · rintro ⟨U,f,u,j,r⟩
    exact ⟨U,f,fun x => (u x).trans (carrier x).symm,j,fun a ha b hb x y hx hy =>
      (row ⟨a,ha⟩ ⟨b,hb⟩).trans (r ⟨a,ha⟩ ⟨b,hb⟩ x y hx hy)⟩

theorem mv_local_obs_read_l (N : Mv_code_m I) (Z : N.native_l.Models ZF)
    (b : Bool) (w c A R : N.native_l.Domain) :
    Rr_denote_d I N.carrier N.rel (mv_local_obs_m b (.bound 3) (.bound 2) (.bound 1) .newest)
      (sp_cons R.val (sp_cons A.val (sp_cons c.val (sp_cons w.val Fin.elim0)))) ↔
    N.native_l.IsOmega w ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c A R ∧
      (if b then Mv_ill_omega_formula_d (kp_pair_l (ZF.modelsKP Z)) w A R
       else N.native_l.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A w) := by
  let ρ : Env N.native_l 4 := ⟨sp_cons R (sp_cons A (sp_cons c (sp_cons w Fin.elim0))),fun _ => w⟩
  have h : (fun i => (ρ.bound i).val) = sp_cons R.val (sp_cons A.val (sp_cons c.val (sp_cons w.val Fin.elim0))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  refine Iff.trans ?_ (mv_local_obs_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 b ρ (.bound 3) (.bound 2) (.bound 1) .newest)
  rw [← h]
  exact mv_rel_read_l I N _ (mv_local_obs_m_freeClosed b _ _ _ _ rfl rfl rfl rfl) ρ

theorem mv_obs_read_l (B : Mv_bg_m.{u}) (M N : B.world_m) (z : N.zfc_d B.omega) (b : Bool) :
    Mv_obs_formula_d B.pair_l b N.carrier N.rel M.carrier M.rel ↔
      B.observes_d N M z (fun V K => if b then K.ill_omega_d V.omega else K.countable_d V.omega) := by
  let Z := ZFC.models_zf_l (B.models_l z)
  constructor
  · rintro ⟨w,hw,c,hc,A,hA,R,hR,l,r⟩
    obtain_dep ⟨h,k,t⟩ := (mv_local_obs_read_l N Z b ⟨w,hw⟩ ⟨c,hc⟩ ⟨A,hA⟩ ⟨R,hR⟩).mp l
    let K : (B.inside_l N z ⟨w,hw⟩ h).world_m := ⟨⟨c,hc⟩,⟨A,hA⟩,⟨R,hR⟩,k⟩
    refine ⟨⟨w,hw⟩,h,K,(mv_reads_read_l N M Z K).mp r,?_⟩
    cases b
    · exact t
    · exact (mv_ill_omega_read_l _ K ⟨w,hw⟩).mp t
  · rintro ⟨w,hw,K,r,t⟩
    exact_pack ⟨w.val,w.property,K.code.val,K.code.property,K.carrier.val,K.carrier.property,K.rel.val,K.rel.property,
      (mv_local_obs_read_l N Z b w K.code K.carrier K.rel).mpr ⟨hw,K.spec,by
        cases b
        · exact t
        · exact (mv_ill_omega_read_l _ K w).mpr t⟩,
      (mv_reads_read_l N M Z K).mpr r⟩

variable (I) in
set_predicate Mv_emb_formula_d / mv_emb_m (ω c X R d Y T q a j) in H using I, E :=
  ⟪Mv_def_formula_d(ω, c, X, Y) ∧ Mv_defrel_formula_d(ω, c, X, T) ∧
    (∃ n F r, sformula_sat_l(ω, q, n, F, r)) ∧ a ∈ X ∧ smap_sat_l(ω, c, d, X, Y, j) ∧
    (∀ x y, x ∈ X → y ∈ X → (mv_pairmem(x, y, j) ↔ Mv_holds_formula_d(ω,c,X,q,a,rowₛ[x,y,a])))⟫

theorem mv_emb_read_l (B : Mv_bg_m.{u}) (M N : B.world_m) (q a j : B.model.Domain) :
    Mv_emb_formula_d B.pair_l B.omega M.code M.carrier M.rel N.code N.carrier N.rel q a j ↔
      B.embedding_d M N q a j := by
  simp only [Mv_emb_formula_d, Mv_bg_m.embedding_d, mv_def_read_l, mv_defrel_read_l,
    Mv_code_m.formula_d, mv_holds_read_l]
  rfl

end YesMetaZFC.SetTheory.Multiverse
end _merged_0_ObserverWorldSyntax

section _merged_1_ObserverSetForcing
/-! # 集合力迫公理的内部读法 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.Forcing.Internal Surface
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate Mv_set_order_d / mv_set_order_m (X T D R z) in H using I, E :=
  ⟪Mv_rel_formula_d[⟨cond_order_m (.bound 2) (.bound 1) .newest,
      cond_order_m_freeClosed _ _ _ rfl rfl rfl⟩] (X,T,rowₛ[z,R,D]) ∧
    (∃ p ∈ X, mv_pairmem(p,D,T) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z))⟫

theorem mv_set_order_read_l (M : Mv_code_m I) (e : Extensional M.native_l) (D R z : M.native_l.Domain) :
    Mv_set_order_d I M.carrier M.rel D.val R.val z.val ↔
      Cond_order_d M.native_l D R z ∧ ∃ p, M.native_l.mem p D ∧ p ≠ z := by
  let v : Fin 3 → M.native_l.Domain := sp_cons z (sp_cons R (sp_cons D Fin.elim0))
  have row : (fun i => (v i).val) = sp_cons z.val (sp_cons R.val (sp_cons D.val Fin.elim0)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have o := (mv_rel_formula_read_l I M
    ⟨cond_order_m (.bound 2) (.bound 1) .newest,cond_order_m_freeClosed _ _ _ rfl rfl rfl⟩ z v).trans
    (cond_order_sat_l e ⟨v,fun _ => z⟩ (.bound 2) (.bound 1) .newest)
  rw [row] at o
  exact and_congr o ⟨fun ⟨p,hp,h,k⟩ => ⟨⟨p,hp⟩,h,fun e => k (congrArg Subtype.val e)⟩,
    fun ⟨p,h,k⟩ => ⟨p.val,p.property,h,fun e => k (Subtype.ext e)⟩⟩

set_predicate Mv_set_name_d / mv_set_name_m (X T D s) in H using I :=
  ⟪Mv_rel_formula_d[⟨name_m (.bound 1) .newest,name_m_freeClosed _ _ rfl rfl⟩] (X,T,rowₛ[s,D])⟫

theorem mv_set_name_read_l (M : Mv_code_m I) (e : Extensional M.native_l) (D s : M.native_l.Domain) :
    Mv_set_name_d I M.carrier M.rel D.val s.val ↔ Name_d M.native_l D s := by
  let v : Fin 2 → M.native_l.Domain := sp_cons s (sp_cons D Fin.elim0)
  have row : (fun i => (v i).val) = sp_cons s.val (sp_cons D.val Fin.elim0) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have h := (mv_rel_formula_read_l I M ⟨name_m (.bound 1) .newest,name_m_freeClosed _ _ rfl rfl⟩ s v).trans
    (name_sat_l _ e ⟨v,fun _ => s⟩ (.bound 1) .newest)
  rw [row] at h
  exact h

noncomputable def mv_atom_code_m (b : Bool) : {ψ : Formula 1 6 // ψ.FreeClosed} :=
  if b then ⟨mem_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
    mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  else ⟨eq_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
    eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

variable (b : Bool) in
set_predicate Mv_set_atom_d[b] / mv_set_atom_m[b] (X T D R z G s t) in H using I :=
  ⟪∃ p ∈ X, p ∈ G ∧ Mv_rel_formula_d[mv_atom_code_m b] (X,T,rowₛ[t,s,p,z,R,D])⟫

theorem mv_set_atom_read_l (M : Mv_code_m I) (e : Extensional M.native_l) (b : Bool)
    (D R z s t : M.native_l.Domain) (G : H.Domain) :
    Mv_set_atom_d I b M.carrier M.rel D.val R.val z.val G s.val t.val ↔
      ∃ p : M.native_l.Domain, H.mem p.val G ∧
        (if b then Mem_force_d M.native_l D R z p s t else Eq_force_d M.native_l D R z p s t) := by
  have atom (p : M.native_l.Domain) :
      Mv_rel_formula_d I (mv_atom_code_m b) M.carrier M.rel
        (sp_cons t.val (sp_cons s.val (sp_cons p.val (sp_cons z.val (sp_cons R.val (sp_cons D.val Fin.elim0)))))) ↔
        (if b then Mem_force_d M.native_l D R z p s t else Eq_force_d M.native_l D R z p s t) := by
    let v : Fin 6 → M.native_l.Domain := sp_cons t (sp_cons s (sp_cons p (sp_cons z (sp_cons R (sp_cons D Fin.elim0)))))
    have row : (fun i => (v i).val) =
        sp_cons t.val (sp_cons s.val (sp_cons p.val (sp_cons z.val (sp_cons R.val (sp_cons D.val Fin.elim0))))) := by
      funext i
      refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun k => k.elim0)))))) i
    have h := mv_rel_formula_read_l I M (mv_atom_code_m b) t v
    rw [row] at h
    refine h.trans ?_
    cases b
    · exact eq_force_sat_l _ e ⟨v,fun _ => t⟩ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    · exact mem_force_sat_l _ e ⟨v,fun _ => t⟩ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact ⟨fun ⟨p,hp,h,a⟩ => ⟨⟨p,hp⟩,h,(atom ⟨p,hp⟩).mp a⟩,
    fun ⟨p,h,a⟩ => ⟨p.val,p.property,h,(atom p).mpr a⟩⟩

set_predicate Mv_set_generic_d / mv_set_generic_m (X T D R z G) in H using I, E :=
  ⟪(∀ p ∈ G, p ∈ X ∧ mv_pairmem(p,D,T) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z)) ∧
    (∃ p ∈ X, p ∈ G) ∧
    (∀ p ∈ X, ∀ q ∈ X, p ∈ G → mv_pairmem(q,D,T) → Mv_entry_at_d(X,T,p,q,R) → q ∈ G) ∧
    (∀ p ∈ X, ∀ q ∈ X, p ∈ G → q ∈ G →
      ∃ r ∈ X, r ∈ G ∧ Mv_entry_at_d(X,T,r,p,R) ∧ Mv_entry_at_d(X,T,r,q,R)) ∧
    (∀ p ∈ X, p ∈ G → ∀ A ∈ X,
      (∀ q ∈ X, mv_pairmem(q,D,T) → ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) → Mv_entry_at_d(X,T,q,p,R) →
        ∃ r ∈ X, mv_pairmem(r,D,T) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧
          Mv_entry_at_d(X,T,r,q,R) ∧ mv_pairmem(r,A,T)) →
      ∃ q ∈ X, q ∈ G ∧ mv_pairmem(q,A,T))⟫

theorem mv_set_generic_read_l (M : Mv_code_m I) (e : Extensional M.native_l)
    (D R z : M.native_l.Domain) (G : H.Domain) :
    Mv_set_generic_d I M.carrier M.rel D.val R.val z.val G ↔
      Generic_d M.native_l D R z (fun p => H.mem p.val G) ∧ ∀ p, H.mem p G → H.mem p M.carrier := by
  have entry (a b : M.native_l.Domain) := mv_entry_at_read_l I M e a b R
  have ne (p : M.native_l.Domain) : p.val ≠ z.val ↔ p ≠ z :=
    ⟨fun h q => h (congrArg Subtype.val q),fun h q => h (Subtype.ext q)⟩
  constructor
  · rintro ⟨s,h,u,d,m⟩
    refine ⟨⟨fun p hp => ⟨(s p.val hp).2.1,(ne p).mp (s p.val hp).2.2⟩,?_,?_,?_,?_⟩,fun p hp => (s p hp).1⟩
    · obtain_dep ⟨p,hp,g⟩ := h
      exact ⟨⟨p,hp⟩,g⟩
    · exact fun p q hp hq pq => u p.val p.property q.val q.property hp hq ((entry p q).mpr pq)
    · intro p q hp hq
      obtain_dep ⟨r,hr,g,rp,rq⟩ := d p.val p.property q.val q.property hp hq
      exact ⟨⟨r,hr⟩,g,(entry ⟨r,hr⟩ p).mp rp,(entry ⟨r,hr⟩ q).mp rq⟩
    · intro p hp A hA
      obtain_dep ⟨q,hq,g,e⟩ := m p.val p.property hp A.val A.property (fun q hq qd qz qp => by
        obtain_dep ⟨r,⟨rd,rz,rq⟩,rA⟩ := hA ⟨q,hq⟩ ⟨qd,(ne _).mp qz,(entry ⟨q,hq⟩ p).mp qp⟩
        exact_pack ⟨r.val,r.property,rd,(ne r).mpr rz,(entry r ⟨q,hq⟩).mpr rq,rA⟩)
      exact ⟨⟨q,hq⟩,g,e⟩
  · rintro ⟨g,s⟩
    refine ⟨fun p h => ⟨s p h,(g.proper ⟨p,s p h⟩ h).1,(ne _).mpr (g.proper ⟨p,s p h⟩ h).2⟩,?_,?_,?_,?_⟩
    · obtain_dep ⟨p,hp⟩ := g.inhabited
      exact ⟨p.val,p.property,hp⟩
    · exact fun p hp q hq h d pq => g.upward ⟨p,hp⟩ ⟨q,hq⟩ h d ((entry ⟨p,hp⟩ ⟨q,hq⟩).mp pq)
    · intro p hp q hq a b
      obtain_dep ⟨r,h,rp,rq⟩ := g.directed ⟨p,hp⟩ ⟨q,hq⟩ a b
      exact ⟨r.val,r.property,h,(entry r ⟨p,hp⟩).mpr rp,(entry r ⟨q,hq⟩).mpr rq⟩
    · intro p hp a A hA m
      obtain_dep ⟨q,h,e⟩ := g.meets ⟨p,hp⟩ a ⟨A,hA⟩ (fun q hq => by
        obtain_dep ⟨r,hr,rd,rz,rq,rA⟩ := m q.val q.property hq.1 ((ne q).mpr hq.2.1)
          ((entry q ⟨p,hp⟩).mpr hq.2.2)
        exact ⟨⟨r,hr⟩,⟨rd,(ne _).mp rz,(entry ⟨r,hr⟩ q).mp rq⟩,rA⟩)
      exact ⟨q.val,q.property,h,e⟩

set_predicate Mv_set_ext_d / mv_set_ext_m (X T D R z G Y S) in H using I, E :=
  ⟪Mv_set_generic_d(X,T,D,R,z,G) ∧
    ∃ v, (∀ s ∈ X, Mv_set_name_d(X,T,D,s) → ∃ x ∈ Y, mv_pairmem(s,x,v)) ∧
      (∀ x ∈ Y, ∃ s ∈ X, Mv_set_name_d(X,T,D,s) ∧ mv_pairmem(s,x,v)) ∧
      (∀ s ∈ X, ∀ t ∈ X, Mv_set_name_d(X,T,D,s) → Mv_set_name_d(X,T,D,t) →
        ∀ x ∈ Y, ∀ y ∈ Y, mv_pairmem(s,x,v) → mv_pairmem(t,y,v) →
          (Formula.satisfies_extensionalEq_iff_eq(x,y) ↔ Mv_set_atom_d[false] (X,T,D,R,z,G,s,t)) ∧
          (mv_pairmem(x,y,S) ↔ Mv_set_atom_d[true] (X,T,D,R,z,G,s,t)))⟫

theorem mv_set_ext_read_l (M N : Mv_code_m I) (e : Extensional M.native_l)
    (D R z : M.native_l.Domain) (G : H.Domain) :
    Mv_set_ext_d I M.carrier M.rel D.val R.val z.val G N.carrier N.rel ↔ Mv_set_extension_d M N D R z G := by
  let A := {s : M.native_l.Domain // Name_d M.native_l D s}
  have name := mv_set_name_read_l I M e D
  have atom b (s t : A) := mv_set_atom_read_l I M e b D R z s.val t.val G
  constructor
  · rintro ⟨g,v,t,o,r⟩
    have ⟨h,s⟩ := (mv_set_generic_read_l I M e D R z G).mp g
    refine ⟨h,s,v,⟨?_,?_,?_⟩⟩
    · intro a
      obtain_dep ⟨x,hx,f⟩ := t a.val.val a.val.property ((name a.val).mpr a.property)
      exact ⟨⟨x,hx⟩,f⟩
    · intro x
      obtain_dep ⟨s,hs,n,f⟩ := o x.val x.property
      exact ⟨⟨⟨s,hs⟩,(name ⟨s,hs⟩).mp n⟩,f⟩
    · intro s t x y a b
      have ⟨e,m⟩ := r s.val.val s.val.property t.val.val t.val.property ((name _).mpr s.property)
        ((name _).mpr t.property) x.val x.property y.val y.property a b
      exact ⟨Subtype.ext_iff.trans (e.trans (atom false s t)),m.trans (atom true s t)⟩
  · rintro ⟨g,h,v,q⟩
    refine ⟨(mv_set_generic_read_l I M e D R z G).mpr ⟨g,h⟩,v,?_,?_,?_⟩
    · intro s hs hn
      obtain_dep ⟨x,p⟩ := q.total (⟨⟨s,hs⟩,(name ⟨s,hs⟩).mp hn⟩ : A)
      exact ⟨x.val,x.property,p⟩
    · intro x hx
      obtain_dep ⟨s,hs⟩ := q.onto ⟨x,hx⟩
      exact ⟨s.val.val,s.val.property,(name _).mpr s.property,hs⟩
    · intro s hs t ht ns nt x hx y hy sx ty
      let a : A := ⟨⟨s,hs⟩,(name ⟨s,hs⟩).mp ns⟩
      let b : A := ⟨⟨t,ht⟩,(name ⟨t,ht⟩).mp nt⟩
      have e := q.atoms a b ⟨x,hx⟩ ⟨y,hy⟩ sx ty
      exact ⟨Subtype.ext_iff.symm.trans (e.1.trans (atom false a b).symm),e.2.trans (atom true a b).symm⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_ObserverSetForcing
