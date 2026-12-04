import YesMetaZFC.Model.SetTheory.Multiverse.ObserverForcingSyntax
import YesMetaZFC.Model.SetTheory.Multiverse.Embedding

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
    exact ⟨M.carrier,M.rel,M.spec,N.code,h,N.carrier,N.rel,j,N.spec,g⟩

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
    obtain ⟨h,k,t⟩ := (mv_local_obs_read_l N Z b ⟨w,hw⟩ ⟨c,hc⟩ ⟨A,hA⟩ ⟨R,hR⟩).mp l
    let K : (B.inside_l N z ⟨w,hw⟩ h).world_m := ⟨⟨c,hc⟩,⟨A,hA⟩,⟨R,hR⟩,k⟩
    refine ⟨⟨w,hw⟩,h,K,(mv_reads_read_l N M Z K).mp r,?_⟩
    cases b
    · exact t
    · exact (mv_ill_omega_read_l _ K ⟨w,hw⟩).mp t
  · rintro ⟨w,hw,K,r,t⟩
    exact ⟨w.val,w.property,K.code.val,K.code.property,K.carrier.val,K.carrier.property,K.rel.val,K.rel.property,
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
