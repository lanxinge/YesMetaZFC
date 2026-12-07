import YesMetaZFC.Model.SetTheory.Multiverse.ObserverSetForcing
import YesMetaZFC.Model.SetTheory.Multiverse.UltrapowerCopy
import YesMetaZFC.Model.SetTheory.Multiverse.ObserverForcingSyntax
import YesMetaZFC.Model.SetTheory.Multiverse.Iterated
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

section _merged_0_ObserverUltrapower
/-! # 内部超幂的代表、商与常值像 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal LargeCardinal Surface
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate Mv_rep_body_d / mv_rep_body_m (D f) in H using E :=
  ⟪∃ C, fn0_sat_l(D,C,f)⟫

set_predicate Mv_rep_formula_d / mv_rep_m (X T D f) in H using I :=
  ⟪Mv_rel_formula_d[⟨mv_rep_body_m (.bound 1) .newest,mv_rep_body_m_freeClosed _ _ rfl rfl⟩]
    (X,T,rowₛ[f,D])⟫

set_predicate Mv_ultrafilter_at_d / mv_ultrafilter_at_m (X T D U) in H using I :=
  ⟪Mv_rel_formula_d[⟨FilterZF.maximal_m (.bound 1) .newest,
      FilterZF.maximal_m_freeClosed _ _ rfl rfl⟩] (X,T,rowₛ[U,D])⟫

theorem mv_rep_read_l (M : Mv_code_m I) (Z : M.native_l.Models ZF) (D f : M.native_l.Domain) :
    Mv_rep_formula_d I M.carrier M.rel D.val f.val ↔
      M.native_l.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) f ∧ M.native_l.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D f := by
  let v : Fin 2 → M.native_l.Domain := sp_cons f (sp_cons D Fin.elim0)
  have row : (fun i => (v i).val) = sp_cons f.val (sp_cons D.val Fin.elim0) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have h := mv_rel_formula_read_l I M
    ⟨mv_rep_body_m (.bound 1) .newest,mv_rep_body_m_freeClosed _ _ rfl rfl⟩ f v
  rw [row] at h
  exact h.trans ((mv_rep_body_sat_l Z.1 ⟨v,fun _ => f⟩ (.bound 1) .newest).trans (gh_rep_bound_l Z D f))

theorem mv_ultrafilter_at_read_l (M : Mv_code_m I) (D U : M.native_l.Domain) :
    Mv_ultrafilter_at_d I M.carrier M.rel D.val U.val ↔ FilterZF.Maximal_d (ℳ := M.native_l) D U := by
  let v : Fin 2 → M.native_l.Domain := sp_cons U (sp_cons D Fin.elim0)
  have row : (fun i => (v i).val) = sp_cons U.val (sp_cons D.val Fin.elim0) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have h := mv_rel_formula_read_l I M
    ⟨FilterZF.maximal_m (.bound 1) .newest,FilterZF.maximal_m_freeClosed _ _ rfl rfl⟩ U v
  rw [row] at h
  exact h.trans (FilterZF.maximal_sat_d ⟨v,fun _ => U⟩ (.bound 1) .newest)

variable (b : Bool) in
set_predicate Mv_nu_atom_formula_d[b] / mv_nu_atom_m[b] (X T U f g) in H using I, E :=
  ⟪∃ A ∈ X, mv_pairmem(A,U,T) ∧
    ∀ i ∈ X, mv_pairmem(i,A,T) → ∃ x ∈ X, ∃ y ∈ X,
      Mv_entry_at_d(X,T,i,x,f) ∧ Mv_entry_at_d(X,T,i,y,g) ∧
      (if b then mv_pairmem(x,y,T) else Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

theorem mv_nu_atom_read_l (M : Mv_code_m I) (Z : M.native_l.Models ZF) {D : M.native_l.Domain}
    (U : M.native_l.Domain) (f g : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) D) (b : Bool) :
    Mv_nu_atom_formula_d I b M.carrier M.rel U.val f.graph.val g.graph.val ↔
      if b then Nu_mem_d (kp_pair_l (ZF.modelsKP Z)) U f g else Nu_eq_d (kp_pair_l (ZF.modelsKP Z)) U f g := by
  let J := kp_pair_l (ZF.modelsKP Z)
  have entry (i x s : M.native_l.Domain) :
      Mv_entry_at_d I M.carrier M.rel i.val x.val s.val ↔ M.native_l.PairMember J i x s :=
    mv_entry_at_read_l I M Z.1 i x s
  have aux (R : M.native_l.Domain → M.native_l.Domain → Prop) (P : H.Domain → H.Domain → Prop)
      (h : ∀ x y : M.native_l.Domain, P x.val y.val ↔ R x y) :
      (∃ A, H.mem A M.carrier ∧ H.PairMember I A U.val M.rel ∧
        ∀ i, H.mem i M.carrier → H.PairMember I i A M.rel → ∃ x,
          H.mem x M.carrier ∧ ∃ y, H.mem y M.carrier ∧
            Mv_entry_at_d I M.carrier M.rel i x f.graph.val ∧ Mv_entry_at_d I M.carrier M.rel i y g.graph.val ∧ P x y) ↔
        Nu_atom_d J U R f g := by
    constructor
    · rintro ⟨A,hA,au,r⟩
      refine ⟨⟨A,hA⟩,au,fun i hi => ?_⟩
      obtain_dep ⟨x,hx,y,hy,s,t,p⟩ := r i.val i.property hi
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,(entry i _ _).mp s,(entry i _ _).mp t,(h _ _).mp p⟩
    · rintro ⟨A,hA,r⟩
      refine ⟨A.val,A.property,hA,fun i hi ia => ?_⟩
      obtain_dep ⟨x,y,s,t,p⟩ := r ⟨i,hi⟩ ia
      exact_pack ⟨x.val,x.property,y.val,y.property,(entry ⟨i,hi⟩ _ _).mpr s,
        (entry ⟨i,hi⟩ _ _).mpr t,(h x y).mpr p⟩
  cases b
  · exact aux Eq Eq (fun x y => ⟨Subtype.ext,congrArg Subtype.val⟩)
  · exact aux M.native_l.mem (fun x y => H.PairMember I x y M.rel) (fun _ _ => Iff.rfl)

set_predicate Mv_ultrapower_formula_d / mv_ultrapower_m (X T D U Y S q) in H using I, E :=
  ⟪Mv_ultrafilter_at_d(X,T,D,U) ∧
    (∀ s ∈ X, Mv_rep_formula_d(X,T,D,s) → ∃ x ∈ Y, mv_pairmem(s,x,q)) ∧
    (∀ x ∈ Y, ∃ s ∈ X, Mv_rep_formula_d(X,T,D,s) ∧ mv_pairmem(s,x,q)) ∧
    (∀ s ∈ X, ∀ t ∈ X, Mv_rep_formula_d(X,T,D,s) → Mv_rep_formula_d(X,T,D,t) →
      ∀ x ∈ Y, ∀ y ∈ Y, mv_pairmem(s,x,q) → mv_pairmem(t,y,q) →
        (Formula.satisfies_extensionalEq_iff_eq(x,y) ↔ Mv_nu_atom_formula_d[false] (X,T,U,s,t)) ∧
        (mv_pairmem(x,y,S) ↔ Mv_nu_atom_formula_d[true] (X,T,U,s,t)))⟫

set_predicate Mv_constant_formula_d / mv_constant_m (X T D a b q) in H using I :=
  ⟪∃ s ∈ X, Mv_rep_formula_d(X,T,D,s) ∧
    (∀ i ∈ X, mv_pairmem(i,D,T) → Mv_entry_at_d(X,T,i,a,s)) ∧ mv_pairmem(s,b,q)⟫

theorem mv_ultrapower_read_l (B : Mv_bg_m.{u}) (M N : B.world_m) (z : M.zfc_d B.omega)
    (D U : M.native_l.Domain) (q : B.model.Domain) :
    Mv_ultrapower_formula_d B.pair_l M.carrier M.rel D.val U.val N.carrier N.rel q ↔ B.ultrapower_d M N z D U q := by
  let Z := ZFC.models_zf_l (B.models_l z)
  let J := B.local_pair_l z
  have rep := mv_rep_read_l B.pair_l M Z D
  let decode (s : B.model.Domain) (hs : B.model.mem s M.carrier)
      (h : Mv_rep_formula_d B.pair_l M.carrier M.rel D.val s) : Nu_rep_m J D :=
    ⟨⟨s,hs⟩,((rep ⟨s,hs⟩).mp h).1,((rep ⟨s,hs⟩).mp h).2⟩
  constructor
  · rintro ⟨u,total,onto,atoms⟩
    refine ⟨(mv_ultrafilter_at_read_l B.pair_l M D U).mp u,⟨?_,?_,?_⟩⟩
    · intro s
      obtain_dep ⟨x,hx,p⟩ := total s.graph.val s.graph.property ((rep s.graph).mpr ⟨s.function,s.domain⟩)
      exact ⟨⟨x,hx⟩,p⟩
    · intro x
      obtain_dep ⟨s,hs,h,p⟩ := onto x.val x.property
      exact ⟨decode s hs h,p⟩
    · intro s t x y sx ty
      obtain_dep ⟨a,b⟩ := atoms s.graph.val s.graph.property t.graph.val t.graph.property
        ((rep _).mpr ⟨s.function,s.domain⟩) ((rep _).mpr ⟨t.function,t.domain⟩)
        x.val x.property y.val y.property sx ty
      exact ⟨Subtype.ext_iff.trans (a.trans (mv_nu_atom_read_l B.pair_l M Z U s t false)),
        b.trans (mv_nu_atom_read_l B.pair_l M Z U s t true)⟩
  · rintro ⟨u,h⟩
    refine ⟨(mv_ultrafilter_at_read_l B.pair_l M D U).mpr u,?_,?_,?_⟩
    · intro s hs r
      obtain_dep ⟨x,p⟩ := h.total (decode s hs r)
      exact ⟨x.val,x.property,p⟩
    · intro x hx
      obtain_dep ⟨s,p⟩ := h.onto ⟨x,hx⟩
      exact ⟨s.graph.val,s.graph.property,(rep _).mpr ⟨s.function,s.domain⟩,p⟩
    · intro s hs t ht a b x hx y hy sx ty
      let S := decode s hs a
      let T := decode t ht b
      have ⟨e,m⟩ := h.atoms S T ⟨x,hx⟩ ⟨y,hy⟩ sx ty
      exact ⟨Subtype.ext_iff.symm.trans (e.trans (mv_nu_atom_read_l B.pair_l M Z U S T false).symm),
        m.trans (mv_nu_atom_read_l B.pair_l M Z U S T true).symm⟩

theorem mv_constant_read_l (B : Mv_bg_m.{u}) (M N : B.world_m) (z : M.zfc_d B.omega)
    (D a : M.native_l.Domain) (b : N.native_l.Domain) (q : B.model.Domain) :
    Mv_constant_formula_d B.pair_l M.carrier M.rel D.val a.val b.val q ↔ B.constant_image_d z D a q b := by
  let Z := ZFC.models_zf_l (B.models_l z)
  have entry (i s : M.native_l.Domain) :
      Mv_entry_at_d B.pair_l M.carrier M.rel i.val a.val s.val ↔ M.native_l.PairMember (B.local_pair_l z) i a s :=
    mv_entry_at_read_l B.pair_l M Z.1 i a s
  constructor
  · rintro ⟨s,hs,r,c,p⟩
    have h := (mv_rep_read_l B.pair_l M Z D ⟨s,hs⟩).mp r
    exact ⟨⟨⟨s,hs⟩,h.1,h.2⟩,fun i hi => (entry i _).mp (c i.val i.property hi),p⟩
  · rintro ⟨s,c,p⟩
    exact ⟨s.graph.val,s.graph.property,(mv_rep_read_l B.pair_l M Z D _).mpr ⟨s.function,s.domain⟩,
      fun i hi h => (entry ⟨i,hi⟩ _).mpr (c ⟨i,hi⟩ h),p⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_0_ObserverUltrapower

section _merged_1_ObserverValuation
/-! # 类名字求值与保 ZFC 条件的一阶读法 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate_rule mv_edge := Formula.satisfies_orderedPairMem_iff

set_predicate Mv_support_formula_d / mv_support_m (X R P A) in H using I :=
  ⟪∀ t ∈ X, mv_edge(t, A, R) → ∀ e ∈ X, mv_edge(e, t, R) →
    ∃ s ∈ X, ∃ p ∈ X, Mv_pair_at_d(X, R, e, s, p) ∧ mv_edge(s, A, R) ∧ p ∈ P⟫

set_predicate Mv_name_formula_d / mv_name_m (X R P t) in H using I :=
  ⟪∃ A ∈ X, mv_edge(t, A, R) ∧ Mv_support_formula_d(X, R, P, A)⟫

set_predicate Mv_val_formula_d / mv_val_m (X R P G Y T j v) in H using I, E :=
  ⟪rf_ext_sat_l(Y, T) ∧ Formula.satisfies_isInjectionFromTo_iff(j, X, Y) ∧
    (∀ a ∈ X, ∀ b ∈ Y, ∀ y ∈ Y, mv_edge(a, b, j) →
      (mv_edge(y, b, T) ↔ ∃ x ∈ X, mv_edge(x, a, R) ∧ mv_edge(x, y, j))) ∧
    (∀ t ∈ X, Mv_name_formula_d(X, R, P, t) → ∃ y ∈ Y, mv_edge(t, y, v)) ∧
    (∀ t ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, mv_edge(t, x, v) → mv_edge(t, y, v) →
      Formula.satisfies_extensionalEq_iff_eq(x, y)) ∧
    (∀ y ∈ Y, ∃ t ∈ X, Mv_name_formula_d(X, R, P, t) ∧ mv_edge(t, y, v)) ∧
    (∀ p ∈ X, ∀ a ∈ X, ∀ t ∈ X, ∀ y ∈ Y, p ∈ G → Mv_check_at_d(X, R, p, a, t) →
      mv_edge(a, y, j) → mv_edge(t, y, v)) ∧
    (∀ t ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, Mv_name_formula_d(X, R, P, t) → mv_edge(t, x, v) →
      (mv_edge(y, x, T) ↔ ∃ s ∈ X, ∃ p ∈ X, Mv_entry_at_d(X, R, s, p, t) ∧ p ∈ G ∧ mv_edge(s, y, v))) ∧
    (∀ A ∈ X, Mv_support_formula_d(X, R, P, A) → ∃ f ∈ Y,
      (∀ a ∈ Y, ∀ x ∈ Y, Mv_entry_at_d(Y, T, a, x, f) ↔
        ∃ t ∈ X, mv_edge(t, A, R) ∧ mv_edge(t, a, j) ∧ mv_edge(t, x, v)) ∧
      (∀ e ∈ Y, mv_edge(e, f, T) → ∃ a ∈ Y, ∃ x ∈ Y, Mv_pair_at_d(Y, T, e, a, x)))⟫

set_predicate Mv_ext_formula_d / mv_ext_m (X R P G Y T) in H using I, E :=
  ⟪∃ j v, Mv_val_formula_d(X, R, P, G, Y, T, j, v)⟫

set_predicate Mv_pres_formula_d / mv_pres_m (ω c X R P S) in H using I, E :=
  ⟪∀ G, Mv_generic_formula_d(ω, c, X, P, S, G) →
    (∃ d Y T, smdl_sat_l(d, Y, T) ∧ Mv_ext_formula_d(X, R, P, G, Y, T)) ∧
    (∀ d Y T, smdl_sat_l(d, Y, T) → Mv_ext_formula_d(X, R, P, G, Y, T) →
      zc_model_sat_l(ω, d, Y, T))⟫

variable {I} {M : Mv_code_m I} {ω : H.Domain} (P : Mv_poset_m M ω)
variable (hM : Extensional M.native_l)
include hM

theorem mv_support_read_l (A : M.native_l.Domain) :
    Mv_support_formula_d I M.carrier M.rel P.carrier A.val ↔ P.support_d A := by
  constructor
  · intro h t ht e he
    obtain_dep ⟨s,hs,p,hp,k,hS,hP⟩ := h t.val t.property ht e.val e.property he
    exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_pair_at_read_l I M hM e _ _).mp k,hS,hP⟩
  · intro h t ht hS e he et
    obtain_dep ⟨s,p,k,hs,hp⟩ := h ⟨t,ht⟩ hS ⟨e,he⟩ et
    exact_pack ⟨s.val,s.property,p.val,p.property,(mv_pair_at_read_l I M hM ⟨e,he⟩ s p).mpr k,hs,hp⟩

theorem mv_name_read_l (t : M.native_l.Domain) :
    Mv_name_formula_d I M.carrier M.rel P.carrier t.val ↔ P.name_d t := by
  exact ⟨fun ⟨A,hA,ht,h⟩ => ⟨⟨A,hA⟩,ht,(mv_support_read_l P hM ⟨A,hA⟩).mp h⟩,
    fun ⟨A,ht,h⟩ => ⟨A.val,A.property,ht,(mv_support_read_l P hM A).mpr h⟩⟩

theorem mv_val_read_l (N : Mv_code_m I) {G j v : H.Domain} :
    Mv_val_formula_d I M.carrier M.rel P.carrier G N.carrier N.rel j v ↔ P.valuation_d G N j v := by
  let B := N.native_l.Domain
  have ext : Rf_ext_d I N.carrier N.rel ↔ Extensional N.native_l :=
    ⟨fun h => ⟨fun x y same => Subtype.ext (h x.val x.property y.val y.property
        (fun z hz => same ⟨z,hz⟩))⟩,
      fun h x hx y hy same => congrArg Subtype.val
        (h.eq_of_same_members (⟨x,hx⟩ : B) ⟨y,hy⟩ (fun z => same z.val z.property))⟩
  constructor
  · rintro ⟨e,i,m,t,u,o,c,r,l⟩
    have hN := ext.mp e
    refine_pack ⟨hN,i,fun a b y h => ?_,fun a ha => ?_,fun a x y hx hy => ?_,
      fun y => ?_,fun p a t y hp ht hj => ?_,fun t x y ht hv => ?_,fun S hS => ?_⟩
    · refine (m a.val a.property b.val b.property y.val y.property h).trans ⟨?_,?_⟩
      · rintro ⟨x,hx,h₁,h₂⟩
        exact ⟨⟨x,hx⟩,h₁,h₂⟩
      · rintro ⟨x,h₁,h₂⟩
        exact ⟨x.val,x.property,h₁,h₂⟩
    · obtain_dep ⟨y,hy,hv⟩ := t a.val a.property ((mv_name_read_l P hM a).mpr ha)
      exact ⟨⟨y,hy⟩,hv⟩
    · exact Subtype.ext (u a.val a.property x.val x.property y.val y.property hx hy)
    · obtain_dep ⟨t,ht,hn,hv⟩ := o y.val y.property
      exact ⟨⟨t,ht⟩,(mv_name_read_l P hM ⟨t,ht⟩).mp hn,hv⟩
    · exact c p.val p.property a.val a.property t.val t.property y.val y.property hp
        ((mv_check_at_read_l I M hM p a t).mpr ht) hj
    · refine (r t.val t.property x.val x.property y.val y.property ((mv_name_read_l P hM t).mpr ht) hv).trans ⟨?_,?_⟩
      · rintro ⟨s,hs,p,hp,e,hg,hv⟩
        exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_entry_at_read_l I M hM _ _ t).mp e,hg,hv⟩
      · rintro ⟨s,p,e,hg,hv⟩
        exact_pack ⟨s.val,s.property,p.val,p.property,(mv_entry_at_read_l I M hM s p t).mpr e,hg,hv⟩
    · obtain_dep ⟨f,hf,k,b⟩ := l S.val S.property ((mv_support_read_l P hM S).mpr hS)
      refine ⟨⟨f,hf⟩,fun a x => ?_,fun e he => ?_⟩
      · refine (mv_entry_at_read_l I N hN a x ⟨f,hf⟩).symm.trans
          ((k a.val a.property x.val x.property).trans ⟨?_,?_⟩)
        · rintro ⟨t,ht,a,j,v⟩
          exact ⟨⟨t,ht⟩,a,j,v⟩
        · rintro ⟨t,a,j,v⟩
          exact ⟨t.val,t.property,a,j,v⟩
      · obtain_dep ⟨a,ha,x,hx,hm⟩ := b e.val e.property he
        exact ⟨⟨a,ha⟩,⟨x,hx⟩,(mv_pair_at_read_l I N hN e _ _).mp hm⟩
  · intro h
    refine_pack ⟨ext.mpr h.ext,h.ground,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a ha b hb y hy hj
      refine (h.members ⟨a,ha⟩ ⟨b,hb⟩ ⟨y,hy⟩ hj).trans ⟨?_,?_⟩
      · rintro ⟨x,h₁,h₂⟩
        exact ⟨x.val,x.property,h₁,h₂⟩
      · rintro ⟨x,hx,h₁,h₂⟩
        exact ⟨⟨x,hx⟩,h₁,h₂⟩
    · intro t ht hn
      obtain_dep ⟨y,hv⟩ := h.total ⟨t,ht⟩ ((mv_name_read_l P hM ⟨t,ht⟩).mp hn)
      exact ⟨y.val,y.property,hv⟩
    · intro t ht x hx y hy e f
      exact congrArg Subtype.val (h.unique ⟨t,ht⟩ ⟨x,hx⟩ ⟨y,hy⟩ e f)
    · intro y hy
      obtain_dep ⟨t,ht,hv⟩ := h.onto ⟨y,hy⟩
      exact ⟨t.val,t.property,(mv_name_read_l P hM t).mpr ht,hv⟩
    · intro p hp a ha t ht y hy g c e
      exact h.check ⟨p,hp⟩ ⟨a,ha⟩ ⟨t,ht⟩ ⟨y,hy⟩ g ((mv_check_at_read_l I M hM _ _ _).mp c) e
    · intro t ht x hx y hy hn hv
      refine (h.value ⟨t,ht⟩ ⟨x,hx⟩ ⟨y,hy⟩ ((mv_name_read_l P hM ⟨t,ht⟩).mp hn) hv).trans ⟨?_,?_⟩
      · rintro ⟨s,p,e,hg,hv⟩
        exact_pack ⟨s.val,s.property,p.val,p.property,(mv_entry_at_read_l I M hM s p ⟨t,ht⟩).mpr e,hg,hv⟩
      · rintro ⟨s,hs,p,hp,e,hg,hv⟩
        exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_entry_at_read_l I M hM _ _ ⟨t,ht⟩).mp e,hg,hv⟩
    · intro S hS hs
      obtain_dep ⟨f,k,b⟩ := h.local_graph ⟨S,hS⟩ ((mv_support_read_l P hM ⟨S,hS⟩).mp hs)
      refine ⟨f.val,f.property,fun a ha x hx => ?_,fun e he hm => ?_⟩
      · refine (mv_entry_at_read_l I N h.ext ⟨a,ha⟩ ⟨x,hx⟩ f).trans
          ((k ⟨a,ha⟩ ⟨x,hx⟩).trans ⟨?_,?_⟩)
        · rintro ⟨t,a,j,v⟩
          exact ⟨t.val,t.property,a,j,v⟩
        · rintro ⟨t,ht,a,j,v⟩
          exact ⟨⟨t,ht⟩,a,j,v⟩
      · obtain_dep ⟨a,x,hp⟩ := b ⟨e,he⟩ hm
        exact ⟨a.val,a.property,x.val,x.property,(mv_pair_at_read_l I N h.ext ⟨e,he⟩ a x).mpr hp⟩

theorem mv_ext_read_l (N : Mv_code_m I) {G} :
    Mv_ext_formula_d I M.carrier M.rel P.carrier G N.carrier N.rel ↔ P.extension_d G N :=
  exists_congr fun j => exists_congr fun v => mv_val_read_l P hM N (j := j) (v := v)

theorem mv_pres_read_l :
    Mv_pres_formula_d I ω M.code M.carrier M.rel P.carrier P.order ↔ P.preserves_d := by
  simp only [Mv_pres_formula_d, Mv_poset_m.preserves_d, mv_generic_read_l]
  constructor
  · intro h G g
    obtain_dep ⟨⟨d,Y,T,k,hL⟩,u⟩ := h G g
    let L : Mv_code_m I := ⟨d,Y,T,k⟩
    exact ⟨⟨L,(mv_ext_read_l P hM L).mp hL⟩,fun N n =>
      u N.code N.carrier N.rel N.spec ((mv_ext_read_l P hM N).mpr n)⟩
  · intro h G g
    obtain_dep ⟨⟨L,hL⟩,u⟩ := h G g
    exact ⟨⟨L.code,L.carrier,L.rel,L.spec,(mv_ext_read_l P hM L).mpr hL⟩,
      fun d Y T k n => u ⟨d,Y,T,k⟩ ((mv_ext_read_l P hM ⟨d,Y,T,k⟩).mp n)⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_ObserverValuation

section _merged_2_ObserverAxioms
/-! # Gitman–Hamkins 复宇宙的观察证书

族由一集合世界的全部同构副本组成。证书还记录 Gitman–Hamkins 构造中
较强的见证形状：每个世界观察自己的副本，反向嵌入和超幂可从原世界出发。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate Mv_real_closure_d / mv_real_closure_m (ω p c X) in H using I, E :=
  ⟪∀ d Y T, zc_model_sat_l(ω, d, Y, T) → Mv_def_formula_d(ω, c, X, Y) →
    Mv_defrel_formula_d(ω, c, X, T) → Mv_family_formula_d(p, d)⟫

set_predicate Mv_rev_closure_d / mv_rev_closure_m (ω c X R) in H using I, E :=
  ⟪∀ d Y T q a j, smdl_sat_l(d, Y, T) → Mv_emb_formula_d(ω, c, X, R, d, Y, T, q, a, j) →
    ∃ i y, Mv_iso_formula_d(Y, T, X, R, i) ∧ mv_pairmem(a, y, j) ∧ mv_pairmem(y, a, i)⟫

set_predicate Mv_class_closure_d / mv_class_closure_m (ω p c X R) in H using I, E :=
  ⟪∀ P S, Mv_poset_formula_d(ω, c, X, P, S) → Mv_pres_formula_d(ω, c, X, R, P, S) →
    ∃ G d Y T, smdl_sat_l(d, Y, T) ∧ Mv_family_formula_d(p, d) ∧
      Mv_generic_formula_d(ω, c, X, P, S, G) ∧ Mv_ext_formula_d(X, R, P, G, Y, T)⟫

set_predicate Mv_set_closure_d / mv_set_closure_m (p X R) in H using I, E :=
  ⟪∀ D ∈ X, ∀ S ∈ X, ∀ z ∈ X, Mv_set_order_d(X,R,D,S,z) →
    ∃ G d Y T, smdl_sat_l(d,Y,T) ∧ Mv_family_formula_d(p,d) ∧ Mv_set_ext_d(X,R,D,S,z,G,Y,T)⟫

set_predicate Mv_nu_closure_d / mv_nu_closure_m (X R) in H using I, E :=
  ⟪∀ D ∈ X, ∀ U ∈ X, Mv_ultrafilter_at_d(X,R,D,U) →
    ∃ q, Mv_ultrapower_formula_d(X,R,D,U,X,R,q) ∧ Mv_constant_formula_d(X,R,D,U,U,q)⟫

/-- 一阶证书同时断言每个成员是可数、非良基的完整内部 ZFC 模型。 -/
set_predicate Mv_observer_formula_d / mv_observer_m (ω p) in H using I, E :=
  ⟪(∃ c, Mv_family_formula_d(p, c)) ∧
    (∀ c, Mv_family_formula_d(p, c) → ∃ X R, zc_model_sat_l(ω, c, X, R) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(X, ω) ∧ Mv_ill_formula_d(ω, X, R) ∧
      Mv_real_closure_d(ω, p, c, X) ∧ Mv_rev_closure_d(ω, c, X, R) ∧
      Mv_class_closure_d(ω, p, c, X, R) ∧ Mv_set_closure_d(p,X,R) ∧ Mv_nu_closure_d(X,R) ∧
      Mv_obs_formula_d[false] (X, R, X, R) ∧
      Mv_obs_formula_d[true] (X, R, X, R))⟫

theorem mv_observer_read_l (B : Mv_bg_m.{u}) (p : B.model.Domain)
    (h : Mv_observer_formula_d B.pair_l B.omega p) :
    Mv_axioms_d B (Mv_family_formula_d B.pair_l p) ∧
      ∀ M : B.world_m, Mv_family_formula_d B.pair_l p M.code →
        M.countable_d B.omega ∧ M.ill_founded_d B.omega := by
  let C := Mv_family_formula_d B.pair_l p
  have facts (M : B.world_m) (hM : C M.code) :
      M.zfc_d B.omega ∧ M.countable_d B.omega ∧ M.ill_founded_d B.omega ∧
      Mv_real_closure_d B.pair_l B.omega p M.code M.carrier ∧
      Mv_rev_closure_d B.pair_l B.omega M.code M.carrier M.rel ∧
      Mv_class_closure_d B.pair_l B.omega p M.code M.carrier M.rel ∧
      Mv_set_closure_d B.pair_l p M.carrier M.rel ∧
      Mv_nu_closure_d B.pair_l M.carrier M.rel ∧
      Mv_obs_formula_d B.pair_l false M.carrier M.rel M.carrier M.rel ∧
      Mv_obs_formula_d B.pair_l true M.carrier M.rel M.carrier M.rel := by
    obtain_dep ⟨X,R,z,k,i,a,b,f,s,n,c,m⟩ := h.2 M.code hM
    obtain ⟨rfl,rfl⟩ := smdl_unique_l B.pair_l M.spec z.model
    exact_pack ⟨z,k,i,a,b,f,s,n,c,m⟩
  have nu (M : B.world_m) (z : M.zfc_d B.omega) (hM : C M.code) (D U : M.native_l.Domain)
      (hU : FilterZF.Maximal_d (ℳ := M.native_l) D U) :
      ∃ q, B.ultrapower_d M M z D U q ∧ B.constant_image_d z D U q U := by
    obtain_dep ⟨_,_,_,_,_,_,_,n,_,_⟩ := facts M hM
    obtain_dep ⟨q,a,b⟩ := n D.val D.property U.val U.property
      ((mv_ultrafilter_at_read_l _ M D U).mpr hU)
    exact ⟨q,(mv_ultrapower_read_l B M M z D U q).mp a,(mv_constant_read_l B M M z D U U q).mp b⟩
  refine ⟨{
    inhabited := h.1
    worlds := fun c hc => ?_
    realizability := fun M _ hM N hN => ?_
    countability := fun M hM => ?_
    reverse_embedding := fun M hM N q a j hj => ?_
    forcing := fun M hM D R z hO hP => ?_
    class_forcing := fun M hM P hp => ?_
    mirage := fun M hM => ?_
    reverse_ultrapower := fun M hM => ?_
    strong_reverse_ultrapower := fun M hM D U hU => ?_
  }, fun M hM => ⟨(facts M hM).2.1,(facts M hM).2.2.1⟩⟩
  · obtain_dep ⟨X,R,z,_⟩ := h.2 c hc
    exact ⟨⟨c,X,R,z.model⟩,rfl,z⟩
  · obtain_dep ⟨_,_,_,k,_,_,_,_,_,_⟩ := facts M hM
    have hC := k N.code N.carrier N.rel hN.2.2.1
      ((mv_def_read_l _ M).mpr hN.1) ((mv_defrel_read_l _ M).mpr hN.2.1)
    exact ⟨N,hC,B.iso_refl_l N⟩
  · obtain_dep ⟨z,_,_,_,_,_,_,_,k,_⟩ := facts M hM
    exact ⟨M,z,hM,(mv_obs_read_l B M M z false).mp k⟩
  · obtain_dep ⟨_,_,_,_,h',_,_,_,_,_⟩ := facts M hM
    obtain_dep ⟨i,y,k,ha,hy⟩ := h' N.code N.carrier N.rel q a j N.spec ((mv_emb_read_l B M N q a j).mpr hj)
    exact_pack ⟨M,N,a,j,i,y,hM,hj,k,ha,hy⟩
  · obtain_dep ⟨Z,_,_,_,_,_,h',_,_,_⟩ := facts M hM
    have e := (B.models_l Z).1
    obtain_dep ⟨G,c,Y,T,k,hC,h⟩ := h' D.val D.property R.val R.property z.val z.property
      ((mv_set_order_read_l _ M e D R z).mpr ⟨hO,hP⟩)
    exact ⟨G,⟨c,Y,T,k⟩,hC,(mv_set_ext_read_l _ M ⟨c,Y,T,k⟩ e D R z G).mp h⟩
  · have z := (B.models_l (facts M hM).1).1
    obtain_dep ⟨_,_,_,_,_,h',_,_,_,_⟩ := facts M hM
    obtain_dep ⟨G,d,Y,T,k,hC,g,f⟩ := h' P.carrier P.order ((mv_poset_read_l _ M).mpr ⟨P,rfl,rfl⟩)
      ((mv_pres_read_l P z).mpr hp)
    exact ⟨G,⟨d,Y,T,k⟩,hC,(mv_generic_read_l B.pair_l P).mp g,(mv_ext_read_l P z ⟨d,Y,T,k⟩).mp f⟩
  · obtain_dep ⟨z,_,_,_,_,_,_,_,_,k⟩ := facts M hM
    exact ⟨M,z,hM,(mv_obs_read_l B M M z true).mp k⟩
  · have z := (facts M hM).1
    have Z := B.models_l z
    obtain_dep ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
    obtain_dep ⟨U,hU,_⟩ := FilterZF.uf_omega_l Z hw
    obtain_dep ⟨q,h,_⟩ := nu M z hM w U hU
    exact_pack ⟨M,z,w,U,q,hM,hw,h⟩
  · have z := (facts M hM).1
    obtain_dep ⟨q,h,i⟩ := nu M z hM D U hU
    exact_pack ⟨M,z,D,U,q,hM,h,i⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_2_ObserverAxioms
