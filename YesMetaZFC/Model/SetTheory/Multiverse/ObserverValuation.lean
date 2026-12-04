import YesMetaZFC.Model.SetTheory.Multiverse.ObserverForcingSyntax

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
    obtain ⟨s,hs,p,hp,k,hS,hP⟩ := h t.val t.property ht e.val e.property he
    exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_pair_at_read_l I M hM e _ _).mp k,hS,hP⟩
  · intro h t ht hS e he et
    obtain ⟨s,p,k,hs,hp⟩ := h ⟨t,ht⟩ hS ⟨e,he⟩ et
    exact ⟨s.val,s.property,p.val,p.property,(mv_pair_at_read_l I M hM ⟨e,he⟩ s p).mpr k,hs,hp⟩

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
    refine ⟨hN,i,fun a b y h => ?_,fun a ha => ?_,fun a x y hx hy => ?_,
      fun y => ?_,fun p a t y hp ht hj => ?_,fun t x y ht hv => ?_,fun S hS => ?_⟩
    · refine (m a.val a.property b.val b.property y.val y.property h).trans ⟨?_,?_⟩
      · rintro ⟨x,hx,h₁,h₂⟩
        exact ⟨⟨x,hx⟩,h₁,h₂⟩
      · rintro ⟨x,h₁,h₂⟩
        exact ⟨x.val,x.property,h₁,h₂⟩
    · obtain ⟨y,hy,hv⟩ := t a.val a.property ((mv_name_read_l P hM a).mpr ha)
      exact ⟨⟨y,hy⟩,hv⟩
    · exact Subtype.ext (u a.val a.property x.val x.property y.val y.property hx hy)
    · obtain ⟨t,ht,hn,hv⟩ := o y.val y.property
      exact ⟨⟨t,ht⟩,(mv_name_read_l P hM ⟨t,ht⟩).mp hn,hv⟩
    · exact c p.val p.property a.val a.property t.val t.property y.val y.property hp
        ((mv_check_at_read_l I M hM p a t).mpr ht) hj
    · refine (r t.val t.property x.val x.property y.val y.property ((mv_name_read_l P hM t).mpr ht) hv).trans ⟨?_,?_⟩
      · rintro ⟨s,hs,p,hp,e,hg,hv⟩
        exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_entry_at_read_l I M hM _ _ t).mp e,hg,hv⟩
      · rintro ⟨s,p,e,hg,hv⟩
        exact ⟨s.val,s.property,p.val,p.property,(mv_entry_at_read_l I M hM s p t).mpr e,hg,hv⟩
    · obtain ⟨f,hf,k,b⟩ := l S.val S.property ((mv_support_read_l P hM S).mpr hS)
      refine ⟨⟨f,hf⟩,fun a x => ?_,fun e he => ?_⟩
      · refine (mv_entry_at_read_l I N hN a x ⟨f,hf⟩).symm.trans
          ((k a.val a.property x.val x.property).trans ⟨?_,?_⟩)
        · rintro ⟨t,ht,a,j,v⟩
          exact ⟨⟨t,ht⟩,a,j,v⟩
        · rintro ⟨t,a,j,v⟩
          exact ⟨t.val,t.property,a,j,v⟩
      · obtain ⟨a,ha,x,hx,hm⟩ := b e.val e.property he
        exact ⟨⟨a,ha⟩,⟨x,hx⟩,(mv_pair_at_read_l I N hN e _ _).mp hm⟩
  · intro h
    refine ⟨ext.mpr h.ext,h.ground,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a ha b hb y hy hj
      refine (h.members ⟨a,ha⟩ ⟨b,hb⟩ ⟨y,hy⟩ hj).trans ⟨?_,?_⟩
      · rintro ⟨x,h₁,h₂⟩
        exact ⟨x.val,x.property,h₁,h₂⟩
      · rintro ⟨x,hx,h₁,h₂⟩
        exact ⟨⟨x,hx⟩,h₁,h₂⟩
    · intro t ht hn
      obtain ⟨y,hv⟩ := h.total ⟨t,ht⟩ ((mv_name_read_l P hM ⟨t,ht⟩).mp hn)
      exact ⟨y.val,y.property,hv⟩
    · intro t ht x hx y hy e f
      exact congrArg Subtype.val (h.unique ⟨t,ht⟩ ⟨x,hx⟩ ⟨y,hy⟩ e f)
    · intro y hy
      obtain ⟨t,ht,hv⟩ := h.onto ⟨y,hy⟩
      exact ⟨t.val,t.property,(mv_name_read_l P hM t).mpr ht,hv⟩
    · intro p hp a ha t ht y hy g c e
      exact h.check ⟨p,hp⟩ ⟨a,ha⟩ ⟨t,ht⟩ ⟨y,hy⟩ g ((mv_check_at_read_l I M hM _ _ _).mp c) e
    · intro t ht x hx y hy hn hv
      refine (h.value ⟨t,ht⟩ ⟨x,hx⟩ ⟨y,hy⟩ ((mv_name_read_l P hM ⟨t,ht⟩).mp hn) hv).trans ⟨?_,?_⟩
      · rintro ⟨s,p,e,hg,hv⟩
        exact ⟨s.val,s.property,p.val,p.property,(mv_entry_at_read_l I M hM s p ⟨t,ht⟩).mpr e,hg,hv⟩
      · rintro ⟨s,hs,p,hp,e,hg,hv⟩
        exact ⟨⟨s,hs⟩,⟨p,hp⟩,(mv_entry_at_read_l I M hM _ _ ⟨t,ht⟩).mp e,hg,hv⟩
    · intro S hS hs
      obtain ⟨f,k,b⟩ := h.local_graph ⟨S,hS⟩ ((mv_support_read_l P hM ⟨S,hS⟩).mp hs)
      refine ⟨f.val,f.property,fun a ha x hx => ?_,fun e he hm => ?_⟩
      · refine (mv_entry_at_read_l I N h.ext ⟨a,ha⟩ ⟨x,hx⟩ f).trans
          ((k ⟨a,ha⟩ ⟨x,hx⟩).trans ⟨?_,?_⟩)
        · rintro ⟨t,a,j,v⟩
          exact ⟨t.val,t.property,a,j,v⟩
        · rintro ⟨t,ht,a,j,v⟩
          exact ⟨⟨t,ht⟩,a,j,v⟩
      · obtain ⟨a,x,hp⟩ := b ⟨e,he⟩ hm
        exact ⟨a.val,a.property,x.val,x.property,(mv_pair_at_read_l I N h.ext ⟨e,he⟩ a x).mpr hp⟩

theorem mv_ext_read_l (N : Mv_code_m I) {G} :
    Mv_ext_formula_d I M.carrier M.rel P.carrier G N.carrier N.rel ↔ P.extension_d G N :=
  exists_congr fun j => exists_congr fun v => mv_val_read_l P hM N (j := j) (v := v)

theorem mv_pres_read_l :
    Mv_pres_formula_d I ω M.code M.carrier M.rel P.carrier P.order ↔ P.preserves_d := by
  simp only [Mv_pres_formula_d, Mv_poset_m.preserves_d, mv_generic_read_l]
  constructor
  · intro h G g
    obtain ⟨⟨d,Y,T,k,hL⟩,u⟩ := h G g
    let L : Mv_code_m I := ⟨d,Y,T,k⟩
    exact ⟨⟨L,(mv_ext_read_l P hM L).mp hL⟩,fun N n =>
      u N.code N.carrier N.rel N.spec ((mv_ext_read_l P hM N).mpr n)⟩
  · intro h G g
    obtain ⟨⟨L,hL⟩,u⟩ := h G g
    exact ⟨⟨L.code,L.carrier,L.rel,L.spec,(mv_ext_read_l P hM L).mpr hL⟩,
      fun d Y T k n => u ⟨d,Y,T,k⟩ ((mv_ext_read_l P hM ⟨d,Y,T,k⟩).mp n)⟩

end YesMetaZFC.SetTheory.Multiverse
