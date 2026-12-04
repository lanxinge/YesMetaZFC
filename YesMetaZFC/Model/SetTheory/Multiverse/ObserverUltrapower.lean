import YesMetaZFC.Model.SetTheory.Multiverse.ObserverSetForcing
import YesMetaZFC.Model.SetTheory.Multiverse.UltrapowerCopy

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
      obtain ⟨x,hx,y,hy,s,t,p⟩ := r i.val i.property hi
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,(entry i _ _).mp s,(entry i _ _).mp t,(h _ _).mp p⟩
    · rintro ⟨A,hA,r⟩
      refine ⟨A.val,A.property,hA,fun i hi ia => ?_⟩
      obtain ⟨x,y,s,t,p⟩ := r ⟨i,hi⟩ ia
      exact ⟨x.val,x.property,y.val,y.property,(entry ⟨i,hi⟩ _ _).mpr s,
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
      obtain ⟨x,hx,p⟩ := total s.graph.val s.graph.property ((rep s.graph).mpr ⟨s.function,s.domain⟩)
      exact ⟨⟨x,hx⟩,p⟩
    · intro x
      obtain ⟨s,hs,h,p⟩ := onto x.val x.property
      exact ⟨decode s hs h,p⟩
    · intro s t x y sx ty
      obtain ⟨a,b⟩ := atoms s.graph.val s.graph.property t.graph.val t.graph.property
        ((rep _).mpr ⟨s.function,s.domain⟩) ((rep _).mpr ⟨t.function,t.domain⟩)
        x.val x.property y.val y.property sx ty
      exact ⟨Subtype.ext_iff.trans (a.trans (mv_nu_atom_read_l B.pair_l M Z U s t false)),
        b.trans (mv_nu_atom_read_l B.pair_l M Z U s t true)⟩
  · rintro ⟨u,h⟩
    refine ⟨(mv_ultrafilter_at_read_l B.pair_l M D U).mpr u,?_,?_,?_⟩
    · intro s hs r
      obtain ⟨x,p⟩ := h.total (decode s hs r)
      exact ⟨x.val,x.property,p⟩
    · intro x hx
      obtain ⟨s,p⟩ := h.onto ⟨x,hx⟩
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
