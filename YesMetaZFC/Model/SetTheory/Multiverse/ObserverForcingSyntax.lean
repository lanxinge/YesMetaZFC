import YesMetaZFC.Model.SetTheory.Multiverse.Forcing
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 观察背景中的类力迫公式

用同一个一阶公式读取偏序、泛型和名字求值。公式量化背景的全部内部码，
所以它可以沿初等性传递到非标准观察者。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.Forcing.Internal Surface
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

variable (n : Nat) in
set_predicate Mv_holds_formula_d[n] / mv_holds_m[n] (ω c X q a v:n) in H using I, E :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, X) ∧
    (⋀ᶠ k : n, ∀ i, num_sat_l[k.val] (i) → Formula.satisfies_orderedPairMem_iff(i, v[k], f)) ∧
    (∀ i ∈ ω, (⋀ᶠ k : n, ¬ num_sat_l[k.val] (i)) → Formula.satisfies_orderedPairMem_iff(i, a, f)) ∧
    satisfies_sat_l(ω, c, q, f)⟫

theorem mv_holds_read_l (M : Mv_code_m I) {n} (ω q a : H.Domain) (v : Fin n → H.Domain) :
    Mv_holds_formula_d I n ω M.code M.carrier q a v ↔
      M.holds_d ω q a (List.ofFn v) := by
  let e : Fin (List.ofFn v).length → Fin n := Fin.cast List.length_ofFn
  let g : Fin n → Fin (List.ofFn v).length := Fin.cast List.length_ofFn.symm
  have row k : (List.ofFn v).get k = v (e k) := by
    simp only [e, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have eg k : e (g k) = k := Fin.ext rfl
  constructor
  · rintro ⟨f,h,p,d,s⟩
    exact ⟨f,h,fun k i hk => (row k).symm ▸ p (e k) i hk,
      fun i hi hn => d i hi (fun k => hn (g k)),s⟩
  · rintro ⟨f,h,p,d,s⟩
    exact ⟨f,h,fun k i hk => eg k ▸ row (g k) ▸ p (g k) i hk,
      fun i hi hn => d i hi (fun k => hn (e k)),s⟩

set_predicate Mv_def_formula_d / mv_def_m (ω c X A) in H using I, E :=
  ⟪∃ q a, (∃ n F r, sformula_sat_l(ω, q, n, F, r)) ∧ a ∈ X ∧
    (∀ x, x ∈ A ↔ x ∈ X ∧ Mv_holds_formula_d(ω, c, X, q, a, rowₛ[x,a]))⟫

set_predicate Mv_defrel_formula_d / mv_defrel_m (ω c X R) in H using I, E :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    (∃ q a, (∃ n F r, sformula_sat_l(ω, q, n, F, r)) ∧ a ∈ X ∧
      (∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, R) ↔
        x ∈ X ∧ y ∈ X ∧ Mv_holds_formula_d(ω, c, X, q, a, rowₛ[x,y,a])))⟫

theorem mv_def_read_l (M : Mv_code_m I) {ω A} :
    Mv_def_formula_d I ω M.code M.carrier A ↔ M.defines_d ω A := by
  simp only [Mv_def_formula_d, Mv_code_m.defines_d, Mv_code_m.formula_d, mv_holds_read_l]
  rfl

theorem mv_defrel_read_l (M : Mv_code_m I) {ω R} :
    Mv_defrel_formula_d I ω M.code M.carrier R ↔ M.defines_rel_d ω R := by
  simp only [Mv_defrel_formula_d, Mv_code_m.defines_rel_d, Mv_code_m.formula_d, mv_holds_read_l]
  rfl

set_predicate Mv_poset_formula_d / mv_poset_m (ω c X P S) in H using I, E :=
  ⟪Mv_def_formula_d(ω, c, X, P) ∧ Mv_defrel_formula_d(ω, c, X, S) ∧
    (∃ p, p ∈ P) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p, q, S) → p ∈ P ∧ q ∈ P) ∧
    (∀ p ∈ P, Formula.satisfies_orderedPairMem_iff(p, p, S)) ∧
    (∀ p q r, Formula.satisfies_orderedPairMem_iff(p, q, S) →
      Formula.satisfies_orderedPairMem_iff(q, r, S) → Formula.satisfies_orderedPairMem_iff(p, r, S))⟫

set_predicate Mv_generic_formula_d / mv_generic_m (ω c X P S G) in H using I, E :=
  ⟪(∀ p ∈ G, p ∈ P) ∧ (∃ p, p ∈ G) ∧
    (∀ p q, p ∈ G → Formula.satisfies_orderedPairMem_iff(p, q, S) → q ∈ G) ∧
    (∀ p q, p ∈ G → q ∈ G → ∃ r ∈ G, Formula.satisfies_orderedPairMem_iff(r, p, S) ∧
      Formula.satisfies_orderedPairMem_iff(r, q, S)) ∧
    (∀ D, Mv_def_formula_d(ω, c, X, D) → (∀ p ∈ D, p ∈ P) →
      (∀ p ∈ P, ∃ q ∈ D, Formula.satisfies_orderedPairMem_iff(q, p, S)) → ∃ q ∈ G, q ∈ D)⟫

theorem mv_poset_read_l (M : Mv_code_m I) {ω P S} :
    Mv_poset_formula_d I ω M.code M.carrier P S ↔
      ∃ p : Mv_poset_m M ω, p.carrier = P ∧ p.order = S := by
  simp only [Mv_poset_formula_d, mv_def_read_l, mv_defrel_read_l]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨⟨P,S,a,b,c,d,e,f⟩,rfl,rfl⟩,
    fun ⟨⟨_,_,a,b,c,d,e,f⟩,rfl,rfl⟩ => ⟨a,b,c,d,e,f⟩⟩

theorem mv_generic_read_l {M : Mv_code_m I} {ω} (P : Mv_poset_m M ω) {G} :
    Mv_generic_formula_d I ω M.code M.carrier P.carrier P.order G ↔ P.generic_d G := by
  simp only [Mv_generic_formula_d, Mv_poset_m.generic_d, mv_def_read_l]
  rfl

/-- 有载体坐标时，原公式的相对化就是原世界中的求值。 -/
theorem mv_rel_read_l (M : Mv_code_m I) {n} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M.native_l n) :
    Rr_denote_d I M.carrier M.rel φ (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ φ := by
  let τ : Env H n := ⟨fun i => (ρ.bound i).val, fun i => (ρ.free i).val⟩
  let a : Env H (n+2) := (τ.push M.carrier).push M.rel
  let v : Fin n → Term (n+2) := fun i => (.bound i : Term n).weaken.weaken
  have b := rr_rel_anchor_sat_l I ⟨φ,hφ⟩ a (.bound 1) .newest v
  exact b.symm.trans (rr_rel_sat_l I M.spec.2.1 φ hφ ρ a (.bound 1) .newest v rfl rfl (fun _ => rfl))

@[local simp] private theorem mv_rel_formula_closed_l {n d : Nat} (φ : {ψ : Formula 1 n // ψ.FreeClosed})
    (X R : Term d) (v : Fin n → Term d) (hX : X.freeSupport = []) (hR : R.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) : (rr_rel_m kpair_convention_l φ.val X R v).FreeClosed :=
  rr_rel_closed_l _ _ φ.property X R v hX hR hv

variable {n : Nat} (φ : {ψ : Formula 1 n // ψ.FreeClosed}) in
set_predicate Mv_rel_formula_d[φ] / mv_rel_formula_m[φ] (X R v:n) in H using I :=
  ⟪rr_rel_anchor_sat_l[φ] (X,R,v)⟫

theorem mv_rel_formula_read_l (M : Mv_code_m I) {n}
    (φ : {ψ : Formula 1 n // ψ.FreeClosed}) (a : M.native_l.Domain) (v : Fin n → M.native_l.Domain) :
    Mv_rel_formula_d I φ M.carrier M.rel (fun i => (v i).val) ↔ Formula.satisfies ⟨v,fun _ => a⟩ φ.val :=
  mv_rel_read_l I M φ.val φ.property ⟨v,fun _ => a⟩

set_predicate Mv_pair_at_d / mv_pair_at_m (X R e a b) in H using I :=
  ⟪rr_rel_anchor_sat_l[⟨kpair_m (.bound 2) (.bound 1) .newest,
    kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] (X, R, rowₛ[b,a,e])⟫

set_predicate Mv_entry_at_d / mv_entry_at_m (X R a b f) in H using I :=
  ⟪rr_rel_anchor_sat_l[⟨entry_m (.bound 2) (.bound 1) .newest,
    entry_m_freeClosed _ _ _ rfl rfl rfl⟩] (X, R, rowₛ[f,b,a])⟫

set_predicate Mv_check_at_d / mv_check_at_m (X R p a t) in H using I :=
  ⟪rr_rel_anchor_sat_l[⟨check_m (.bound 2) (.bound 1) .newest,
    check_m_freeClosed _ _ _ rfl rfl rfl⟩] (X, R, rowₛ[t,a,p])⟫

/-- 三个赋值坐标逐一取环境元素的底层值。 -/
private theorem mv_val_row_l (M : Mv_code_m I) (a b c : M.native_l.Domain) :
    (fun i => (sp_cons a (sp_cons b (sp_cons c Fin.elim0)) i).val) =
      sp_cons a.val (sp_cons b.val (sp_cons c.val Fin.elim0)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

theorem mv_pair_at_read_l (M : Mv_code_m I) (E' : Extensional M.native_l) (e a b : M.native_l.Domain) :
    Mv_pair_at_d I M.carrier M.rel e.val a.val b.val ↔ KPair_d M.native_l e a b := by
  let ρ : Env M.native_l 3 := ⟨sp_cons b (sp_cons a (sp_cons e Fin.elim0)),fun _ => e⟩
  refine Iff.trans ?_ (kpair_sat_l M.native_l E' ρ (.bound 2) (.bound 1) .newest)
  change Rr_denote_d I M.carrier M.rel (kpair_m (.bound 2) (.bound 1) .newest)
    (sp_cons b.val (sp_cons a.val (sp_cons e.val Fin.elim0))) ↔ _
  rw [← mv_val_row_l I M b a e]
  exact mv_rel_read_l I M _ (kpair_m_freeClosed _ _ _ rfl rfl rfl) ρ

theorem mv_entry_at_read_l (M : Mv_code_m I) (E' : Extensional M.native_l) (a b f : M.native_l.Domain) :
    Mv_entry_at_d I M.carrier M.rel a.val b.val f.val ↔ Entry_d M.native_l a b f := by
  let ρ : Env M.native_l 3 := ⟨sp_cons f (sp_cons b (sp_cons a Fin.elim0)),fun _ => f⟩
  refine Iff.trans ?_ (entry_sat_l M.native_l E' ρ (.bound 2) (.bound 1) .newest)
  change Rr_denote_d I M.carrier M.rel (entry_m (.bound 2) (.bound 1) .newest)
    (sp_cons f.val (sp_cons b.val (sp_cons a.val Fin.elim0))) ↔ _
  rw [← mv_val_row_l I M f b a]
  exact mv_rel_read_l I M _ (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ

theorem mv_check_at_read_l (M : Mv_code_m I) (E' : Extensional M.native_l) (p a t : M.native_l.Domain) :
    Mv_check_at_d I M.carrier M.rel p.val a.val t.val ↔ Check_d M.native_l p a t := by
  let ρ : Env M.native_l 3 := ⟨sp_cons t (sp_cons a (sp_cons p Fin.elim0)),fun _ => t⟩
  refine Iff.trans ?_ (check_sat_l M.native_l E' ρ (.bound 2) (.bound 1) .newest)
  change Rr_denote_d I M.carrier M.rel (check_m (.bound 2) (.bound 1) .newest)
    (sp_cons t.val (sp_cons a.val (sp_cons p.val Fin.elim0))) ↔ _
  rw [← mv_val_row_l I M t a p]
  exact mv_rel_read_l I M _ (check_m_freeClosed _ _ _ rfl rfl rfl) ρ

end YesMetaZFC.SetTheory.Multiverse
