import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.Tactic.ObtainDep

/-! # 关系式取值的原 Tarski–Vaught 判据 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem pc_subset_l (V : M.Domain → N.Domain → Prop)
    (total : ∀ x, ∃ a, V x a)
    (mem : ∀ {x y a b}, V x a → V y b → (M.mem x y ↔ N.mem a b))
    (counter : ∀ {x y a b}, V x a → V y b → (∃ t, N.mem t a ∧ ¬ N.mem t b) →
      ∃ z t, V z t ∧ N.mem t a ∧ ¬ N.mem t b)
    {x y a b} (xa : V x a) (yb : V y b) :
    (∀ t, M.mem t x → M.mem t y) ↔ (∀ t, N.mem t a → N.mem t b) := by
  refine ⟨?_, ?_⟩
  · intro h t ta
    apply Classical.byContradiction
    intro tb
    obtain_dep ⟨z, t', zt, t'a, t'b⟩ := counter xa yb ⟨t, ta, tb⟩
    exact t'b ((mem zt yb).mp (h z ((mem zt xa).mpr t'a)))
  · intro h z zx
    obtain ⟨t, zt⟩ := total z
    exact (mem zt yb).mpr (h t ((mem zt xa).mp zx))

private theorem pc_term_l (V : M.Domain → N.Domain → Prop) {n} (p : Term n) (pc : p.freeSupport = [])
    (ρ : Env M n) (τ : Env N n) (par : ∀ i, V (ρ.bound i) (τ.bound i)) : V (p.eval ρ) (p.eval τ) := by
  cases p with
  | bound i => exact par i
  | free i => cases pc

/-- 只用实际见证回拉而不选择初等映射。子集及外延等同原子亦通过成员反例回拉。 -/
theorem pc_tarski_l (V : M.Domain → N.Domain → Prop)
    (total : ∀ x, ∃ a, V x a)
    (mem : ∀ {x y a b}, V x a → V y b → (M.mem x y ↔ N.mem a b))
    (witness : ∀ {n} (ψ : UnarySchema n) (ρ : Env M n) (τ : Env N n),
      (∀ i, V (ρ.bound i) (τ.bound i)) → (∃ a, ψ.denote τ a) →
        ∃ x a, V x a ∧ ψ.denote τ a)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M n) (τ : Env N n) (par : ∀ i, V (ρ.bound i) (τ.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
  have subset {x y a b} (xa : V x a) (yb : V y b) := pc_subset_l V total mem (by
    intro x y a b xa yb h
    let ψ : UnarySchema 2 := { code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2))) }
    let σ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    let ξ : Env N 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have read v : ψ.denote ξ v ↔ N.mem v a ∧ ¬ N.mem v b := by
      simp only [ψ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff]
      rfl
    obtain_dep ⟨z, t, zt, ht⟩ := witness ψ σ ξ (Fin.cases xa (fun _ => yb)) (h.imp fun t => (read t).mpr)
    exact ⟨z, t, zt, (read t).mp ht⟩) xa yb
  have term := @pc_term_l M N V
  induction φ with
  | falsum => rfl
  | truth => rfl
  | mem s t =>
    exact (Formula.satisfies_mem_iff _ _ _).trans
      ((mem (term s closed.1 ρ τ par) (term t closed.2 ρ τ par)).trans (Formula.satisfies_mem_iff _ _ _).symm)
  | atom r hr ts =>
    have sa := term (ts.get 0) (closed 0) ρ τ par
    have sb := term (ts.get 1) (closed 1) ρ τ par
    cases r
    · simp only [Formula.satisfies_atom_extensionalEq_iff]
      exact ⟨fun h a => ⟨(subset sa sb).mp (fun x hx => (h x).mp hx) a,
        (subset sb sa).mp (fun x hx => (h x).mpr hx) a⟩,
        fun h x => ⟨(subset sa sb).mpr (fun a ha => (h a).mp ha) x,
        (subset sb sa).mpr (fun a ha => (h a).mpr ha) x⟩⟩
    · simpa only [Formula.satisfies_atom_subset_iff] using subset sa sb
  | neg φ ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih closed ρ τ par)
  | conj φ ψ ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | disj φ ψ ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | imp φ ψ ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | iff φ ψ ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨a,xa⟩ := total x
      exact ⟨a,(ih closed (ρ.push x) (τ.push a) (Fin.cases xa par)).mp h⟩
    · intro h
      let ψ : UnarySchema _ := ⟨closedₛ[closed] φ⟩
      have read y : ψ.denote τ y ↔ Formula.satisfies (τ.push y) φ := by simp only [schema_eval, ψ]
      obtain_dep ⟨x,a,xa,ha⟩ := witness ψ ρ τ par (h.imp fun a ha => (read a).mpr ha)
      exact ⟨x,(ih closed (ρ.push x) (τ.push a) (Fin.cases xa par)).mpr ((read a).mp ha)⟩
  | forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro h a
      apply Classical.byContradiction
      intro bad
      let ψ : UnarySchema _ := ⟨.neg (closedₛ[closed] φ)⟩
      have read y : ψ.denote τ y ↔ ¬ Formula.satisfies (τ.push y) φ := by
        simp only [ψ, schema_eval, Definitional.ClosedFormula.erase, Definitional.ClosedFormula.erase_of_open,
          Formula.satisfies_neg_iff]
      obtain_dep ⟨x,b,xb,hb⟩ := witness ψ ρ τ par ⟨a,(read a).mpr bad⟩
      exact (read b).mp hb
        ((ih closed (ρ.push x) (τ.push b) (Fin.cases xb par)).mp (h x))
    · intro h x
      obtain ⟨a,xa⟩ := total x
      exact (ih closed (ρ.push x) (τ.push a) (Fin.cases xa par)).mpr (h a)

/-- 有界 Tarski–Vaught 判据只回拉有界式的见证，包括两个集合原子的成员反例。 -/
theorem pc_tarski_delta_l (V : M.Domain → N.Domain → Prop)
    (total : ∀ x, ∃ a, V x a)
    (mem : ∀ {x y a b}, V x a → V y b → (M.mem x y ↔ N.mem a b))
    (witness : ∀ {n} {ψ : Formula 1 (n+1)}, ψ.IsDelta0 → ψ.FreeClosed → ∀ (ρ : Env M n) (τ : Env N n),
      (∀ i, V (ρ.bound i) (τ.bound i)) → (∃ a, Formula.satisfies (τ.push a) ψ) →
        ∃ x a, V x a ∧ Formula.satisfies (τ.push a) ψ)
    {n} {p : Formula 1 n} (hp : p.IsDelta0) (closed : p.FreeClosed)
    (ρ : Env M n) (τ : Env N n) (par : ∀ i, V (ρ.bound i) (τ.bound i)) :
    Formula.satisfies ρ p ↔ Formula.satisfies τ p := by
  have subset {x y a b} (xa : V x a) (yb : V y b) := pc_subset_l V total mem (by
    intro x y a b xa yb h
    let σ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    let ξ : Env N 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    let ψ : Formula 1 3 := .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2)))
    have read t : Formula.satisfies (ξ.push t) ψ ↔ N.mem t a ∧ ¬ N.mem t b := by
      simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff]
      rfl
    obtain_dep ⟨z, t, zt, ht⟩ := witness (ψ := ψ) (.conj (.mem ..) (.neg (.mem ..))) ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      σ ξ (Fin.cases xa (fun _ => yb)) (h.imp fun t => (read t).mpr)
    exact ⟨z, t, zt, (read t).mp ht⟩) xa yb
  have term := @pc_term_l M N V
  induction hp with
  | falsum => rfl
  | truth => rfl
  | mem s t =>
    simpa only [Formula.satisfies_mem_iff] using (mem (term s closed.1 ρ τ par) (term t closed.2 ρ τ par))
  | atom r hr ts =>
    have a := term (ts.get 0) (closed 0) ρ τ par
    have b := term (ts.get 1) (closed 1) ρ τ par
    cases r
    · simp only [Formula.satisfies_atom_extensionalEq_iff]
      exact ⟨fun h z => ⟨(subset a b).mp (fun x hx => (h x).mp hx) z,
        (subset b a).mp (fun x hx => (h x).mpr hx) z⟩,
        fun h z => ⟨(subset a b).mpr (fun x hx => (h x).mp hx) z,
          (subset b a).mpr (fun x hx => (h x).mpr hx) z⟩⟩
    · simpa only [Formula.satisfies_atom_subset_iff] using subset a b
  | neg h ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih closed ρ τ par)
  | conj h g ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | disj h g ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | imp h g ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | iff h g ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih closed.1 ρ τ par) (jh closed.2 ρ τ par)
  | @existsMem n s p hp ih =>
    obtain ⟨cs, cp⟩ := (Formula.existsMem_freeClosed s p).mp closed
    have rel := term s cs ρ τ par
    rw [Formula.satisfies_existsMem_iff, Formula.satisfies_existsMem_iff]
    constructor
    · rintro ⟨x, hx, hx'⟩
      obtain ⟨a, xa⟩ := total x
      exact ⟨a, (mem xa rel).mp hx, (ih cp (ρ.push x) (τ.push a) (Fin.cases xa par)).mp hx'⟩
    · intro h
      let q : Formula 1 (n+1) := .conj (.mem .newest s.weaken) p
      have sat a : Formula.satisfies (τ.push a) q ↔ N.mem a (s.eval τ) ∧ Formula.satisfies (τ.push a) p := by
        simp only [q, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_weaken,
          Definitional.Term.eval_newest]
      obtain_dep ⟨x, a, xa, ha⟩ := witness (ψ := q) (.conj (.mem ..) hp)
        ⟨⟨rfl, by simpa using cs⟩, cp⟩ ρ τ par (h.imp fun a => (sat a).mpr)
      exact ⟨x, (mem xa rel).mpr ((sat a).mp ha).1,
        (ih cp (ρ.push x) (τ.push a) (Fin.cases xa par)).mpr ((sat a).mp ha).2⟩
  | @forallMem n s p hp ih =>
    obtain ⟨cs, cp⟩ := (Formula.forallMem_freeClosed s p).mp closed
    have rel := term s cs ρ τ par
    rw [Formula.satisfies_forallMem_iff, Formula.satisfies_forallMem_iff]
    constructor
    · intro h a ha
      apply Classical.byContradiction
      intro bad
      let q : Formula 1 (n+1) := .conj (.mem .newest s.weaken) (.neg p)
      have sat a : Formula.satisfies (τ.push a) q ↔ N.mem a (s.eval τ) ∧ ¬ Formula.satisfies (τ.push a) p := by
        simp only [q, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
          Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      obtain_dep ⟨x, b, xb, hb⟩ := witness (ψ := q) (.conj (.mem ..) (.neg hp))
        ⟨⟨rfl, by simpa using cs⟩, cp⟩ ρ τ par ⟨a, (sat a).mpr ⟨ha, bad⟩⟩
      exact ((sat b).mp hb).2 ((ih cp (ρ.push x) (τ.push b) (Fin.cases xb par)).mp (h x ((mem xb rel).mpr ((sat b).mp hb).1)))
    · intro h x hx
      obtain ⟨a, xa⟩ := total x
      exact (ih cp (ρ.push x) (τ.push a) (Fin.cases xa par)).mpr (h a ((mem xa rel).mp hx))

end YesMetaZFC.SetTheory
