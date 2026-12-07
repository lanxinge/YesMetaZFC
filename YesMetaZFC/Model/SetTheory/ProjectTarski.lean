import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.Tactic.ObtainDep

/-! # 关系式取值的原 Tarski–Vaught 判据 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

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
  have subset {x y a b} (xa : V x a) (yb : V y b) :
      (∀ t, M.mem t x → M.mem t y) ↔ (∀ p, N.mem p a → N.mem p b) := by
    refine ⟨?_,?_⟩
    · intro h p pa
      by_cases pb : N.mem p b
      · exact pb
      · let ψ : UnarySchema 2 := { code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2))) }
        let σ : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
        let ξ : Env N 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
        have read v : ψ.denote ξ v ↔ N.mem v a ∧ ¬N.mem v b := by
          simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff]
          rfl
        obtain_dep ⟨t,v,tv,hv⟩ := witness ψ σ ξ (Fin.cases xa (fun _ => yb)) ⟨p,(read p).mpr ⟨pa,pb⟩⟩
        have v' := (read v).mp hv
        exact (v'.2 ((mem tv yb).mp (h t ((mem tv xa).mpr v'.1)))).elim
    · intro h t tx
      obtain ⟨c,tc⟩ := total t
      exact (mem tc yb).mpr (h c ((mem tc xa).mp tx))
  have term {n} (p : Term n) (pc : p.freeSupport = []) (ρ : Env M n) (τ : Env N n)
      (par : ∀ i, V (ρ.bound i) (τ.bound i)) : V (p.eval ρ) (p.eval τ) := by
    cases p with
    | bound i => exact par i
    | free i => cases pc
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

end YesMetaZFC.SetTheory
