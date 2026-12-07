import YesMetaZFC.SetTheory.Definitional.Language
import YesMetaZFC.Tactic.ObtainDep

/-! # 仅含有限坐标的集合论模式 -/
namespace YesMetaZFC.SetTheory.Definitional
universe u
namespace ClosedFormula
variable {σ : AtomSignature.{u}}

/-- 闭合证据排除具名自由变量，直接返回实际绑定下标。 -/
def index {d} : (t : Term d) → t.freeSupport = [] → Fin d
  | .bound i, _ => i
  | .free _, h => nomatch h

theorem bound_index {d} (t : Term d) (h : t.freeSupport = []) : Term.bound (index t h) = t := by
  cases t with
  | bound => rfl
  | free => cases h

def slots {c d} (t : TermVector c d) (h : t.FreeClosed) : Vector (Fin d) c :=
  ⟨(List.ofFn (fun i => index (t.get i) (h i))).toArray, by simp only [List.size_toArray, List.length_ofFn]⟩

theorem slots_at {c d} (t : TermVector c d) (h : t.FreeClosed) (i : Fin c) :
    Term.bound ((slots t h).get i) = t.get i := by
  simp only [slots, Vector.get, List.getElem_toArray, List.getElem_ofFn]
  exact bound_index _ _

private theorem termVector_ext {c d} {a b : TermVector c d} (e : ∀ i, a.get i = b.get i) : a = b := by
  obtain_dep ⟨a, ha⟩ := a
  obtain_dep ⟨b, hb⟩ := b
  apply (TermVector.mk.injEq ..).mpr
  exact Array.ext (ha.trans hb.symm) (fun i hi _ => e ⟨i, ha ▸ hi⟩)

theorem terms_slots {c d} (t : TermVector c d) (h : t.FreeClosed) : TermVector.of_slots (slots t h) = t := by
  exact termVector_ext fun i => (TermVector.get_of_slots _ i).trans (slots_at t h i)

theorem slots_terms {c d} (v : Vector (Fin d) c) (h : (TermVector.of_slots v).FreeClosed) : slots (TermVector.of_slots v) h = v :=
  Vector.ext fun i hi => Term.bound.inj ((slots_at (TermVector.of_slots v) h ⟨i,hi⟩).trans (TermVector.get_of_slots v _))

def erase {k d} (p : ClosedFormula σ k d) : Formula σ .named k d :=
  match p with
  | .falsum => .falsum
  | .truth => .truth
  | .mem i j => .mem (.bound i) (.bound j)
  | .atom r hr v => .atom r hr (TermVector.of_slots v)
  | .neg p => .neg (erase p)
  | .conj p q => .conj (erase p) (erase q)
  | .disj p q => .disj (erase p) (erase q)
  | .imp p q => .imp (erase p) (erase q)
  | .iff p q => .iff (erase p) (erase q)
  | .forallE p => .forallE (erase p)
  | .existsE p => .existsE (erase p)

@[simp] theorem closed {k d} (p : ClosedFormula σ k d) : (erase p).FreeClosed := by
  induction p with
  | falsum | truth => trivial
  | mem => exact ⟨rfl,rfl⟩
  | atom r hr v =>
    intro i
    rw [TermVector.get_of_slots]
    rfl
  | neg _ h | forallE _ h | existsE _ h => exact h
  | conj _ _ h j | disj _ _ h j | imp _ _ h j | iff _ _ h j => exact ⟨h,j⟩

def of_open {k d} (p : Formula σ .named k d) (h : p.FreeClosed := by simp -implicitDefEqProofs [_root_.YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]) : ClosedFormula σ k d :=
  match p with
  | .falsum => .falsum
  | .truth => .truth
  | .mem a b => .mem (index a h.1) (index b h.2)
  | .atom r hr t => .atom r hr (slots t h)
  | .neg p => .neg (of_open p h)
  | .conj p q => .conj (of_open p h.1) (of_open q h.2)
  | .disj p q => .disj (of_open p h.1) (of_open q h.2)
  | .imp p q => .imp (of_open p h.1) (of_open q h.2)
  | .iff p q => .iff (of_open p h.1) (of_open q h.2)
  | .forallE p => .forallE (of_open p h)
  | .existsE p => .existsE (of_open p h)

/-- 按构造子恢复同一个旧公式，包括原子的参数顺序。 -/
@[simp] theorem erase_of_open {k d} (p : Formula σ .named k d) (h : p.FreeClosed) : erase (of_open p h) = p := by
  induction p <;> simp only [of_open, erase, terms_slots, bound_index, *]

theorem of_open_erase {k d} (p : ClosedFormula σ k d) : of_open (erase p) (closed p) = p := by
  induction p <;> simp only [of_open, erase, index, slots_terms, *]

/-- 在闭模式之间，任何逐槽的项代入都是有限坐标重排。 -/
def reindex {k d j} (f : Fin d → Fin j) (p : ClosedFormula σ k d) : ClosedFormula σ k j :=
  match p with
  | .falsum => .falsum
  | .truth => .truth
  | .mem i l => .mem (f i) (f l)
  | .atom r hr v => .atom r hr (v.map f)
  | .neg p => .neg (reindex f p)
  | .conj p q => .conj (reindex f p) (reindex f q)
  | .disj p q => .disj (reindex f p) (reindex f q)
  | .imp p q => .imp (reindex f p) (reindex f q)
  | .iff p q => .iff (reindex f p) (reindex f q)
  | .forallE p => .forallE (reindex (BoundEmbedding.lift f) p)
  | .existsE p => .existsE (reindex (BoundEmbedding.lift f) p)

private theorem terms_map {d j c} (f : Fin d → Fin j) (v : Vector (Fin d) c) :
    TermVector.of_slots (v.map f) = (TermVector.of_slots v).bind (Term.bound ∘ f) := by
  apply termVector_ext
  intro i
  rw [TermVector.get_of_slots, TermVector.get_bind, TermVector.get_of_slots]
  change Term.bound ((v.map f)[i.val]) = Term.bound (f (v.get i))
  rw [Vector.getElem_map]
  rfl

private theorem lift_bound {d j} (f : Fin d → Fin j) :
    Term.liftSubstitution (Term.bound ∘ f) = Term.bound ∘ BoundEmbedding.lift f :=
  funext (Fin.cases rfl fun _ => rfl)

theorem erase_reindex {k d j} (f : Fin d → Fin j) (p : ClosedFormula σ k d) :
    erase (reindex f p) = (erase p).bind (Term.bound ∘ f) := by
  induction p generalizing j <;> simp only [reindex, erase, Formula.bind, Term.bind, Function.comp_apply,
    terms_map, lift_bound, *]

theorem closed_substitution {k d j} (p : ClosedFormula σ k d) (θ : Fin d → Term j)
    (h : ∀ i, (θ i).freeSupport = []) :
    erase (reindex (fun i => index (θ i) (h i)) p) = (erase p).bind θ := by
  rw [erase_reindex]
  exact congrArg (fun f => (erase p).bind f) (funext fun i => bound_index (θ i) (h i))

end ClosedFormula

/-- 将允许自由名字的公式在闭合证据下读入有限坐标模式。 -/
macro "closedₛ " p:term : term => `(ClosedFormula.of_open $p)
macro "closedₛ[" h:term "] " p:term : term => `(ClosedFormula.of_open $p $h)

end YesMetaZFC.SetTheory.Definitional
