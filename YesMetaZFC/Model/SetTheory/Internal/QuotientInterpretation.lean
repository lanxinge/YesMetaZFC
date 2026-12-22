import YesMetaZFC.Model.SetTheory.Source.Basic
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.Definitional.Project.Predicate

/-! # 通过带参数的名字域解释原一阶公式

译文只取决于名字域公式、成员公式和待译公式。不同名字可以给出同一个值。
先在原语言中展开外延相等和子集，再把量词限制在合法名字上。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v

/-- R 只用于证明译文正确。原结构实际读取的是两个固定元数的公式。 -/
structure Iq_read_d {M : Structure.{u}} {N : Structure.{v}} {k : Nat}
    (D : UnarySchema k) (E : BinarySchema k) (σ : Env M k)
    (R : M.Domain → N.Domain → Prop) : Prop where
  domain : ∀ x, D.denote σ x ↔ ∃ y, R x y
  onto : ∀ y, ∃ x, R x y
  edge : ∀ ⦃x y u v⦄, R x u → R y v → (E.denote σ x y ↔ N.mem u v)

variable {k n d : Nat} (D : UnarySchema k) (E : BinarySchema k)

private theoremₛ iq_core_l (p : Formula 0 n) (cp : p.FreeClosed)
    (a : Fin k → Term d) (w : Fin n → Term d)
    (ca : ∀ i, (a i).freeSupport = []) (cw : ∀ i, (w i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧
      ∀ {M : Structure.{u}} {N : Structure.{v}} {σ : Env M k} {R : M.Domain → N.Domain → Prop},
        Iq_read_d D E σ R → ∀ (ρ : Env M d) (η : Env N n),
          (∀ i, (a i).eval ρ = σ.bound i) → (∀ i, R ((w i).eval ρ) (η.bound i)) →
          (Formula.satisfies ρ q ↔ Definitional.Semantics.satisfies Semantics.interpretation η p) := by
  induction p generalizing d with
  | falsum => exact ⟨.falsum,trivial,fun _ _ _ _ _ => Iff.rfl⟩
  | truth => exact ⟨.truth,trivial,fun _ _ _ _ _ => Iff.rfl⟩
  | atom _ h _ => exact (Nat.lt_irrefl 0 (show 0 < 0 from h)).elim
  | mem s t =>
    cases s with
    | free => cases cp.1
    | bound i =>
      cases t with
      | free => cases cp.2
      | bound j =>
        refine ⟨binary_pred_m E a (w i) (w j),binary_pred_closed_l _ _ _ _ ca (cw i) (cw j),?_⟩
        intro M N σ R h ρ η ha he
        apply (binary_pred_sat_l E ρ a (w i) (w j)).trans
        rw [funext ha]
        exact h.edge (he i) (he j)
  | neg p ih =>
    obtain_dep ⟨q,cq,read⟩ := ih cp a w ca cw
    exact ⟨.neg q,cq,fun h ρ η ha he => not_congr (read h ρ η ha he)⟩
  | conj p r ih jh | disj p r ih jh | imp p r ih jh | iff p r ih jh =>
    obtain_dep ⟨q,cq,read⟩ := ih cp.1 a w ca cw
    obtain_dep ⟨s,cs,read'⟩ := jh cp.2 a w ca cw
    first
    | exact ⟨.conj q s,⟨cq,cs⟩,fun h ρ η ha he => and_congr (read h ρ η ha he) (read' h ρ η ha he)⟩
    | exact ⟨.disj q s,⟨cq,cs⟩,fun h ρ η ha he => or_congr (read h ρ η ha he) (read' h ρ η ha he)⟩
    | exact ⟨.imp q s,⟨cq,cs⟩,fun h ρ η ha he => imp_congr (read h ρ η ha he) (read' h ρ η ha he)⟩
    | exact ⟨.iff q s,⟨cq,cs⟩,fun h ρ η ha he => iff_congr (read h ρ η ha he) (read' h ρ η ha he)⟩
  | existsE p ih | forallE p ih =>
    let e := fun i => (a i).weaken
    have ce i : (e i).freeSupport = [] := by simpa [e] using ca i
    obtain_dep ⟨q,cq,read⟩ := ih cp e (Fin.cases .newest (fun i => (w i).weaken))
      ce (Fin.cases rfl (fun i => by simpa using cw i))
    let g := pred_m D e .newest
    have cg : g.FreeClosed := pred_m_freeClosed _ _ _ ce rfl
    have guard {M : Structure.{u}} {N : Structure.{v}} {σ : Env M k} {R : M.Domain → N.Domain → Prop}
        (h : Iq_read_d D E σ R) (ρ : Env M d) (ha : ∀ i, (a i).eval ρ = σ.bound i) (x : M.Domain) :
        Formula.satisfies (ρ.push x) g ↔ ∃ y, R x y := by
      apply (pred_sat_l M D (ρ.push x) e .newest).trans
      have eq : (fun i => (e i).eval (ρ.push x)) = σ.bound :=
        funext fun i => (Definitional.Term.eval_weaken ρ x (a i)).trans (ha i)
      rw [eq]
      exact h.domain x
    have step {M : Structure.{u}} {N : Structure.{v}} {σ : Env M k} {R : M.Domain → N.Domain → Prop}
        (h : Iq_read_d D E σ R) (ρ : Env M d) (η : Env N _) (ha : ∀ i, (a i).eval ρ = σ.bound i)
        (he : ∀ i, R ((w i).eval ρ) (η.bound i)) {x y} (xy : R x y) :=
      read h (ρ.push x) (η.push y) (fun i => (Definitional.Term.eval_weaken ρ x (a i)).trans (ha i))
        (Fin.cases xy (fun i => by
          change R ((w i).weaken.eval (ρ.push x)) (η.bound i)
          rw [Definitional.Term.eval_weaken]
          exact he i))
    first
    | refine ⟨.existsE (.conj g q),⟨cg,cq⟩,?_⟩
      intro M N σ R h ρ η ha he
      simp only [Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,guard h ρ ha]
      exact ⟨fun ⟨_,⟨y,xy⟩,ok⟩ => ⟨y,(step h ρ η ha he xy).mp ok⟩,fun ⟨y,ok⟩ =>
        (h.onto y).imp fun _ xy => ⟨⟨y,xy⟩,(step h ρ η ha he xy).mpr ok⟩⟩
    | refine ⟨.forallE (.imp g q),⟨cg,cq⟩,?_⟩
      intro M N σ R h ρ η ha he
      simp only [Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,guard h ρ ha]
      exact ⟨fun all y => (h.onto y).elim fun _ xy => (step h ρ η ha he xy).mp (all _ ⟨y,xy⟩),
        fun all x hx => hx.elim fun y xy => (step h ρ η ha he xy).mpr (all y)⟩

/-- 任意带有限参数的一阶公式都有同一参数表上的译文。 -/
theoremₛ iq_translate_l (p : Formula 1 n) (cp : p.FreeClosed)
    (a : Fin k → Term d) (w : Fin n → Term d)
    (ca : ∀ i, (a i).freeSupport = []) (cw : ∀ i, (w i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧
      ∀ {M : Structure.{u}} {N : Structure.{v}} {σ : Env M k} {R : M.Domain → N.Domain → Prop},
        Iq_read_d D E σ R → ∀ (ρ : Env M d) (η : Env N n),
          (∀ i, (a i).eval ρ = σ.bound i) → (∀ i, R ((w i).eval ρ) (η.bound i)) →
          (Formula.satisfies ρ q ↔ Formula.satisfies η p) := by
  obtain_dep ⟨q,cq,read⟩ := iq_core_l.{u,v} D E (source_core_l p) (source_core_closed_l p cp) a w ca cw
  exact ⟨q,cq,fun h ρ η ha he => (read h ρ η ha he).trans (source_core_sat_l p η)⟩

variable {D E}

/-- 参数表固定时，把各自由实参直接作为前 n 个名字代入。 -/
theoremₛ Iq_read_d.truth_l {M : Structure.{u}} {N : Structure.{v}}
    {σ : Env M k} {R : M.Domain → N.Domain → Prop} (h : Iq_read_d D E σ R)
    (p : Formula 1 n) (cp : p.FreeClosed) :
    ∃ q : Formula 1 (k+n), q.FreeClosed ∧
      ∀ (x : Fin n → M.Domain) (η : Env N n), (∀ i, R (x i) (η.bound i)) →
        (Formula.satisfies (rt_push_d σ n x) q ↔ Formula.satisfies η p) := by
  let a : Fin k → Term (k+n) := fun i => .bound ⟨n+i.val,by omega⟩
  let w : Fin n → Term (k+n) := fun i => .bound ⟨i.val,by omega⟩
  obtain_dep ⟨q,cq,read⟩ := iq_translate_l.{u,v} D E p cp a w (fun _ => rfl) (fun _ => rfl)
  refine ⟨q,cq,fun x η names => read h (rt_push_d σ n x) η (rt_push_old_l σ x) ?_⟩
  intro i
  have eq : (w i).eval (rt_push_d σ n x) = x i := rt_push_new_l σ x i
  exact eq.symm ▸ names i

end YesMetaZFC.SetTheory.Internal
