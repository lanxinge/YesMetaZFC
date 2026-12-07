import YesMetaZFC.SetTheory.Definitional.ClosedFormula
import YesMetaZFC.SetTheory.Definitional.Project

/-! # 闭模式在有限赋值上的解释 -/
namespace YesMetaZFC.SetTheory.Definitional.ClosedFormula
universe v

/-- Project 的两个原子都只读参数；闭模式直接在有限赋值上求值。 -/
noncomputable def denote {M : Structure.{v}} {k d} (p : ClosedFormula Project.coreSignature k d) (ρ : Fin d → M.Domain) : Prop :=
  match p with
  | .falsum => False
  | .truth => True
  | .mem i j => M.mem (ρ i) (ρ j)
  | .atom r _ v => Project.Semantics.atom_denote (M := M) r (ρ ∘ v.get)
  | .neg p => ¬ denote (M := M) p ρ
  | .conj p q => denote (M := M) p ρ ∧ denote (M := M) q ρ
  | .disj p q => denote (M := M) p ρ ∨ denote (M := M) q ρ
  | .imp p q => denote (M := M) p ρ → denote (M := M) q ρ
  | .iff p q => denote (M := M) p ρ ↔ denote (M := M) q ρ
  | .forallE p => ∀ x, denote (M := M) p (fin_cases x ρ)
  | .existsE p => ∃ x, denote (M := M) p (fin_cases x ρ)

theorem denote_iff {M : Structure.{v}} {k d} (p : ClosedFormula Project.coreSignature k d) (ρ : SetTheory.Env M d) :
    denote (M := M) p ρ.bound ↔ Semantics.satisfies Project.Semantics.interpretation ρ (erase p) := by
  induction p with
  | falsum | truth | mem => rfl
  | atom r hr v =>
    have vals : (TermVector.of_slots v).eval ρ = fun i => ρ.bound (v.get i) := by
      funext i
      change Term.eval ρ ((TermVector.of_slots v).get i) = _
      rw [TermVector.get_of_slots]
      rfl
    change _ ↔ Project.Semantics.interpretation.atom r ((TermVector.of_slots v).eval ρ) ρ.free
    rw [vals]
    rfl
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => exact or_congr (ih ρ) (jh ρ)
  | imp p q ih jh => exact imp_congr (ih ρ) (jh ρ)
  | iff p q ih jh => exact iff_congr (ih ρ) (jh ρ)
  | forallE p ih => exact forall_congr' fun x => ih (ρ.push x)
  | existsE p ih => exact exists_congr fun x => ih (ρ.push x)

/-- 槽位可接收带名字的开放项。求值只需读取各个实参，适用于任意目标深度。 -/
theorem instantiate_iff {M : Structure.{v}} {k d j} (p : ClosedFormula Project.coreSignature k d)
    (θ : Fin d → Term j) (η : SetTheory.Env M j) :
    Semantics.satisfies Project.Semantics.interpretation η ((erase p).bind θ) ↔
      denote (M := M) p (fun i => (θ i).eval η) :=
  (Semantics.satisfies_bind Project.Semantics.interpretation η θ (erase p)).trans
    (denote_iff p (Env.substitute η θ)).symm

@[simp] theorem denote_of_open {M : Structure.{v}} {k d} (p : Formula Project.coreSignature .named k d)
    (h : p.FreeClosed) (ρ : SetTheory.Env M d) :
    denote (M := M) (of_open p h) ρ.bound ↔ Semantics.satisfies Project.Semantics.interpretation ρ p := by
  simpa only [erase_of_open] using denote_iff (of_open p h) ρ

/-- 在原公式的语义上下文中读取有限坐标。 -/
theorem satisfies_erase {M : Structure.{v}} {d} (p : ClosedFormula Project.coreSignature 1 d)
    (ρ : SetTheory.Env M d) : Project.Formula.satisfies ρ p.erase ↔ denote (M := M) p ρ.bound :=
  (denote_iff p ρ).symm

end YesMetaZFC.SetTheory.Definitional.ClosedFormula
