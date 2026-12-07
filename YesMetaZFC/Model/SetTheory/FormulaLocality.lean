import YesMetaZFC.Model.SetTheory.DefinitionalSemantics

/-! # 分层原子解释与自由赋值的局部性 -/
namespace YesMetaZFC.SetTheory.Definitional
universe u v
variable {M : Structure.{v}}

theorem Term.closed_env_l {n} (t : Term n) (ht : t.freeSupport = []) {ρ η : Env M n}
    (he : ρ.bound = η.bound) : t.eval ρ = t.eval η := by
  cases t with
  | bound i => exact congrFun he i
  | free i => cases ht

namespace Interpretation
variable {σ : AtomSignature.{u}} {M : Structure.{v}} (I : Interpretation.{u,v} σ)

/-- 只约束当前公式能使用的原子，并固定实际模型。 -/
noncomputable def Atom_local (k : Nat) : Prop :=
  ∀ (r : σ.Symbol), σ.stage r < k → ∀ (t : Fin (σ.arity r) → M.Domain) g h,
    I.atom r t g ↔ I.atom r t h

noncomputable def Closed_local (k : Nat) : Prop :=
  ∀ {d} (p : Formula σ .named k d), p.FreeClosed → ∀ (ρ η : SetTheory.Env M d),
    ρ.bound = η.bound → (Semantics.satisfies I ρ p ↔ Semantics.satisfies I η p)

theorem closed_of_atoms {k} (h : Atom_local (M := M) I k) : Closed_local (M := M) I k := by
  intro d p hp ρ η e
  induction p with
  | falsum | truth => rfl
  | mem a b =>
    simp only [Semantics.satisfies, Term.closed_env_l a hp.1 e, Term.closed_env_l b hp.2 e]
  | atom r hr t =>
    have v : t.eval ρ = t.eval η := funext fun i => Term.closed_env_l (t.get i) (hp i) e
    exact (Iff.of_eq (congrArg (fun a => I.atom r a ρ.free) v)).trans (h r hr _ _ _)
  | neg p ih => exact not_congr (ih hp ρ η e)
  | conj p q ih jh => exact and_congr (ih hp.1 ρ η e) (jh hp.2 ρ η e)
  | disj p q ih jh => exact or_congr (ih hp.1 ρ η e) (jh hp.2 ρ η e)
  | imp p q ih jh => exact imp_congr (ih hp.1 ρ η e) (jh hp.2 ρ η e)
  | iff p q ih jh => exact iff_congr (ih hp.1 ρ η e) (jh hp.2 ρ η e)
  | forallE p ih => exact forall_congr' fun a => ih hp (ρ.push a) (η.push a) (funext (Fin.cases rfl (congrFun e)))
  | existsE p ih => exact exists_congr fun a => ih hp (ρ.push a) (η.push a) (funext (Fin.cases rfl (congrFun e)))

/-- 反向只用一个原子公式，其参数逐一取自绑定坐标。 -/
theorem locality_iff {k} : Closed_local (M := M) I k ↔ Atom_local (M := M) I k := by
  refine ⟨?_, closed_of_atoms I⟩
  intro h r hr t g j
  let v := TermVector.ofFn (fun i : Fin (σ.arity r) => Term.bound i)
  have hc : v.FreeClosed := by intro i; simp [v]
  have huv := h (.atom r hr v) hc ⟨t,g⟩ ⟨t,j⟩ rfl
  have read (f : FreeVarId → M.Domain) : v.eval (⟨t,f⟩ : SetTheory.Env M _) = t := by
    funext i
    change Term.eval _ ((TermVector.ofFn _).get i) = _
    rw [TermVector.get_ofFn]
    rfl
  change I.atom r (v.eval ⟨t,g⟩) g ↔ I.atom r (v.eval ⟨t,j⟩) j at huv
  simpa only [read] using huv

/-- 对分层定义核，低层正文的闭合性足以推出所有可用原子的环境独立性。 -/
theorem kernel_atoms (K : Kernel.{u,v} σ) (he : Extensional M) (k : Nat) :
    Atom_local (M := M) K.interpretation k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r hr t g j
    exact (K.atom_iff r he t g).trans <| ((closed_of_atoms K.interpretation (ih _ hr))
      (K.definitions.body r) (K.definitions.bodyFreeClosed r) ⟨t,g⟩ ⟨t,j⟩ rfl).trans (K.atom_iff r he t j).symm

end Interpretation
end YesMetaZFC.SetTheory.Definitional
