import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 带谓词 Σ₁ 公式的实参替换

纯隶属翻译与变量替换交换。核验名字的有界矩阵可移到存在前缀内部，
从而在同一个 Σ₁ 查询中先解码实际参数，再读原公式。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

private theorem pr_bind_comp_l {a n m l : Nat} (p : Formula a n) (s : Fin n → Term m) (t : Fin m → Term l) :
    (p.bind s).bind t = p.bind (fun j => (s j).bind t) := by
  induction p generalizing m l with
  | falsum | truth => rfl
  | mem x y => cases x <;> cases y <;> rfl
  | atom r h args =>
    apply congrArg (Definitional.Formula.atom r h)
    apply (Definitional.TermVector.mk.injEq ..).mpr
    apply Array.ext
    · exact ((args.bind s).bind t).size_eq.trans (args.bind (fun j => (s j).bind t)).size_eq.symm
    · intro j hj hj'
      let i : Fin _ := ⟨j,((args.bind s).bind t).size_eq ▸ hj⟩
      change (((args.bind s).bind t) i) = ((args.bind (fun j => (s j).bind t)) i)
      simp only [Definitional.TermVector.get_bind]
      cases args i <;> rfl
  | neg p ih => exact congrArg Definitional.Formula.neg (ih s t)
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    simp only [Definitional.Formula.bind,ih,jh]
  | forallE p ih | existsE p ih =>
    simp only [Definitional.Formula.bind,ih]
    have eq : (fun j => (Term.liftSubstitution s j).bind (Term.liftSubstitution t)) =
        Term.liftSubstitution (fun j => (s j).bind t) := by
      funext j
      refine Fin.cases rfl (fun i => ?_) j
      change ((s i).weaken).bind (Term.liftSubstitution t) = ((s i).bind t).weaken
      cases s i <;> rfl
    rw [eq]

private theorem pr_source_bind_l {a n m : Nat} (p : Formula a n) (s : Fin n → Term m) :
    source_core_l (p.bind s) = (source_core_l p).bind s := by
  induction p generalizing m <;> simp only [source_core_l,Definitional.Formula.bind, *]
  case atom r h v => simp only [pr_bind_comp_l,Definitional.TermVector.get_bind]

private theorem pr_trace_bind_l {n m : Nat} (p : Formula 0 n) (s : Fin n → Term m) :
    spred_core_l (p.bind s) = (spred_core_l p).bind s := by
  induction p generalizing m <;> simp only [spred_core_l,Definitional.Formula.bind, *]
  case atom r h v => have h : (0 : Nat) < 0 := h; omega

theorem Pr_delta_d.bind_l {n m} {φ : Formula 1 n} (h : Pr_delta_d φ) (s : Fin n → Term m) :
    Pr_delta_d (φ.bind s) := by
  induction h generalizing m with
  | pure h => rw [pr_base_m,← pr_trace_bind_l,← pr_source_bind_l]; exact .pure (h.bind_l s)
  | predicate x => exact .predicate (x.bind s)
  | member x y => exact .member (x.bind s) (y.bind s)
  | neg h ih => exact .neg (ih s)
  | conj h g ih jh => exact .conj (ih s) (jh s)
  | disj h g ih jh => exact .disj (ih s) (jh s)
  | imp h g ih jh => exact .imp (ih s) (jh s)
  | iff h g ih jh => exact .iff (ih s) (jh s)
  | all x h ih =>
    have e : x.weaken.bind (Term.liftSubstitution s) = (x.bind s).weaken := by cases x <;> rfl
    simpa only [pr_all_m,pr_mem_m,Definitional.Formula.bind,e] using!
      (Pr_delta_d.all (x.bind s) (ih (Term.liftSubstitution s)))
  | some x h ih =>
    have e : x.weaken.bind (Term.liftSubstitution s) = (x.bind s).weaken := by cases x <;> rfl
    simpa only [pr_some_m,pr_mem_m,Definitional.Formula.bind,e] using!
      (Pr_delta_d.some (x.bind s) (ih (Term.liftSubstitution s)))

theorem Pr_sigma1_d.bind_l {n m} {φ : Formula 1 n} (h : Pr_sigma1_d φ) (s : Fin n → Term m) :
    Pr_sigma1_d (φ.bind s) := by
  induction h generalizing m with
  | bounded h => exact .bounded (h.bind_l s)
  | existsE h ih => exact .existsE (ih (Term.liftSubstitution s))

theorem Pr_delta_d.rb_conj_l {n d} {φ : Fin n → Formula 1 d} (h : ∀ i, Pr_delta_d (φ i)) : Pr_delta_d (rb_conj_m φ) := by
  induction n with
  | zero =>
    simpa only [rb_conj_m,pr_base_m,source_core_l,spred_core_l] using
      (Pr_delta_d.pure (.truth : Formula.IsDelta0 (.truth : Formula 1 d)))
  | succ n ih => exact .conj (h 0) (ih (fun i => h i.succ))

/-- 有界前提移入存在前缀后，保持和原合取同样的真值。 -/
theorem pr_s1_guard_l {n} {a φ : Formula 1 n} (ha : Pr_delta_d a) (ca : a.FreeClosed)
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) : ∃ ψ : Formula 1 n, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ ψ ↔ Formula.satisfies ρ a ∧ Formula.satisfies ρ φ := by
  induction hf with
  | bounded h => exact ⟨.conj a _,.bounded (.conj ha h),⟨ca,cf⟩,fun _ => Formula.satisfies_conj_iff ..⟩
  | @existsE n φ h ih =>
    obtain ⟨ψ,hψ,cψ,read⟩ := ih (a := a.weaken) (ha.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken a).mpr ca) cf
    refine ⟨.existsE ψ,.existsE hψ,cψ,fun ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have test x : Formula.satisfies (ρ.push x) ψ ↔ Formula.satisfies ρ a ∧ Formula.satisfies (ρ.push x) φ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    exact ⟨fun ⟨x,hx⟩ => let q := (test x).mp hx; ⟨q.1,x,q.2⟩,
      fun ⟨ha,x,hx⟩ => ⟨x,(test x).mpr ⟨ha,hx⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
