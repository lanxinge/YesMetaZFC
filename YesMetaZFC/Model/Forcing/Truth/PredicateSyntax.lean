import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.Model.Forcing.Truth.Truth
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 带一元谓词的力迫翻译

原子等号解释为实际相等。谓词的条件截面由带谓词地面结构读取，
纯隶属、原子力迫、名字与偏序仍调用原语法。 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.LargeCardinal
universe u v

inductive Pf_atom where
  | equal

@[reducible] noncomputable def pf_signature : Definitional.AtomSignature where
  Symbol := Pf_atom
  arity := fun _ => 2
  stage := fun _ => 0
  maxStage := 1
  stage_lt_maxStage := fun _ => by decide

noncomputable abbrev Pf_formula (n : Nat) := Definitional.Formula pf_signature .named 1 n

noncomputable def pf_equal_m {n} (s t : Term n) : Pf_formula n := .atom .equal (by decide) (Formula.pairArguments s t)

noncomputable def pf_interpret_l : Definitional.Interpretation.{0,u} pf_signature where
  atom _ v _ := v 0 = v 1

noncomputable abbrev Pf_sat_d {M : Structure.{u}} {n} (ρ : Env M n) (φ : Pf_formula n) : Prop :=
  Definitional.Semantics.satisfies pf_interpret_l ρ φ

/-- 用同一对角线编码解释纯隶属和集合谓词。 -/
noncomputable def pf_expand_l (M : Structure.{u}) (P : M.Domain → Prop) : Structure.{u} where
  Domain := M.Domain
  nonempty := M.nonempty
  mem x y := M.mem x y ∨ x = y ∧ P x

/-- 带谓词语义沿实际关系同构保持，等号使用同构的单射性。 -/
theorem pf_sat_image_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (onto : Function.Surjective e)
    (mem : ∀ a b, M.mem a b ↔ N.mem (e a) (e b)) {n} (φ : Pf_formula n) (ρ : Env M n) :
    Pf_sat_d ρ φ ↔ Pf_sat_d (image_env_l e ρ) φ := by
  induction φ <;> simp only [Pf_sat_d,Definitional.Semantics.satisfies]
  case mem a b =>
    exact (mem (a.eval ρ) (b.eval ρ)).trans (by rw [eval_image_env_l,eval_image_env_l])
  case atom a h ts =>
    cases a
    change (ts 0).eval ρ = (ts 1).eval ρ ↔ (ts 0).eval (image_env_l e ρ) = (ts 1).eval (image_env_l e ρ)
    rw [eval_image_env_l,eval_image_env_l]
    exact ⟨congrArg e,fun h => ei h⟩
  case neg φ ih => exact not_congr (ih ρ)
  case conj φ ψ ih jh => exact and_congr (ih ρ) (jh ρ)
  case disj φ ψ ih jh => exact or_congr (ih ρ) (jh ρ)
  case imp φ ψ ih jh => exact imp_congr (ih ρ) (jh ρ)
  case iff φ ψ ih jh => exact iff_congr (ih ρ) (jh ρ)
  case forallE φ ih =>
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      simpa only [image_env_push_l] using (ih (ρ.push x)).mp (h x)
    · intro h x
      exact (ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h (e x))
  case existsE φ ih =>
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x,by simpa only [image_env_push_l] using (ih (ρ.push x)).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,(ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using hy)⟩

noncomputable def pf_pure_m {n} (φ : Formula 1 n) : Formula 1 n := spred_core_l (source_core_l φ)

theorem pf_pure_closed_l {n} (φ : Formula 1 n) (h : φ.FreeClosed) : (pf_pure_m φ).FreeClosed :=
  spred_core_closed_l _ (source_core_closed_l φ h)

noncomputable def pf_neg_m {n} (φ : Formula 1 (n+5)) : Formula 1 (n+5) :=
  .forallE (.imp (pf_pure_m (below_m (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)))
    (.neg (φ.rename (BoundEmbedding.unaryUnderOne (parameterCount := n+4)))))

@[simp] theorem pf_neg_closed_l {n} (φ : Formula 1 (n+5)) (h : φ.FreeClosed) : (pf_neg_m φ).FreeClosed :=
  ⟨pf_pure_closed_l _ (by simp -implicitDefEqProofs), (Definitional.Formula.freeClosed_rename _ _).mpr h⟩

noncomputable def pf_scope_l {n} : Fin (n+6) → Fin (n+6) :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 5 (Fin.cases 0
    (fun i => ⟨i.val+6,by omega⟩))))))

noncomputable def pf_all_m {n} (φ : Formula 1 (n+6)) : Formula 1 (n+5) :=
  .forallE (.imp (pf_pure_m (name_m (.bound 4) .newest)) (φ.rename pf_scope_l))

noncomputable def pf_some_m {n} (φ : Formula 1 (n+6)) : Formula 1 (n+5) :=
  .existsE (.conj (pf_pure_m (name_m (.bound 4) .newest)) (φ.rename pf_scope_l))

@[simp] theorem pf_all_closed_l {n} (φ : Formula 1 (n+6)) (h : φ.FreeClosed) : (pf_all_m φ).FreeClosed :=
  ⟨pf_pure_closed_l _ (by simp -implicitDefEqProofs), (Definitional.Formula.freeClosed_rename _ _).mpr h⟩

@[simp] theorem pf_some_closed_l {n} (φ : Formula 1 (n+6)) (h : φ.FreeClosed) : (pf_some_m φ).FreeClosed :=
  ⟨pf_pure_closed_l _ (by simp -implicitDefEqProofs), (Definitional.Formula.freeClosed_rename _ _).mpr h⟩

noncomputable def pf_tag_m {n} (t : Term n) : Formula 1 (n+5) :=
  wd_budget_m (.bound 4) (t.weaken.rename param_shift_l) .newest

theorem pf_tag_closed_l {n} (t : Term n) (h : t.freeSupport = []) : (pf_tag_m t).FreeClosed :=
  wd_budget_m_freeClosed _ _ _ rfl (by simpa using h) rfl

noncomputable def pf_imp_m {n} (φ ψ : Formula 1 (n+5)) : Formula 1 (n+5) := pf_neg_m (.conj φ (pf_neg_m ψ))
noncomputable def pf_or_m {n} (φ ψ : Formula 1 (n+5)) : Formula 1 (n+5) :=
  pf_neg_m (.conj (pf_neg_m φ) (pf_neg_m ψ))
noncomputable def pf_mem_m {n} (s t : Term n) : Formula 1 (n+5) :=
  pf_or_m (pf_pure_m (mem_code_m s.weaken t.weaken))
    (.conj (pf_pure_m (eq_code_m s.weaken t.weaken)) (pf_neg_m (pf_neg_m (pf_tag_m s))))

noncomputable def pf_force_m : {n : Nat} → Pf_formula n → Formula 1 (n+5)
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => pf_mem_m s t
  | _, .atom .equal _ ts => pf_pure_m (eq_code_m (ts 0).weaken (ts 1).weaken)
  | _, .neg φ => pf_neg_m (pf_force_m φ)
  | _, .conj φ ψ => .conj (pf_force_m φ) (pf_force_m ψ)
  | _, .disj φ ψ => pf_or_m (pf_force_m φ) (pf_force_m ψ)
  | _, .imp φ ψ => pf_imp_m (pf_force_m φ) (pf_force_m ψ)
  | _, .iff φ ψ => .conj (pf_imp_m (pf_force_m φ) (pf_force_m ψ)) (pf_imp_m (pf_force_m ψ) (pf_force_m φ))
  | _, .forallE φ => pf_all_m (pf_force_m φ)
  | _, .existsE φ => pf_neg_m (pf_all_m (pf_neg_m (pf_force_m φ)))

theorem pf_force_closed_l {n} (φ : Pf_formula n) (h : φ.FreeClosed) : (pf_force_m φ).FreeClosed := by
  induction φ <;> simp only [pf_force_m,pf_mem_m,pf_imp_m,pf_or_m,Definitional.Formula.FreeClosed] at *
  case mem s t =>
    have hs : s.weaken.freeSupport = [] := by simpa using h.1
    have ht : t.weaken.freeSupport = [] := by simpa using h.2
    exact pf_neg_closed_l _ ⟨pf_neg_closed_l _ (pf_pure_closed_l _ (mem_code_m_freeClosed _ _ hs ht)),
      pf_neg_closed_l _ ⟨pf_pure_closed_l _ (eq_code_m_freeClosed _ _ hs ht),
        pf_neg_closed_l _ (pf_neg_closed_l _ (pf_tag_closed_l _ h.1))⟩⟩
  case atom a _ ts =>
    cases a
    exact pf_pure_closed_l _ (eq_code_m_freeClosed _ _ (by simpa using h 0) (by simpa using h 1))
  case neg φ ih => exact pf_neg_closed_l _ (ih h)
  case conj φ ψ ih jh => exact ⟨ih h.1,jh h.2⟩
  case disj φ ψ ih jh => exact pf_neg_closed_l _ ⟨pf_neg_closed_l _ (ih h.1),pf_neg_closed_l _ (jh h.2)⟩
  case imp φ ψ ih jh => exact pf_neg_closed_l _ ⟨ih h.1,pf_neg_closed_l _ (jh h.2)⟩
  case iff φ ψ ih jh =>
    exact ⟨pf_neg_closed_l _ ⟨ih h.1,pf_neg_closed_l _ (jh h.2)⟩,pf_neg_closed_l _ ⟨jh h.2,pf_neg_closed_l _ (ih h.1)⟩⟩
  case forallE φ ih => exact pf_all_closed_l _ (ih h)
  case existsE φ ih => exact pf_neg_closed_l _ (pf_all_closed_l _ (pf_neg_closed_l _ (ih h)))

end YesMetaZFC.Model.Forcing.Internal
