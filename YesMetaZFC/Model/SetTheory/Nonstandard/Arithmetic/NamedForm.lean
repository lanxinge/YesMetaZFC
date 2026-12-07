import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.PA
import YesMetaZFC.Model.Henkin.Embedding

/-! # 只含有限个名字的集合公式 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic.NamedForm
open Logic FirstOrder HenkinSignature
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
universe u
local notation "Kℒ" => HSignature (HSignature ℒ)
local notation "s₀" => _root_.YesMetaZFC.SetTheory.SetSort.set

/-- 左侧是算术模型的原名字，右侧是后来加入的见证名字。 -/
noncomputable def key_m : (Kℒ).FuncSymbol → Nat ⊕ Nat
  | .base (.witness _ i) => .inl i
  | .witness _ i => .inr i
  | .base (.base f) => nomatch f

noncomputable def value_l (C : Structure.{0,0,0,u} Kℒ) : Nat ⊕ Nat → C.Carrier s₀
  | .inl i => C.funcInterp (.base (.witness s₀ i)) .nil
  | .inr i => C.funcInterp (.witness s₀ i) .nil

private noncomputable def key_var_m {Δ : SortContext ℒ} (k : Nat ⊕ Nat → Variable Δ s₀) :
    (f : (Kℒ).FuncSymbol) → Variable Δ ((Kℒ).funcCodomain f)
  | .base (.witness s i) => match s with | .set => k (.inl i)
  | .witness s i => match s with | .set => k (.inr i)
  | .base (.base f) => nomatch f

private noncomputable def term_m {Γ Δ : SortContext ℒ} (k : Nat ⊕ Nat → Variable Δ s₀)
    {s : (ℒ).SortSymbol} : Term Kℒ Γ [] s → Term ℒ Γ Δ s
  | .bvar v => .bvar v
  | .fvar v => nomatch v
  | .app f _ => .fvar (key_var_m k f)

private noncomputable def term_keys_m {Γ : SortContext ℒ} {s : (ℒ).SortSymbol} : Term Kℒ Γ [] s → List (Nat ⊕ Nat)
  | .bvar _ => []
  | .fvar v => nomatch v
  | .app f _ => [key_m f]

noncomputable def open_m {Γ Δ : SortContext ℒ} (k : Nat ⊕ Nat → Variable Δ s₀) :
    Formula Kℒ Γ [] → Formula ℒ Γ Δ
  | .falsum => .falsum
  | .truth => .truth
  | .rel .membership (.cons a (.cons b .nil)) =>
    .rel .membership (.cons (term_m k a) (.cons (term_m k b) .nil))
  | .equal a b => .equal (term_m k a) (term_m k b)
  | .neg φ => .neg (open_m k φ)
  | .conj φ ψ => .conj (open_m k φ) (open_m k ψ)
  | .disj φ ψ => .disj (open_m k φ) (open_m k ψ)
  | .imp φ ψ => .imp (open_m k φ) (open_m k ψ)
  | .iff φ ψ => .iff (open_m k φ) (open_m k ψ)
  | .forallE s φ => .forallE s (open_m k φ)
  | .existsE s φ => .existsE s (open_m k φ)

noncomputable def keys_m {Γ : SortContext ℒ} : Formula Kℒ Γ [] → List (Nat ⊕ Nat)
  | .falsum | .truth => []
  | .rel .membership (.cons a (.cons b .nil)) => term_keys_m a ++ term_keys_m b
  | .equal a b => term_keys_m a ++ term_keys_m b
  | .neg φ | .forallE _ φ | .existsE _ φ => keys_m φ
  | .conj φ ψ | .disj φ ψ | .imp φ ψ | .iff φ ψ => keys_m φ ++ keys_m ψ

private noncomputable def env_m {C : Structure.{0,0,0,u} Kℒ} {Γ Δ : SortContext ℒ}
    (ρ : Env (henkinReduct (henkinReduct C)) Γ Δ) : Env C Γ [] :=
  ⟨ρ.boundVal, Assignment.empty⟩

private theorem push_m {C : Structure.{0,0,0,u} Kℒ} {Γ Δ : SortContext ℒ}
    (ρ : Env (henkinReduct (henkinReduct C)) Γ Δ) {s : (ℒ).SortSymbol}
    (x : C.Carrier s) : env_m (ρ.pushBound x) = (env_m ρ).pushBound x := by
  apply Env.ext
  · intro t v; cases v <;> rfl
  · intro t v; cases v

private theorem term_sat_m {C : Structure.{0,0,0,u} Kℒ} {Γ Δ : SortContext ℒ}
    (ρ : Env (henkinReduct (henkinReduct C)) Γ Δ)
    (k : Nat ⊕ Nat → Variable Δ s₀) {s : (ℒ).SortSymbol} (t : Term Kℒ Γ [] s)
    (h : ∀ j ∈ term_keys_m t, ρ.freeVal (k j) = value_l C j) :
    (term_m k t).eval ρ = t.eval (env_m ρ) := by
  match t with
  | .bvar _ => rfl
  | .fvar v => exact nomatch v
  | .app f a =>
    cases f with
    | base f =>
      cases f with
      | base f => cases f
      | witness s i => cases s; cases a; exact h (.inl i) List.mem_cons_self
    | witness s i => cases s; cases a; exact h (.inr i) List.mem_cons_self

/-- 只要求被替换的候选实际出现的名字逐个对应。 -/
theorem open_sat_m {C : Structure.{0,0,0,u} Kℒ} {Γ Δ : SortContext ℒ}
    (ρ : Env (henkinReduct (henkinReduct C)) Γ Δ)
    (k : Nat ⊕ Nat → Variable Δ s₀) (φ : Formula Kℒ Γ [])
    (h : ∀ j ∈ keys_m φ, ρ.freeVal (k j) = value_l C j) :
    (open_m k φ).satisfies ρ ↔ φ.satisfies (env_m ρ) := by
  have hl {l r : List (Nat ⊕ Nat)} (h : ∀ j ∈ l ++ r, ρ.freeVal (k j) = value_l C j) :
      ∀ j ∈ l, ρ.freeVal (k j) = value_l C j := fun j hj => h j (List.mem_append_left r hj)
  have hr {l r : List (Nat ⊕ Nat)} (h : ∀ j ∈ l ++ r, ρ.freeVal (k j) = value_l C j) :
      ∀ j ∈ r, ρ.freeVal (k j) = value_l C j := fun j hj => h j (List.mem_append_right l hj)
  match φ with
  | .truth | .falsum => simp only [open_m, Formula.satisfies]
  | .rel .membership (.cons a (.cons b .nil)) =>
    simp only [keys_m] at h
    simp only [open_m, Formula.satisfies, Arguments.eval, term_sat_m ρ k a (hl h), term_sat_m ρ k b (hr h)]
    rfl
  | .equal a b =>
    simp only [keys_m] at h
    simp only [open_m, Formula.satisfies, term_sat_m ρ k a (hl h), term_sat_m ρ k b (hr h)]
    rfl
  | .neg φ =>
    simp only [keys_m] at h
    simpa only [open_m, Formula.satisfies] using not_congr (open_sat_m ρ k φ h)
  | .conj φ ψ =>
    simp only [keys_m] at h
    simpa only [open_m, Formula.satisfies] using and_congr (open_sat_m ρ k φ (hl h)) (open_sat_m ρ k ψ (hr h))
  | .disj φ ψ =>
    simp only [keys_m] at h
    simpa only [open_m, Formula.satisfies] using or_congr (open_sat_m ρ k φ (hl h)) (open_sat_m ρ k ψ (hr h))
  | .imp φ ψ =>
    simp only [keys_m] at h
    simpa only [open_m, Formula.satisfies] using imp_congr (open_sat_m ρ k φ (hl h)) (open_sat_m ρ k ψ (hr h))
  | .iff φ ψ =>
    simp only [keys_m] at h
    simpa only [open_m, Formula.satisfies] using iff_congr (open_sat_m ρ k φ (hl h)) (open_sat_m ρ k ψ (hr h))
  | .forallE s φ =>
    simp only [keys_m] at h
    simp only [open_m, Formula.satisfies]
    exact forall_congr' fun x => by
      have t := open_sat_m (ρ.pushBound x) k φ h
      exact t.trans (Iff.of_eq (congrArg (fun η => φ.satisfies η) (push_m (C := C) ρ x)))
  | .existsE s φ =>
    simp only [keys_m] at h
    simp only [open_m, Formula.satisfies]
    exact exists_congr fun x => by
      have t := open_sat_m (ρ.pushBound x) k φ h
      exact t.trans (Iff.of_eq (congrArg (fun η => φ.satisfies η) (push_m (C := C) ρ x)))

theorem sentence_sat_m {C : Structure.{0,0,0,u} Kℒ} {Δ : SortContext ℒ}
    (ρ : Env (henkinReduct (henkinReduct C)) [] Δ)
    (k : Nat ⊕ Nat → Variable Δ s₀) (φ : Sentence Kℒ)
    (h : ∀ j ∈ keys_m φ, ρ.freeVal (k j) = value_l C j) :
    (open_m k φ).satisfies ρ ↔ φ.TrueIn C := by
  have e : env_m ρ = Env.empty := by apply Env.ext <;> intro s v <;> cases v
  simpa only [e, Formula.TrueIn] using open_sat_m ρ k φ h

end YesMetaZFC.Model.SetTheory.OmegaArithmetic.NamedForm
