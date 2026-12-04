import YesMetaZFC.Model.Arithmetic.PA.Collection

/-! # 算术公式中带有正位置递归调用的局部条件 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
local notation "σ" => signature_m
local notation "s" => sort_m.num
abbrev F (Δ : SortContext σ) := OpenFormula σ Δ
abbrev T (Δ : SortContext σ) := Term σ [] Δ s
variable {A : Structure.{0,0,0,u} σ} {Δ Θ : SortContext σ}

def app₁ (φ : F [s]) (x : T Δ) : F Δ := φ.substituteFree (fun {_} v => by
  cases v with | here => exact x | there v => cases v)

def app₂ (φ : F [s,s]) (x y : T Δ) : F Δ := φ.substituteFree (fun {_} v => by
  cases v with
  | here => exact x
  | there v => cases v with | here => exact y | there v => cases v)

theorem app₁_sat (φ : F [s]) (x : T Δ) (η : Env A [] Δ) :
    (app₁ φ x).satisfies η ↔ φ.satisfies (Env.empty.pushFree (x.eval η)) := by
  unfold app₁
  rw [Formula.satisfies_substituteFree]
  apply Iff.of_eq
  apply congrArg (fun ρ => φ.satisfies ρ)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v with | here => rfl | there v => cases v

theorem app₂_sat (φ : F [s,s]) (x y : T Δ) (η : Env A [] Δ) :
    (app₂ φ x y).satisfies η ↔ φ.satisfies ((Env.empty.pushFree (y.eval η)).pushFree (x.eval η)) := by
  unfold app₂
  rw [Formula.satisfies_substituteFree]
  apply Iff.of_eq
  apply congrArg (fun ρ => φ.satisfies ρ)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v
    cases v with | here => rfl | there v => cases v with | here => rfl | there v => cases v

/-- 调用只能正向出现。全称分支的索引受一个算术项约束。 -/
inductive Rule : SortContext σ → Type where
  | atom {Γ : SortContext σ} (φ : F Γ) : Rule Γ
  | call {Γ : SortContext σ} (x : T Γ) : Rule Γ
  | conj {Γ : SortContext σ} (p q : Rule Γ) : Rule Γ
  | disj {Γ : SortContext σ} (p q : Rule Γ) : Rule Γ
  | ex {Γ : SortContext σ} (p : Rule (s :: Γ)) : Rule Γ
  | allLt {Γ : SortContext σ} (n : T Γ) (p : Rule (s :: Γ)) : Rule Γ

namespace Rule

def sat (P : num_l A → Prop) : {Δ : SortContext σ} → Rule Δ → Env A [] Δ → Prop
  | _, .atom φ, η => φ.satisfies η
  | _, .call x, η => P (x.eval η)
  | _, .conj p q, η => sat P p η ∧ sat P q η
  | _, .disj p q, η => sat P p η ∨ sat P q η
  | _, .ex p, η => ∃ a : num_l A, sat P p (η.pushFree a)
  | _, .allLt n p, η => ∀ a : num_l A, lt_l a (n.eval η) → sat P p (η.pushFree a)

theorem mono {P Q : num_l A → Prop} (h : ∀ x, P x → Q x) (p : Rule Δ) (η : Env A [] Δ) :
    p.sat P η → p.sat Q η := by
  induction p with
  | atom => exact id
  | call => exact h _
  | conj p q hp hq => exact fun t => ⟨hp _ t.1,hq _ t.2⟩
  | disj p q hp hq => exact fun t => t.imp (hp _) (hq _)
  | ex p hp => exact fun ⟨x,hx⟩ => ⟨x,hp _ hx⟩
  | allLt n p hp => exact fun t x hx => hp _ (t x hx)

def form (R : F [s,s]) : {Δ Θ : SortContext σ} → VariableRenaming Δ Θ → T Θ → Rule Δ → F Θ
  | _, _, r, _, .atom φ => φ.renameFree r
  | _, _, r, b, .call x => app₂ R (x.renameFree r) b
  | _, _, r, b, .conj p q => .conj (form R r b p) (form R r b q)
  | _, _, r, b, .disj p q => .disj (form R r b p) (form R r b q)
  | _, _, r, b, .ex p => (form R (VariableRenaming.lift r) (b.weakenFree s) p).existsFreeTop s
  | _, _, r, b, .allLt n p => (Formula.imp (lt_m (.fvar .here) ((n.renameFree r).weakenFree s))
      (form R (VariableRenaming.lift r) (b.weakenFree s) p)).forallFreeTop s

def read (R : F [s,s]) (b x : num_l A) : Prop := R.satisfies ((Env.empty.pushFree b).pushFree x)

private def pull (η : Env A [] Θ) (r : VariableRenaming Δ Θ) : Env A [] Δ :=
  η.pullbackRenaming (.map VariableRenaming.id r)

private theorem pull_lift (η : Env A [] Θ) (r : VariableRenaming Δ Θ) (a : num_l A) :
    pull (η.pushFree a) (VariableRenaming.lift r) = (pull η r).pushFree a := by
  apply Env.ext
  · intro t v; cases v
  · intro t v; cases v <;> rfl

theorem form_sat (R : F [s,s]) (p : Rule Δ) (r : VariableRenaming Δ Θ) (b : T Θ) (η : Env A [] Θ) :
    (p.form R r b).satisfies η ↔ p.sat (read R (b.eval η)) (pull η r) := by
  induction p generalizing Θ with
  | atom φ =>
    change (φ.rename (.map VariableRenaming.id r)).satisfies η ↔ φ.satisfies (pull η r)
    exact Formula.satisfies_rename η (.map VariableRenaming.id r) φ
  | call x =>
    rw [form, app₂_sat]
    change read R (b.eval η) ((x.renameFree r).eval η) ↔ read R (b.eval η) (x.eval (pull η r))
    exact Iff.of_eq (congrArg (read R (b.eval η)) (Term.eval_rename η (.map VariableRenaming.id r) x))
  | conj p q hp hq => exact and_congr (hp _ _ _) (hq _ _ _)
  | disj p q hp hq => exact or_congr (hp _ _ _) (hq _ _ _)
  | ex p hp =>
    rw [form, Formula.satisfies_existsFreeTop]
    exact exists_congr fun a => by rw [hp, Term.eval_weakenFree, pull_lift]
  | allLt n p hp =>
    rw [form, Formula.satisfies_forallFreeTop]
    refine forall_congr' (fun a => ?_)
    have ht := lt_sat_m (η.pushFree a) (.fvar .here) ((n.renameFree r).weakenFree s)
    rw [Term.eval_weakenFree] at ht
    have e : (n.renameFree r).eval η = n.eval (pull η r) := Term.eval_rename η (.map VariableRenaming.id r) n
    exact imp_congr (ht.trans (Iff.of_eq (congrArg (lt_l a) e))) (by rw [hp, Term.eval_weakenFree, pull_lift])

/-- 一条规则所需的证书可以统一放到一个内部界下。 -/
theorem support (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (R : F [s,s])
    (up : ∀ ⦃b c : num_l A⦄, le_l b c → ∀ x : num_l A, read R b x → read R c x)
    (p : Rule Δ) (η : Env A [] Δ) :
    p.sat (fun x => ∃ b, read R b x) η → ∃ b, p.sat (read R b) η := by
  induction p with
  | atom => exact fun t => ⟨zero_l A,t⟩
  | call => exact id
  | conj p q hp hq =>
    rintro ⟨t,v⟩
    obtain ⟨b,hb⟩ := hp _ t
    obtain ⟨c,hc⟩ := hq _ v
    rcases le_total_m (PA.delta_models_m h) b c with e | e
    · exact ⟨c,p.mono (up e) _ hb,hc⟩
    · exact ⟨b,hb,q.mono (up e) _ hc⟩
  | disj p q hp hq =>
    exact fun t => t.elim (fun u => (hp _ u).imp (fun _ v => Or.inl v))
      (fun u => (hq _ u).imp (fun _ v => Or.inr v))
  | ex p hp =>
    rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := hp _ ha
    exact ⟨b,a,hb⟩
  | allLt n p hp =>
    intro t
    let ψ := p.form R (VariableRenaming.weaken s) (.fvar .here)
    have hs (x b : num_l A) : ψ.satisfies ((η.pushFree x).pushFree b) ↔ p.sat (read R b) (η.pushFree x) := by
      unfold ψ
      rw [form_sat]
      have e : pull ((η.pushFree x).pushFree b) (VariableRenaming.weaken s) = η.pushFree x := by
        apply Env.ext <;> intro _ v <;> rfl
      rw [e]; rfl
    obtain ⟨b,hb⟩ := collect_m h ψ η (n.eval η)
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨c,e,hc⟩ := hb x hx (by
      obtain ⟨c,hc⟩ := hp _ (t x hx)
      exact ⟨c,(hs x c).mpr hc⟩)
    exact p.mono (up (lt_le_m (PA.qf_models_m h) e)) _ ((hs x c).mp hc)

end Rule
end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
