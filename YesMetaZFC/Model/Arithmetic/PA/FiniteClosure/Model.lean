import YesMetaZFC.Model.Arithmetic.PA.OrderedOperations
import YesMetaZFC.Model.Arithmetic.Numeral
import YesMetaZFC.Model.Arithmetic.PA.Collection

section _merged_0_Pair
/-! # 用算术项装配有限闭包证书的字段 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}

noncomputable def pair (a b : num_l A) : num_l A := add_l (mul_l (add_l a b) (add_l a b)) a

noncomputable def pair_m {Δ : SortContext signature_m} (a b : Term signature_m [] Δ .num) :
    Term signature_m [] Δ .num := add_m (mul_m (add_m a b) (add_m a b)) a

theorem pair_eval {Δ : SortContext signature_m} (η : Env A [] Δ) (a b : Term signature_m [] Δ .num) :
    (pair_m a b).eval η = pair (a.eval η) (b.eval η) := rfl

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
include h

theorem pair_right (a b : num_l A) : le_l b (pair a b) := by
  have hb : le_l b (add_l a b) := ⟨a,add_comm_m (PA.qf_models_m h) b a⟩
  exact le_trans_m (PA.qf_models_m h) hb (le_trans_m (PA.qf_models_m h) (self_le_square_m (PA.qf_models_m h) _) ⟨a,rfl⟩)

theorem pair_left (a b : num_l A) : le_l a (pair a b) :=
  le_trans_m (PA.qf_models_m h) ⟨b,rfl⟩ (le_trans_m (PA.qf_models_m h) (self_le_square_m (PA.qf_models_m h) _) ⟨a,rfl⟩)

private theorem interval (a b : num_l A) : lt_l (pair a b) (mul_l (succ_l (add_l a b)) (succ_l (add_l a b))) := by
  rw [square_succ_m (PA.qf_models_m h)]
  apply (lt_succ_m (PA.qf_models_m h)).mpr
  exact le_trans_m (PA.qf_models_m h) (add_le_add_left_m (PA.qf_models_m h) _ (show le_l a (add_l a b) from ⟨b,rfl⟩)) ⟨_,rfl⟩

theorem pair_inj {a b c d : num_l A} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have no (x y u v : num_l A) (eq : pair x y = pair u v) : ¬ lt_l (add_l x y) (add_l u v) := by
    intro t
    have lt := lt_le_trans_m (PA.qf_models_m h) (interval h x y) (le_trans_m (PA.qf_models_m h) (square_le_square_m (PA.qf_models_m h) t)
      (show le_l (mul_l (add_l u v) (add_l u v)) (pair u v) from ⟨u,rfl⟩))
    exact lt_irrefl_m (PA.qf_models_m h) _ (eq ▸ lt)
  have s := le_antisymm_m (PA.qf_models_m h) (le_of_not_lt_m (PA.delta_models_m h) (no c d a b e.symm)) (le_of_not_lt_m (PA.delta_models_m h) (no a b c d e))
  unfold pair at e
  rw [s] at e
  have ea := add_left_cancel_m (PA.qf_models_m h) _ e
  exact ⟨ea, add_left_cancel_m (PA.qf_models_m h) c (ea ▸ s)⟩

end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
end _merged_0_Pair

section _merged_1_Formula
/-! # 算术公式中带有正位置递归调用的局部条件 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
local_alias "σ" => signature_m
local_alias "s" => sort_m.num
noncomputable abbrev F (Δ : SortContext σ) := OpenFormula σ Δ
noncomputable abbrev T (Δ : SortContext σ) := Term σ [] Δ s
variable {A : Structure.{0,0,0,u} σ} {Δ Θ : SortContext σ}

noncomputable def app₁ (φ : F [s]) (x : T Δ) : F Δ := φ.substituteFree (fun {_} v => by
  cases v with | here => exact x | there v => cases v)

noncomputable def app₂ (φ : F [s,s]) (x y : T Δ) : F Δ := φ.substituteFree (fun {_} v => by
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

noncomputable def sat (P : num_l A → Prop) : {Δ : SortContext σ} → Rule Δ → Env A [] Δ → Prop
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

noncomputable def form (R : F [s,s]) : {Δ Θ : SortContext σ} → VariableRenaming Δ Θ → T Θ → Rule Δ → F Θ
  | _, _, r, _, .atom φ => φ.renameFree r
  | _, _, r, b, .call x => app₂ R (x.renameFree r) b
  | _, _, r, b, .conj p q => .conj (form R r b p) (form R r b q)
  | _, _, r, b, .disj p q => .disj (form R r b p) (form R r b q)
  | _, _, r, b, .ex p => (form R (VariableRenaming.lift r) (b.weakenFree s) p).existsFreeTop s
  | _, _, r, b, .allLt n p => (Formula.imp (lt_m (.fvar .here) ((n.renameFree r).weakenFree s))
      (form R (VariableRenaming.lift r) (b.weakenFree s) p)).forallFreeTop s

noncomputable def read (R : F [s,s]) (b x : num_l A) : Prop := R.satisfies ((Env.empty.pushFree b).pushFree x)

private noncomputable def pull (η : Env A [] Θ) (r : VariableRenaming Δ Θ) : Env A [] Δ :=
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
    obtain_dep ⟨b,hb⟩ := hp _ t
    obtain_dep ⟨c,hc⟩ := hq _ v
    rcases le_total_m (PA.delta_models_m h) b c with e | e
    · exact ⟨c,p.mono (up e) _ hb,hc⟩
    · exact ⟨b,hb,q.mono (up e) _ hc⟩
  | disj p q hp hq =>
    exact fun t => t.elim (fun u => (hp _ u).imp (fun _ v => Or.inl v))
      (fun u => (hq _ u).imp (fun _ v => Or.inr v))
  | ex p hp =>
    rintro ⟨a,ha⟩
    obtain_dep ⟨b,hb⟩ := hp _ ha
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
    obtain_dep ⟨b,hb⟩ := collect_m h ψ η (n.eval η)
    refine ⟨b,fun x hx => ?_⟩
    obtain_dep ⟨c,e,hc⟩ := hb x hx (by
      obtain_dep ⟨c,hc⟩ := hp _ (t x hx)
      exact ⟨c,(hs x c).mpr hc⟩)
    exact p.mono (up (lt_le_m (PA.qf_models_m h) e)) _ ((hs x c).mp hc)

end Rule
end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
end _merged_1_Formula

section _merged_2_Model
/-! # 由实际内部有限证书给出的局部计算闭包 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
local_alias "s" => sort_m.num
variable {A : Structure.{0,0,0,u} signature_m}

private noncomputable abbrev v₀ {Δ : SortContext signature_m} : T (s :: Δ) := .fvar .here
private noncomputable abbrev v₁ {Δ : SortContext signature_m} : T (s :: s :: Δ) := .fvar (.there .here)
private noncomputable abbrev v₂ {Δ : SortContext signature_m} : T (s :: s :: s :: Δ) := .fvar (.there (.there .here))
private noncomputable abbrev v₃ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there .here)))
private noncomputable abbrev v₄ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there (.there .here))))

private noncomputable def keep : VariableRenaming [s] [s,s] := fun {_} v => by
  cases v with | here => exact .here | there v => cases v

private noncomputable def point (x : num_l A) : Env A [] [s] := Env.empty.pushFree x

private noncomputable def mem_m : F [s,s] :=
  let ψ : F [s,s,s,s,s] := .conj (.equal v₄ (pair_m v₂ (pair_m v₁ v₀)))
    (.conj (lt_m v₃ v₀) (Logic.Arithmetic.Beta.graph_m v₂ v₁ v₃ (succ_m zero_m)))
  (((ψ.existsFreeTop s).existsFreeTop s).existsFreeTop s)

private noncomputable def mem (t x : num_l A) : Prop :=
  ∃ b c d : num_l A, t = pair b (pair c d) ∧ lt_l x d ∧ Beta.graph_l b c x (succ_l (zero_l A))

private theorem mem_sat (t x : num_l A) : Rule.read mem_m t x ↔ mem t x := by
  simp only [Rule.read, mem_m, Formula.satisfies_existsFreeTop, Formula.satisfies,
    lt_sat_m, Beta.graph_sat_m, pair_eval]
  rfl

private noncomputable def valid_m (r : Rule [s]) : F [s] :=
  (Formula.imp (app₂ mem_m v₀ v₁) (r.form mem_m keep v₁)).forallFreeTop s

private theorem valid_sat (r : Rule [s]) (t : num_l A) : (valid_m r).satisfies (point t) ↔
    ∀ x, mem t x → r.sat (mem t) (point x) := by
  simp only [valid_m, Formula.satisfies_forallFreeTop, Formula.satisfies, app₂_sat, Rule.form_sat]
  have e : Rule.read mem_m t = mem t := funext fun x => propext (mem_sat t x)
  rw [← e]
  refine forall_congr' (fun x => ?_)
  have eq : ((point t).pushFree x).pullbackRenaming (.map VariableRenaming.id keep) = point x := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v with | here => rfl | there v => cases v
  exact imp_congr Iff.rfl (Iff.of_eq (congrArg (r.sat (Rule.read mem_m t)) eq))

noncomputable def eval_m (r : Rule [s]) : F [s] :=
  (Formula.conj (app₁ (valid_m r) v₀) (app₂ mem_m v₁ v₀)).existsFreeTop s

noncomputable def Eval (r : Rule [s]) (x : num_l A) : Prop := (eval_m r).satisfies (point x)

private theorem eval_sat (r : Rule [s]) (x : num_l A) : Eval r x ↔
    ∃ t, (valid_m r).satisfies (point t) ∧ mem t x := by
  simp only [Eval, eval_m, Formula.satisfies_existsFreeTop, Formula.satisfies, app₁_sat, app₂_sat]
  exact exists_congr (fun t => and_congr Iff.rfl (mem_sat t x))

private noncomputable def union_m (r : Rule [s]) : F [s,s] :=
  (Formula.conj (lt_m v₀ v₂) (.conj (app₁ (valid_m r) v₀) (app₂ mem_m v₁ v₀))).existsFreeTop s

private theorem union_sat (r : Rule [s]) (b x : num_l A) : Rule.read (union_m r) b x ↔
    ∃ t, lt_l t b ∧ (valid_m r).satisfies (point t) ∧ mem t x := by
  simp only [Rule.read, union_m, Formula.satisfies_existsFreeTop, Formula.satisfies, lt_sat_m, app₁_sat, app₂_sat]
  exact exists_congr (fun t => and_congr Iff.rfl (and_congr Iff.rfl (mem_sat t x)))

private theorem mem_pack (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (b c d x : num_l A) :
    mem (pair b (pair c d)) x ↔ lt_l x d ∧ Beta.graph_l b c x (succ_l (zero_l A)) := by
  constructor
  · rintro ⟨a,k,l,e,hx,hβ⟩
    obtain_dep ⟨be,ke⟩ := pair_inj h e
    obtain_dep ⟨ce,de⟩ := pair_inj h ke
    exact ⟨de.symm ▸ hx, be.symm ▸ (ce.symm ▸ hβ)⟩
  · rintro ⟨hx,hβ⟩
    exact_pack ⟨b,c,d,rfl,hx,hβ⟩

/-- 可行的局部规则与真正存在内部证书等价。有界全称所需的子证书统一收集后取并。 -/
theorem eval_iff (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (r : Rule [s]) (x : num_l A) :
    Eval r x ↔ r.sat (Eval r) (point x) := by
  constructor
  · intro hx
    obtain_dep ⟨t, ht, hm⟩ := (eval_sat r x).mp hx
    apply r.mono (fun y hy => (eval_sat r y).mpr ⟨t,ht,hy⟩)
    exact (valid_sat r t).mp ht x hm
  · intro hx
    have emb (y : num_l A) (hy : Eval r y) : ∃ b, Rule.read (union_m r) b y := by
      obtain_dep ⟨t,ht,hm⟩ := (eval_sat r y).mp hy
      exact ⟨succ_l t,(union_sat r _ _).mpr ⟨t,(lt_succ_m (PA.qf_models_m h)).mpr (le_refl_m (PA.q_models_m h) _),ht,hm⟩⟩
    have up ⦃b c : num_l A⦄ (e : le_l b c) (y : num_l A) (hy : Rule.read (union_m r) b y) :
        Rule.read (union_m r) c y := by
      obtain_dep ⟨t,ht,hv,hm⟩ := (union_sat r b y).mp hy
      exact (union_sat r c y).mpr ⟨t,lt_le_trans_m (PA.qf_models_m h) ht e,hv,hm⟩
    obtain_dep ⟨b,hb⟩ := r.support h (union_m r) (@up) (point x) (r.mono (fun y hy => emb y hy) _ hx)
    let d := succ_l (add_l b x)
    let ϕ : F [s,s,s] := .disj (.equal v₀ v₁) (app₂ (union_m r) v₀ v₂)
    have sat (y : num_l A) : ϕ.satisfies (((Env.empty.pushFree b).pushFree x).pushFree y) ↔
        y = x ∨ Rule.read (union_m r) b y := by
      simp only [ϕ, Formula.satisfies, app₂_sat]; rfl
    obtain_dep ⟨a,c,hac⟩ := Beta.characteristic_m h ϕ ((Env.empty.pushFree b).pushFree x) d
    let t := pair a (pair c d)
    have bound (y : num_l A) (hy : y = x ∨ Rule.read (union_m r) b y) : lt_l y d := by
      rcases hy with e | hy
      · rw [e]
        exact (lt_succ_m (PA.qf_models_m h)).mpr ⟨b,add_comm_m (PA.qf_models_m h) x b⟩
      · obtain_dep ⟨v,hv,_,a,c,k,eq,hy,_⟩ := (union_sat r b y).mp hy
        have kk := le_trans_m (PA.qf_models_m h) (pair_right h c k) (pair_right h a (pair c k))
        exact lt_trans_m (PA.qf_models_m h) (lt_le_trans_m (PA.qf_models_m h) hy (eq.symm ▸ kk))
          (lt_trans_m (PA.qf_models_m h) hv ((lt_succ_m (PA.qf_models_m h)).mpr ⟨x,rfl⟩))
    have mem_t (y : num_l A) : mem t y ↔ y = x ∨ Rule.read (union_m r) b y := by
      rw [show t = pair a (pair c d) from rfl, mem_pack h]
      exact ⟨fun ⟨e,hy⟩ => (sat y).mp ((hac y e).mp hy), fun hy =>
        ⟨bound y hy, (hac y (bound y hy)).mpr ((sat y).mpr hy)⟩⟩
    refine (eval_sat r x).mpr ⟨t,(valid_sat r t).mpr ?_,(mem_t x).mpr (.inl rfl)⟩
    intro y hy
    have inc (z : num_l A) (hz : Rule.read (union_m r) b z) := (mem_t z).mpr (.inr hz)
    rcases (mem_t y).mp hy with rfl | hy
    · exact r.mono inc _ hb
    · obtain_dep ⟨v,hv,hvalid,hm⟩ := (union_sat r b y).mp hy
      exact r.mono (fun z hz => inc z ((union_sat r b z).mpr ⟨v,hv,hvalid,hz⟩)) _
        ((valid_sat r v).mp hvalid y hm)

end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
end _merged_2_Model
