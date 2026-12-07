import YesMetaZFC.Model.Arithmetic.PA.Scott.Completion
import YesMetaZFC.Model.FirstOrder.Substructure

/-! # Scott 构造中的有限常量语言及其约化 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective
set_option autoImplicit false
universe u
local_alias "s" => sort_m.num

noncomputable abbrev dom_l {K : Type} := const_dom_m (K := K)

noncomputable abbrev lang (K : Type) := sig_m (dom_l (K := K))
noncomputable abbrev fin_l (k : Nat) := lang (Fin k)

noncomputable def nat_sym : Symbols (func_m ⊕ Nat) where
  code | .inl f => arith_m.code f | .inr i => i+4
  read
    | 0 => some (.inl .zero) | 1 => some (.inl .succ) | 2 => some (.inl .add) | 3 => some (.inl .mul)
    | i+4 => some (.inr i)
  roundtrip := by rintro (f|i); cases f <;> rfl; rfl

/-- 同一排序与空关系签名下，保元数的函数符号映射。 -/
structure Inc {F G : Type} (d : F → List sort_m) (e : G → List sort_m) where
  fn : F → G
  arity : ∀ i, e (fn i) = d i

namespace Inc
variable {F J : Type} {d : F → List sort_m} {e : J → List sort_m}
variable (a : Inc d e)

private noncomputable def cast_l {X : List sort_m → Type u} {A B : List sort_m} (h : A = B) (x : X A) : X B := h ▸ x

mutual
noncomputable def tm {Γ Δ : List sort_m} : {t : sort_m} → Term (sig_m d) Γ Δ t → Term (sig_m e) Γ Δ t
  | _, .bvar i => .bvar i
  | _, .fvar i => .fvar i
  | _, .app g ts => .app (a.fn g) (cast_l (X := Arguments (sig_m e) Γ Δ) (a.arity g).symm (args ts))
noncomputable def args {Γ Δ : List sort_m} : {A : List sort_m} → Arguments (sig_m d) Γ Δ A → Arguments (sig_m e) Γ Δ A
  | _, .nil => .nil
  | _, .cons t ts => .cons (tm t) (args ts)
end

noncomputable def fm {Γ Δ : List sort_m} : Formula (sig_m d) Γ Δ → Formula (sig_m e) Γ Δ
  | .falsum => .falsum | .truth => .truth | .rel r _ => nomatch r
  | .equal t u => .equal (a.tm t) (a.tm u)
  | .neg p => .neg (fm p)
  | .conj p q => .conj (fm p) (fm q)
  | .disj p q => .disj (fm p) (fm q)
  | .imp p q => .imp (fm p) (fm q)
  | .iff p q => .iff (fm p) (fm q)
  | .forallE t p => .forallE t (fm p)
  | .existsE t p => .existsE t (fm p)

noncomputable def red (M : Structure.{0,0,0,u} (sig_m e)) : Structure.{0,0,0,u} (sig_m d) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp i ts := M.funcInterp (a.fn i) (cast_l (X := Values M.Carrier) (a.arity i).symm ts)
  relInterp r := nomatch r

noncomputable def env {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ : List sort_m} (ρ : Env (a.red M) Γ Δ) : Env M Γ Δ :=
  ⟨ρ.boundVal,ρ.freeVal⟩

private theorem eval_cast {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ A B : List sort_m}
    (ρ : Env M Γ Δ) (h : A = B) (ts : Arguments (sig_m e) Γ Δ A) :
    (cast_l (X := Arguments (sig_m e) Γ Δ) h ts).eval ρ = cast_l (X := Values M.Carrier) h (ts.eval ρ) := by
  cases h; rfl

mutual
theorem tm_eval_m {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ : List sort_m} (ρ : Env (a.red M) Γ Δ) :
    ∀ {t : sort_m} (x : Term (sig_m d) Γ Δ t), (a.tm x).eval (a.env ρ) = x.eval ρ
  | _, .bvar _ | _, .fvar _ => rfl
  | _, .app i ts => by simp only [Inc.tm,Term.eval,Inc.red,eval_cast,args_eval_m ρ ts]
theorem args_eval_m {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ : List sort_m} (ρ : Env (a.red M) Γ Δ) :
    ∀ {A : List sort_m} (xs : Arguments (sig_m d) Γ Δ A), (a.args xs).eval (a.env ρ) = xs.eval ρ
  | _, .nil => rfl
  | _, .cons x xs => by simp only [Inc.args,Arguments.eval,tm_eval_m ρ x,args_eval_m ρ xs] <;> rfl
end

@[simp] theorem push_m {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ : List sort_m} {t : sort_m}
    (ρ : Env (a.red M) Γ Δ) (v : M.Carrier t) : a.env (ρ.pushBound v) = (a.env ρ).pushBound v := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

theorem sat_m {M : Structure.{0,0,0,u} (sig_m e)} {Γ Δ : SortContext (sig_m d)} (ρ : Env (a.red M) Γ Δ)
    (p : Formula (sig_m d) Γ Δ) : (a.fm p).satisfies (a.env ρ) ↔ p.satisfies ρ := by
  induction p with
  | rel r _ => exact nomatch r
  | forallE t p ih => exact forall_congr' (fun v => by rw [← a.push_m ρ v]; exact ih (ρ.pushBound v))
  | existsE t p ih => exact exists_congr (fun v => by rw [← a.push_m ρ v]; exact ih (ρ.pushBound v))
  | _ => simp_all [Inc.fm,Formula.satisfies,tm_eval_m] <;> rfl

@[simp] theorem env_empty_m (M : Structure.{0,0,0,u} (sig_m e)) :
    a.env (Env.empty (M := a.red M)) = Env.empty (M := M) := by
  apply Env.ext <;> intro _ i <;> cases i

theorem true_m (M : Structure.{0,0,0,u} (sig_m e)) (p : Sentence (sig_m d)) :
    (a.fm p).TrueIn M ↔ p.TrueIn (a.red M) := by
  rw [Formula.TrueIn,Formula.TrueIn,← a.env_empty_m M]
  exact a.sat_m Env.empty p

variable (C : Symbols F) (D : Symbols J)

private theorem code_cast {Γ Δ A B : List sort_m} (h : A = B) (ts : Arguments (sig_m e) Γ Δ A) :
    args_code D (cast_l (X := Arguments (sig_m e) Γ Δ) h ts) = args_code D ts := by cases h; rfl

mutual
theorem tm_code_m (h : ∀ i, D.code (a.fn i) = C.code i) {Γ Δ : List sort_m} : ∀ {t : sort_m} (x : Term (sig_m d) Γ Δ t),
    tm_code D (a.tm x) = tm_code C x
  | _, .bvar _ | _, .fvar _ => rfl
  | _, .app i ts => by simp only [Inc.tm,tm_code,code_cast,args_code_m h ts,h]
theorem args_code_m (h : ∀ i, D.code (a.fn i) = C.code i) {Γ Δ : List sort_m} : ∀ {A : List sort_m} (xs : Arguments (sig_m d) Γ Δ A),
    args_code D (a.args xs) = args_code C xs
  | _, .nil => rfl
  | _, .cons x xs => by simp only [Inc.args,args_code,tm_code_m h x,args_code_m h xs]
end

theorem fm_code_m (h : ∀ i, D.code (a.fn i) = C.code i) {Γ Δ : SortContext (sig_m d)}
    (p : Formula (sig_m d) Γ Δ) : fm_code D (a.fm p) = fm_code C p := by
  induction p with
  | rel r _ => exact nomatch r
  | _ => simp_all only [Inc.fm,fm_code,a.tm_code_m C D h]

end Inc

noncomputable def base_l {K : Type} : Inc signature_m.funcDomain (dom_l (K := K)) := ⟨Sum.inl,fun _ => rfl⟩

private noncomputable def const_inc {K J : Type} (f : K → J) : Inc (dom_l (K := K)) (dom_l (K := J)) :=
  ⟨Sum.map id f,fun j => by cases j <;> rfl⟩

noncomputable def incl_l {k l : Nat} (h : k ≤ l) : Inc (dom_l (K := Fin k)) (dom_l (K := Fin l)) :=
  const_inc (Fin.castLE h)
noncomputable def all_l (k : Nat) : Inc (dom_l (K := Fin k)) (dom_l (K := Nat)) :=
  const_inc (Fin.val : Fin k → Nat)

@[simp] theorem incl_code_m {k l : Nat} {Γ Δ : List sort_m} (h : k ≤ l) (p : Formula (fin_l k) Γ Δ) :
    fm_code (const_m l) ((incl_l h).fm p) = fm_code (const_m k) p :=
  (incl_l h).fm_code_m (const_m k) (const_m l) (fun j => by cases j <;> rfl) p

@[simp] theorem all_code_m {k : Nat} {Γ Δ : List sort_m} (p : Formula (fin_l k) Γ Δ) :
    fm_code nat_sym ((all_l k).fm p) = fm_code (const_m k) p :=
  (all_l k).fm_code_m (const_m k) nat_sym (fun j => by cases j <;> rfl) p

@[simp] theorem base_code_m {k : Nat} (p : Sentence signature_m) :
    fm_code (const_m k) (base_l.fm p) = fm_code arith_m p :=
  base_l.fm_code_m arith_m (const_m k) (fun _ => rfl) p

theorem incl_all_m {k l : Nat} {Γ Δ : List sort_m} (h : k ≤ l) (p : Formula (fin_l k) Γ Δ) :
    (all_l l).fm ((incl_l h).fm p) = (all_l k).fm p :=
  fm_inj nat_sym ((all_code_m _).trans ((incl_code_m h _).trans (all_code_m p).symm))

noncomputable def const_tm {K : Type} {Γ Δ : List sort_m} (k : K) : Term (lang K) Γ Δ s := .app (Sum.inr k) .nil

noncomputable def const_val {K : Type} (M : Structure.{0,0,0,u} (lang K)) (i : K) : M.Carrier s := M.funcInterp (Sum.inr i) .nil

@[simp] theorem const_eval_m {K : Type} {M : Structure.{0,0,0,u} (lang K)} {Γ Δ : List sort_m}
    (ρ : Env M Γ Δ) (i : K) : (const_tm i).eval ρ = const_val M i := rfl

@[simp] theorem all_const_m {k : Nat} (M : Structure.{0,0,0,u} (lang Nat)) (i : Fin k) :
    const_val ((all_l k).red M) i = const_val M i.val := rfl

noncomputable def expand_l {k : Nat} {J : Type} (M : Structure.{0,0,0,u} (fin_l k)) (j : J → Nat)
    (v : Nat → M.Carrier s) : Structure.{0,0,0,u} (lang J) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp r ts := match r with
    | .inl f => M.funcInterp (.inl f) ts
    | .inr i => if hi : j i < k then const_val M ⟨j i,hi⟩ else v (j i)
  relInterp r := nomatch r

private theorem expand_old_m {k : Nat} {J : Type} (f : Fin k → J) (j : J → Nat) (h : ∀ i, j (f i) = i.val)
    (M : Structure.{0,0,0,u} (fin_l k)) (v : Nat → M.Carrier s) : (const_inc f).red (expand_l M j v) = M := by
  cases M with
  | mk D ne F R =>
    simp only [Inc.red,expand_l]
    congr 1
    · funext g ts
      cases g with
      | inl f => rfl
      | inr i =>
        cases ts
        simp [const_inc,const_val,Inc.cast_l,h i,i.isLt]
        have hi : j (f i) < k := (h i).symm ▸ i.isLt
        have e : (⟨j (f i),hi⟩ : Fin k) = i := Fin.ext (h i)
        exact congrArg (fun x : Fin k => (show D s from F (Sum.inr x) .nil)) e
    · funext g; cases g

theorem expand_red_m {k l : Nat} (h : k ≤ l) (M : Structure.{0,0,0,u} (fin_l k)) (v : Nat → M.Carrier s) :
    (incl_l h).red (expand_l M (Fin.val : Fin l → Nat) v) = M :=
  expand_old_m (Fin.castLE h) Fin.val (fun _ => rfl) M v

theorem expand_const_m {k : Nat} {J : Type} (M : Structure.{0,0,0,u} (fin_l k)) (j : J → Nat)
    (v : Nat → M.Carrier s) (i : J) (hi : k ≤ j i) : const_val (expand_l M j v) i = v (j i) := by
  simp [const_val,expand_l,Nat.not_lt_of_ge hi]

theorem expand_all_m {k : Nat} (M : Structure.{0,0,0,u} (fin_l k)) (v : Nat → M.Carrier s) :
    (all_l k).red (expand_l M (id : Nat → Nat) v) = M :=
  expand_old_m Fin.val id (fun _ => rfl) M v

noncomputable def base_expand_l {K : Type} (M : Structure.{0,0,0,u} signature_m) (v : K → num_l M) :
    Structure.{0,0,0,u} (lang K) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp r ts := match r with
    | .inl f => M.funcInterp f ts
    | .inr i => v i
  relInterp r := nomatch r

theorem base_expand_red_m {K : Type} (M : Structure.{0,0,0,u} signature_m) (v : K → num_l M) :
    base_l.red (base_expand_l M v) = M := by
  cases M
  simp only [base_expand_l,Inc.red,base_l,Inc.cast_l]
  congr 1
  funext r
  cases r

theorem incl_base_m {k l : Nat} (h : k ≤ l) (p : Sentence signature_m) :
    (incl_l h).fm (base_l.fm p) = (base_l (K := Fin l)).fm p := fm_inj (const_m l)
  ((incl_code_m h _).trans ((base_code_m (k := k) p).trans (base_code_m (k := l) p).symm))

theorem all_base_m (k : Nat) (p : Sentence signature_m) :
    (all_l k).fm (base_l.fm p) = (base_l (K := Nat)).fm p :=
  fm_inj nat_sym (by
    rw [all_code_m,base_code_m]
    exact (base_l.fm_code_m arith_m nat_sym (fun _ => rfl) p).symm)

end YesMetaZFC.Model.Arithmetic.PA.Scott
