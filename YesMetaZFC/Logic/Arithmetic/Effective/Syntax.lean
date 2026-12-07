import YesMetaZFC.Logic.Arithmetic.PA.Axioms
import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Finite

/-! # 带有限常量的单排序算术语法的可执行编码 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing
open PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l)
set_option autoImplicit false
local_alias "s" => sort_m.num

noncomputable abbrev sig_m {F : Type} (d : F → List sort_m) : Signature where
  SortSymbol := sort_m
  FuncSymbol := F
  RelSymbol := Empty
  funcDomain := d
  funcCodomain _ := s
  relDomain r := nomatch r

structure Symbols (F : Type) where
  code : F → Nat
  read : Nat → Option F
  roundtrip : ∀ f, read (code f) = some f

noncomputable def arith_m : Symbols func_m where
  code | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3
  read | 0 => some .zero | 1 => some .succ | 2 => some .add | 3 => some .mul | _+4 => none
  roundtrip f := by cases f <;> rfl

noncomputable def const_m (k : Nat) : Symbols (func_m ⊕ Fin k) where
  code | .inl f => arith_m.code f | .inr i => i.val + 4
  read
    | 0 => some (.inl .zero) | 1 => some (.inl .succ) | 2 => some (.inl .add) | 3 => some (.inl .mul)
    | i+4 => if h : i < k then some (.inr ⟨i,h⟩) else none
  roundtrip := by
    rintro (f|i)
    · cases f <;> rfl
    · simp [i.isLt]

noncomputable def const_dom_m {K : Type} : func_m ⊕ K → List sort_m
  | .inl f => signature_m.funcDomain f
  | .inr _ => []

noncomputable def node_l (i p : Nat) : Nat := pair_l i p + 1
noncomputable def tag_l (n : Nat) : Nat := fst_l (n-1)
noncomputable def data_l (n : Nat) : Nat := snd_l (n-1)

@[simp] theorem node_pos (i p : Nat) : node_l i p ≠ 0 := Nat.succ_ne_zero _
@[simp] theorem tag_node (i p : Nat) : tag_l (node_l i p) = i := by simp [tag_l,node_l]
@[simp] theorem data_node (i p : Nat) : data_l (node_l i p) = p := by simp [data_l,node_l]


theorem left_lt (a b : Nat) : a < node_l a b := Nat.lt_succ_of_le (pair_le a b).1
theorem right_lt (a b : Nat) : b < node_l a b := Nat.lt_succ_of_le (pair_le a b).2

theorem field_lt (i a b : Nat) : a < node_l i (pair_l a b) ∧ b < node_l i (pair_l a b) :=
  ⟨Nat.lt_of_le_of_lt (pair_le a b).1 (right_lt _ _),Nat.lt_of_le_of_lt (pair_le a b).2 (right_lt _ _)⟩

noncomputable abbrev ctx (n : Nat) := List.replicate n s

theorem ctx_length (Δ : List sort_m) : ctx Δ.length = Δ := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => cases a; exact congrArg (List.cons s) ih

noncomputable def var_read : (Δ : List sort_m) → Nat → Option (Variable Δ s)
  | [] , _ => none
  | .num::_, 0 => some .here
  | .num::Δ, i+1 => (var_read Δ i).map Variable.there

@[simp] private theorem var_index {Δ : List sort_m} (v : Variable Δ s) : var_read Δ v.index = some v := by
  induction Δ with
  | nil => cases v
  | cons a Δ ih =>
    cases a
    cases v with
    | here => rfl
    | there v => simp [var_read,Variable.index,ih v]

variable {F : Type} {d : F → List sort_m} (C : Symbols F)

mutual
noncomputable def tm_code {Γ Δ : List sort_m} : {a : sort_m} → Term (sig_m d) Γ Δ a → Nat
  | _, .bvar v => node_l 0 v.index
  | _, .fvar v => node_l 1 v.index
  | _, .app f ts => node_l 2 (pair_l (C.code f) (args_code ts))
termination_by structural _ t => t

noncomputable def args_code {Γ Δ : List sort_m} : {Θ : List sort_m} → Arguments (sig_m d) Γ Δ Θ → Nat
  | _, .nil => 0
  | _, .cons t ts => node_l (tm_code t) (args_code ts)
termination_by structural _ ts => ts
end

-- 语法子项的码小于父项码，因此每次递归都可以用剩余步数读码。
mutual
noncomputable def tm_read (Γ Δ : List sort_m) : Nat → Nat → Option (Term (sig_m d) Γ Δ s)
  | 0, _ => none
  | k+1, n => if n = 0 then none else
    match tag_l n with
    | 0 => (var_read Γ (data_l n)).map Term.bvar
    | 1 => (var_read Δ (data_l n)).map Term.fvar
    | 2 => do
      let f ← C.read (fst_l (data_l n))
      let ts ← args_read Γ Δ (d f) k (snd_l (data_l n))
      return .app f ts
    | _+3 => none

noncomputable def args_read (Γ Δ : List sort_m) : (Θ : List sort_m) → Nat → Nat → Option (Arguments (sig_m d) Γ Δ Θ)
  | _, 0, _ => none
  | [] , _+1, n => if n = 0 then some .nil else none
  | .num::Θ, k+1, n => if n = 0 then none else do
    let t ← tm_read Γ Δ k (tag_l n)
    let ts ← args_read Γ Δ Θ k (data_l n)
    return .cons t ts
end

private theorem syntax_roundtrip (k : Nat) :
    (∀ {Γ Δ : List sort_m} (t : Term (sig_m d) Γ Δ s), tm_code C t < k → tm_read C Γ Δ k (tm_code C t) = some t) ∧
    (∀ {Γ Δ Θ : List sort_m} (ts : Arguments (sig_m d) Γ Δ Θ),
      args_code C ts < k → args_read C Γ Δ Θ k (args_code C ts) = some ts) := by
  induction k with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    constructor
    · intro Γ Δ t
      match t with
      | .bvar v => intro _; simp [tm_read,tm_code]
      | .fvar v => intro _; simp [tm_read,tm_code]
      | .app f ts =>
        intro h
        have h' := Nat.lt_of_lt_of_le (field_lt 2 (C.code f) (args_code C ts)).2 (Nat.le_of_lt_succ h)
        simp [tm_read,tm_code,C.roundtrip,ih.2 ts h']
    · intro Γ Δ Θ ts
      match ts with
      | .nil => intro _; rfl
      | .cons (sort := sort_m.num) t ts =>
        intro h
        have h₁ := Nat.lt_of_lt_of_le (left_lt (tm_code C t) (args_code C ts)) (Nat.le_of_lt_succ h)
        have h₂ := Nat.lt_of_lt_of_le (right_lt (tm_code C t) (args_code C ts)) (Nat.le_of_lt_succ h)
        simp [args_read,args_code,ih.1 t h₁,ih.2 ts h₂]

theorem tm_roundtrip {Γ Δ : List sort_m} (t : Term (sig_m d) Γ Δ s) {k : Nat} (h : tm_code C t < k) :
    tm_read C Γ Δ k (tm_code C t) = some t := (syntax_roundtrip C k).1 t h

theorem args_roundtrip {Γ Δ Θ : List sort_m} (ts : Arguments (sig_m d) Γ Δ Θ) {k : Nat}
    (h : args_code C ts < k) : args_read C Γ Δ Θ k (args_code C ts) = some ts := (syntax_roundtrip C k).2 ts h

noncomputable def fm_code {Γ Δ : List sort_m} : Formula (sig_m d) Γ Δ → Nat
  | .falsum => node_l 0 0
  | .truth => node_l 1 0
  | .rel r _ => nomatch r
  | .equal t u => node_l 2 (pair_l (tm_code C t) (tm_code C u))
  | .neg p => node_l 3 (fm_code p)
  | .conj p q => node_l 4 (pair_l (fm_code p) (fm_code q))
  | .disj p q => node_l 5 (pair_l (fm_code p) (fm_code q))
  | .imp p q => node_l 6 (pair_l (fm_code p) (fm_code q))
  | .iff p q => node_l 7 (pair_l (fm_code p) (fm_code q))
  | .forallE _ p => node_l 8 (fm_code p)
  | .existsE _ p => node_l 9 (fm_code p)

noncomputable def fm_read (Γ Δ : List sort_m) : Nat → Nat → Option (Formula (sig_m d) Γ Δ)
  | 0, _ => none
  | k+1, n =>
    let p := data_l n
    let un := fm_read Γ Δ k
    let bin := (fun op => do let x ← un (fst_l p); let y ← un (snd_l p); return op x y)
    if n = 0 then none else
    match tag_l n with
    | 0 => some .falsum
    | 1 => some .truth
    | 2 => do let x ← tm_read C Γ Δ k (fst_l p); let y ← tm_read C Γ Δ k (snd_l p); return .equal x y
    | 3 => (un p).map Formula.neg
    | 4 => bin Formula.conj
    | 5 => bin Formula.disj
    | 6 => bin Formula.imp
    | 7 => bin Formula.iff
    | 8 => (fm_read (s::Γ) Δ k p).map (Formula.forallE s)
    | 9 => (fm_read (s::Γ) Δ k p).map (Formula.existsE s)
    | _+10 => none

theorem fm_roundtrip {Γ Δ : List sort_m} (p : Formula (sig_m d) Γ Δ) {k : Nat} (h : fm_code C p < k) :
    fm_read C Γ Δ k (fm_code C p) = some p := by
  induction k generalizing Γ Δ with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    have h₁ (i a b : Nat) (e : node_l i (pair_l a b) < k+1) : a < k :=
      Nat.lt_of_lt_of_le (field_lt i a b).1 (Nat.le_of_lt_succ e)
    have h₂ (i a b : Nat) (e : node_l i (pair_l a b) < k+1) : b < k :=
      Nat.lt_of_lt_of_le (field_lt i a b).2 (Nat.le_of_lt_succ e)
    have h₀ (i a : Nat) (e : node_l i a < k+1) : a < k :=
      Nat.lt_of_lt_of_le (right_lt i a) (Nat.le_of_lt_succ e)
    revert h
    match p with
    | .falsum | .truth => intro _; simp [fm_read,fm_code]
    | .rel r _ => exact nomatch r
    | .equal (sort := sort_m.num) t u =>
      intro h
      simp [fm_read,fm_code,tm_roundtrip C t (h₁ _ _ _ h),tm_roundtrip C u (h₂ _ _ _ h)]
    | .neg p => intro h; simp [fm_read,fm_code,ih p (h₀ _ _ h)]
    | .conj p q | .disj p q | .imp p q | .iff p q =>
      intro h
      simp [fm_read,fm_code,ih p (h₁ _ _ _ h),ih q (h₂ _ _ _ h)]
    | .forallE .num p | .existsE .num p => intro h; simp [fm_read,fm_code,ih p (h₀ _ _ h)]

theorem fm_inj {Γ Δ : List sort_m} {p q : Formula (sig_m d) Γ Δ} (e : fm_code C p = fm_code C q) :
    p = q := by
  have hp := fm_roundtrip C p (Nat.lt_succ_self (fm_code C p))
  rw [e] at hp
  rw [fm_roundtrip C q (Nat.lt_succ_self _)] at hp
  exact (Option.some.inj hp).symm

noncomputable def tm_at (Γ Δ : List sort_m) (n : Nat) : Option (Term (sig_m d) Γ Δ s) := tm_read C Γ Δ (n+1) n
noncomputable def args_at (Γ Δ Θ : List sort_m) (n : Nat) : Option (Arguments (sig_m d) Γ Δ Θ) := args_read C Γ Δ Θ (n+1) n
noncomputable def fm_at (Γ Δ : List sort_m) (n : Nat) : Option (Formula (sig_m d) Γ Δ) := fm_read C Γ Δ (n+1) n

@[simp] theorem tm_at_code {Γ Δ : List sort_m} (t : Term (sig_m d) Γ Δ s) :
    tm_at C Γ Δ (tm_code C t) = some t := tm_roundtrip C t (Nat.lt_succ_self _)

@[simp] theorem args_at_code {Γ Δ Θ : List sort_m} (ts : Arguments (sig_m d) Γ Δ Θ) :
    args_at C Γ Δ Θ (args_code C ts) = some ts := args_roundtrip C ts (Nat.lt_succ_self _)

@[simp] theorem fm_at_code {Γ Δ : List sort_m} (p : Formula (sig_m d) Γ Δ) :
    fm_at C Γ Δ (fm_code C p) = some p := fm_roundtrip C p (Nat.lt_succ_self _)

/-- 闭句按自然数编号，未解出的号码读取为假句。 -/
noncomputable def sentence_l (n : Nat) : Sentence (sig_m d) := (fm_at C [] [] n).getD .falsum

@[simp] theorem sentence_code (p : Sentence (sig_m d)) : sentence_l C (fm_code C p) = p := by
  simp [sentence_l]

end YesMetaZFC.Logic.Arithmetic.Effective
