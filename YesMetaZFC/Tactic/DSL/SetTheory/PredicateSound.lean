import YesMetaZFC.SetTheory.Definitional.Project

/-! # 具名谓词的组合语义

读法把对象公式和普通模型命题同时作为指标。叶子来自一个已有的满足性定理；
量词在同一个模型元素处延长赋值。整棵树的正确性只用构造性的一阶推理。
-/
namespace YesMetaZFC.SetTheory.Surface
open Definitional.Project

/-- 将一段有限坐标放在旧赋值之前；旧自由变量赋值仍由同一个模型提供。 -/
def sp_front_d {M : Structure} {d n} (ρ : Env M d) (v : Fin n → M.Domain) : Env M (n+d) :=
  ⟨Fin.addCases v ρ.bound, ρ.free⟩

theorem sp_front_slot_l {M : Structure} {d n} (ρ : Env M d) (v : Fin n → M.Domain) (i : Fin n) :
    Definitional.Term.eval (sp_front_d ρ v) (.bound (i.castAdd d)) = v i := by
  simp [sp_front_d, Definitional.Term.eval]

/-- 连续子行的第 i 项在原行中的位置。 -/
def sp_slice_index {k} (b n : Nat) (h : b+n ≤ k) (i : Fin n) : Fin k := ⟨b+i.val, by omega⟩

theorem sp_falsum_sat_l {M : Structure} {s d} (ρ : Env M d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.falsum : Formula s d) ↔ False :=
  Iff.rfl

theorem sp_truth_sat_l {M : Structure} {s d} (ρ : Env M d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.truth : Formula s d) ↔ True :=
  Iff.rfl

theorem sp_mem_sat_l {M : Structure} {s d} (ρ : Env M d) (a b : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.mem a b : Formula s d) ↔
      M.mem (a.eval ρ) (b.eval ρ) :=
  Iff.rfl

/-- 直接等价组合子与块级量词同余，避免构造带冗余语法指标的 `Sp_read` 证明树。 -/
theorem sp_if_sat_l {M : Structure} {s d} {ρ : Env M d} (b : Bool) {φ ψ : Formula s d} {P Q}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P)
    (k : Definitional.Semantics.satisfies Semantics.interpretation ρ ψ ↔ Q) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (if b then φ else ψ) ↔
      (if b then P else Q) := by
  cases b <;> assumption

theorem sp_if_eval_l {M : Structure} {d} {ρ : Env M d} (b : Bool) {t u : Term d} {x y}
    (h : t.eval ρ = x) (k : u.eval ρ = y) :
    Definitional.Term.eval ρ (if b then t else u) = (if b then x else y) := by
  cases b <;> assumption

@[simp] theorem sp_if_closed_l {s d} (p : Prop) [Decidable p] (φ ψ : Formula s d) :
    (if p then φ else ψ).FreeClosed ↔ (if p then φ.FreeClosed else ψ.FreeClosed) := by
  split <;> rfl

@[simp] theorem sp_if_term_closed_l {d} (p : Prop) [Decidable p] (t u : Term d) :
    (if p then t else u).freeSupport = (if p then t.freeSupport else u.freeSupport) := by
  split <;> rfl

theorem sp_eval_weaken_eq {M : Structure} {d} {ρ : Env M d} (x : M.Domain)
    {t : Term d} {v : M.Domain} (h : t.eval ρ = v) :
    t.weaken.eval (ρ.push x) = v :=
  (Definitional.Term.eval_weaken ρ x t).trans h

theorem sp_evalEnv_weaken_eq {M : Structure} {c d} {ρ : Env M d} (x : M.Domain)
    {tv : Definitional.TermVector c d} {v : Env M c} (h : tv.evalEnv ρ = v) :
    tv.weaken.evalEnv (ρ.push x) = v :=
  (Definitional.TermVector.evalEnv_weaken tv ρ x).trans h

theorem sp_neg_sat_l {M : Structure} {s d} {ρ : Env M d} {φ : Formula s d} {P : Prop}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.neg φ) ↔ ¬ P :=
  not_congr h

theorem sp_conj_sat_l {M : Structure} {s d} {ρ : Env M d} {φ ψ : Formula s d} {P Q : Prop}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P)
    (k : Definitional.Semantics.satisfies Semantics.interpretation ρ ψ ↔ Q) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.conj φ ψ) ↔ (P ∧ Q) :=
  and_congr h k

theorem sp_disj_sat_l {M : Structure} {s d} {ρ : Env M d} {φ ψ : Formula s d} {P Q : Prop}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P)
    (k : Definitional.Semantics.satisfies Semantics.interpretation ρ ψ ↔ Q) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.disj φ ψ) ↔ (P ∨ Q) :=
  or_congr h k

theorem sp_imp_sat_l {M : Structure} {s d} {ρ : Env M d} {φ ψ : Formula s d} {P Q : Prop}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P)
    (k : Definitional.Semantics.satisfies Semantics.interpretation ρ ψ ↔ Q) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.imp φ ψ) ↔ (P → Q) :=
  imp_congr h k

theorem sp_iff_sat_l {M : Structure} {s d} {ρ : Env M d} {φ ψ : Formula s d} {P Q : Prop}
    (h : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P)
    (k : Definitional.Semantics.satisfies Semantics.interpretation ρ ψ ↔ Q) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.iff φ ψ) ↔ (P ↔ Q) :=
  iff_congr h k

theorem sp_forallMem_sat_l {M : Structure} {d} {ρ : Env M d}
    {a : Term d} {b : M.Domain} {φ : Formula 1 (d + 1)} {Q : M.Domain → Prop}
    (ha : a.eval ρ = b)
    (h : ∀ x, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push x) φ ↔ Q x) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (Formula.forallMem a φ) ↔
      ∀ x, M.mem x b → Q x := by
  rw [← ha]
  exact (Formula.satisfies_forallMem_iff ρ a φ).trans
    (forall_congr' fun x => imp_congr_right fun _ => h x)

theorem sp_existsMem_sat_l {M : Structure} {d} {ρ : Env M d}
    {a : Term d} {b : M.Domain} {φ : Formula 1 (d + 1)} {Q : M.Domain → Prop}
    (ha : a.eval ρ = b)
    (h : ∀ x, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push x) φ ↔ Q x) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (Formula.existsMem a φ) ↔
      ∃ x, M.mem x b ∧ Q x := by
  rw [← ha]
  exact (Formula.satisfies_existsMem_iff ρ a φ).trans
    (exists_congr fun x => and_congr_right fun _ => h x)

theorem sp_all1 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1)} {Q : M.Domain → Prop}
    (h : ∀ x1, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push x1) φ ↔ Q x1) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.forallE φ) ↔ ∀ x1, Q x1 :=
  forall_congr' h

theorem sp_all2 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1)} {Q : M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2, Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push x1).push x2) φ ↔
      Q x1 x2) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.forallE (.forallE φ)) ↔
      ∀ x1 x2, Q x1 x2 :=
  forall_congr' fun x1 => forall_congr' (h x1)

theorem sp_all3 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1)} {Q : M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3, Definitional.Semantics.satisfies Semantics.interpretation (((ρ.push x1).push x2).push x3) φ ↔
      Q x1 x2 x3) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.forallE (.forallE (.forallE φ))) ↔
      ∀ x1 x2 x3, Q x1 x2 x3 :=
  forall_congr' fun x1 => forall_congr' fun x2 => forall_congr' (h x1 x2)

theorem sp_all4 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1)} {Q : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4,
      Definitional.Semantics.satisfies Semantics.interpretation ((((ρ.push x1).push x2).push x3).push x4) φ ↔
        Q x1 x2 x3 x4) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.forallE (.forallE (.forallE (.forallE φ)))) ↔
      ∀ x1 x2 x3 x4, Q x1 x2 x3 x4 :=
  forall_congr' fun x1 => forall_congr' fun x2 => forall_congr' fun x3 => forall_congr' (h x1 x2 x3)

theorem sp_all6 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1 + 1 + 1)}
    {Q : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4 x5 x6,
      Definitional.Semantics.satisfies Semantics.interpretation
          ((((((ρ.push x1).push x2).push x3).push x4).push x5).push x6) φ ↔
        Q x1 x2 x3 x4 x5 x6) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE φ)))))) ↔
      ∀ x1 x2 x3 x4 x5 x6, Q x1 x2 x3 x4 x5 x6 :=
  forall_congr' fun x1 => forall_congr' fun x2 => forall_congr' fun x3 =>
    forall_congr' fun x4 => forall_congr' fun x5 => forall_congr' (h x1 x2 x3 x4 x5)

theorem sp_all8 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)}
    {Q : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4 x5 x6 x7 x8,
      Definitional.Semantics.satisfies Semantics.interpretation
          ((((((((ρ.push x1).push x2).push x3).push x4).push x5).push x6).push x7).push x8) φ ↔
        Q x1 x2 x3 x4 x5 x6 x7 x8) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE φ)))))))) ↔
      ∀ x1 x2 x3 x4 x5 x6 x7 x8, Q x1 x2 x3 x4 x5 x6 x7 x8 :=
  forall_congr' fun x1 => forall_congr' fun x2 => forall_congr' fun x3 =>
    forall_congr' fun x4 => forall_congr' fun x5 => forall_congr' fun x6 =>
      forall_congr' fun x7 => forall_congr' (h x1 x2 x3 x4 x5 x6 x7)

theorem sp_ex1 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1)} {Q : M.Domain → Prop}
    (h : ∀ x1, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push x1) φ ↔ Q x1) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.existsE φ) ↔ ∃ x1, Q x1 :=
  exists_congr h

theorem sp_ex2 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1)} {Q : M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2, Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push x1).push x2) φ ↔
      Q x1 x2) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.existsE (.existsE φ)) ↔
      ∃ x1 x2, Q x1 x2 :=
  exists_congr fun x1 => exists_congr (h x1)

theorem sp_ex3 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1)} {Q : M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3, Definitional.Semantics.satisfies Semantics.interpretation (((ρ.push x1).push x2).push x3) φ ↔
      Q x1 x2 x3) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (.existsE (.existsE (.existsE φ))) ↔
      ∃ x1 x2 x3, Q x1 x2 x3 :=
  exists_congr fun x1 => exists_congr fun x2 => exists_congr (h x1 x2)

theorem sp_ex4 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1)} {Q : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4,
      Definitional.Semantics.satisfies Semantics.interpretation ((((ρ.push x1).push x2).push x3).push x4) φ ↔
        Q x1 x2 x3 x4) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.existsE (.existsE (.existsE (.existsE φ)))) ↔
      ∃ x1 x2 x3 x4, Q x1 x2 x3 x4 :=
  exists_congr fun x1 => exists_congr fun x2 => exists_congr fun x3 => exists_congr (h x1 x2 x3)

theorem sp_ex6 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1 + 1 + 1)}
    {Q : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4 x5 x6,
      Definitional.Semantics.satisfies Semantics.interpretation
          ((((((ρ.push x1).push x2).push x3).push x4).push x5).push x6) φ ↔
        Q x1 x2 x3 x4 x5 x6) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE φ)))))) ↔
      ∃ x1 x2 x3 x4 x5 x6, Q x1 x2 x3 x4 x5 x6 :=
  exists_congr fun x1 => exists_congr fun x2 => exists_congr fun x3 =>
    exists_congr fun x4 => exists_congr fun x5 => exists_congr (h x1 x2 x3 x4 x5)

theorem sp_ex8 {M : Structure} {s d} {ρ : Env M d}
    {φ : Formula s (d + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)}
    {Q : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (h : ∀ x1 x2 x3 x4 x5 x6 x7 x8,
      Definitional.Semantics.satisfies Semantics.interpretation
          ((((((((ρ.push x1).push x2).push x3).push x4).push x5).push x6).push x7).push x8) φ ↔
        Q x1 x2 x3 x4 x5 x6 x7 x8) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ
        (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE φ)))))))) ↔
      ∃ x1 x2 x3 x4 x5 x6 x7 x8, Q x1 x2 x3 x4 x5 x6 x7 x8 :=
  exists_congr fun x1 => exists_congr fun x2 => exists_congr fun x3 =>
    exists_congr fun x4 => exists_congr fun x5 => exists_congr fun x6 =>
      exists_congr fun x7 => exists_congr (h x1 x2 x3 x4 x5 x6 x7)

/-- 按给定有限枚举取析取，证据记录实际命中的成员。 -/
def sp_any_m {α : Type _} {s d} (L : List α) (f : α → Formula s d) : Formula s d :=
  L.foldr (fun k p => .disj (f k) p) .falsum

@[simp] theorem sp_any_closed_l {α : Type _} {s d} (L : List α) (f : α → Formula s d)
    (h : ∀ k, (f k).FreeClosed) : (sp_any_m L f).FreeClosed := by
  induction L with
  | nil => trivial
  | cons k L ih => exact ⟨h k, ih⟩

theorem sp_any_sat_l {α : Type _} {M : Structure} {s d} {ρ : Env M d} (L : List α)
    {f : α → Formula s d} {P : α → Prop}
    (h : ∀ i, Definitional.Semantics.satisfies Semantics.interpretation ρ (f i) ↔ P i) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (sp_any_m L f) ↔ (∃ i ∈ L, P i) := by
  induction L with
  | nil => exact ⟨False.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | cons i L ih =>
    refine (or_congr (h i) ih).trans ?_
    constructor
    · rintro (p | ⟨j, hj, p⟩)
      · exact ⟨i, .head _, p⟩
      · exact ⟨j, .tail _ hj, p⟩
    · rintro ⟨j, hj, p⟩
      cases hj with
      | head => exact .inl p
      | tail _ hL => exact .inr ⟨j, hL, p⟩

def sp_cons {α : Type _} {n} (x : α) (v : Fin n → α) : Fin (n+1) → α := Fin.cases x v

def sp_nil_m (d : Nat) : Fin 0 → Term d := Fin.elim0

theorem sp_nil_eval_l {M : Structure} {d} (ρ : Env M d) :
    ∀ i, (sp_nil_m d i).eval ρ = (Fin.elim0 i : M.Domain) := fun i => i.elim0

theorem sp_cons_eval_l {M : Structure} {d n} {ρ : Env M d} {t : Term d} {v : Fin n → Term d} {x}
    {w : Fin n → M.Domain} (h : t.eval ρ = x) (g : ∀ i, (v i).eval ρ = w i) :
    ∀ i, (sp_cons t v i).eval ρ = sp_cons x w i := Fin.cases h g

@[simp] theorem sp_nil_closed_l {d} (i : Fin 0) : (sp_nil_m d i).freeSupport = [] := i.elim0

@[simp] theorem sp_cons_closed_l {d n} (t : Term d) (v : Fin n → Term d) :
    (∀ i, (sp_cons t v i).freeSupport = []) ↔ t.freeSupport = [] ∧ ∀ i, (v i).freeSupport = [] :=
  ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨h, hv⟩ => Fin.cases h hv⟩

end YesMetaZFC.SetTheory.Surface
