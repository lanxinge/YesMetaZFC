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

/-- 一份读法记录各个叶子的解释以及它们在量词下使用的赋值。 -/
inductive Sp_read {M : Structure} {s : Nat} : {d : Nat} → Env M d → Formula s d → Prop → Prop where
  | leaf {ρ φ P} : (Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P) → Sp_read ρ φ P
  | neg {ρ φ P} : Sp_read ρ φ P → Sp_read ρ (.neg φ) (¬ P)
  | conj {ρ φ ψ P Q} : Sp_read ρ φ P → Sp_read ρ ψ Q → Sp_read ρ (.conj φ ψ) (P ∧ Q)
  | disj {ρ φ ψ P Q} : Sp_read ρ φ P → Sp_read ρ ψ Q → Sp_read ρ (.disj φ ψ) (P ∨ Q)
  | imp {ρ φ ψ P Q} : Sp_read ρ φ P → Sp_read ρ ψ Q → Sp_read ρ (.imp φ ψ) (P → Q)
  | iff {ρ φ ψ P Q} : Sp_read ρ φ P → Sp_read ρ ψ Q → Sp_read ρ (.iff φ ψ) (P ↔ Q)
  | all {d} {ρ : Env M d} {φ} {P : M.Domain → Prop} :
      (∀ x, Sp_read (ρ.push x) φ (P x)) → Sp_read ρ (.forallE φ) (∀ x, P x)
  | ex {d} {ρ : Env M d} {φ} {P : M.Domain → Prop} :
      (∀ x, Sp_read (ρ.push x) φ (P x)) → Sp_read ρ (.existsE φ) (∃ x, P x)

/-- 公式族的布尔参数在元语言中分支；两边共用同一次选择。 -/
theorem sp_if_l {M : Structure} {s d} {ρ : Env M d} (b : Bool) {φ ψ : Formula s d} {P Q}
    (h : Sp_read ρ φ P) (k : Sp_read ρ ψ Q) :
    Sp_read ρ (if b then φ else ψ) (if b then P else Q) := by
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

/-- 在任意结构、任意赋值下，对象公式成立当且仅当所生成的模型命题成立。 -/
theorem sp_sound_l {M : Structure} {s d} {ρ : Env M d} {φ : Formula s d} {P}
    (r : Sp_read ρ φ P) : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P := by
  induction r with
  | leaf h => exact h
  | neg _ h => exact not_congr h
  | conj _ _ h k => exact and_congr h k
  | disj _ _ h k => exact or_congr h k
  | imp _ _ h k => exact imp_congr h k
  | iff _ _ h k => exact ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩
  | all _ h => exact forall_congr' h
  | ex _ h => exact exists_congr h

/-- 按给定有限枚举取析取，证据记录实际命中的成员。 -/
def sp_any_m {α : Type _} {s d} (L : List α) (f : α → Formula s d) : Formula s d :=
  L.foldr (fun k p => .disj (f k) p) .falsum

@[simp] theorem sp_any_closed_l {α : Type _} {s d} (L : List α) (f : α → Formula s d)
    (h : ∀ k, (f k).FreeClosed) : (sp_any_m L f).FreeClosed := by
  induction L with
  | nil => trivial
  | cons k L ih => exact ⟨h k, ih⟩

theorem sp_any_l {α : Type _} {M : Structure} {s d} {ρ : Env M d} (L : List α)
    {f : α → Formula s d} {P : α → Prop} (h : ∀ i, Sp_read ρ (f i) (P i)) :
    Sp_read ρ (sp_any_m L f) (∃ i ∈ L, P i) := by
  apply Sp_read.leaf
  induction L with
  | nil => exact ⟨False.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | cons i L ih =>
    refine (or_congr (sp_sound_l (h i)) ih).trans ?_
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
