import YesMetaZFC.Tactic.Core
import Lean.Elab.Tactic.Omega

/-! # 公平抛币树上，逐路径读数与均值

节点用倒写的有限抛币史表示，最近的一次排在表头。
全程只用自然数。深度 n 各叶值的总和除以 2^n 就是有限阶段均值。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Coin
open Classical

abbrev Toss := Nat → Bool
abbrev Value := List Bool → Nat

def hist_l (x : Toss) : Nat → List Bool
  | 0 => []
  | n+1 => x n :: hist_l x n

defₛ Fair_l (M : Value) : Prop := ∀ w, M (false::w) + M (true::w) = 2 * M w

defₛ Vanish_l (M : Value) (x : Toss) : Prop :=
  ∃ m, ∀ k, m ≤ k → M (hist_l x k) = 0

defₛ Closed_l (C : Toss → Prop) : Prop :=
  ∀ x, (∀ n, ∃ y, C y ∧ hist_l y n = hist_l x n) → C x

def total_l (M : Value) : Nat → List Bool → Nat
  | 0, w => M w
  | n+1, w => total_l M n (false::w) + total_l M n (true::w)

theoremₛ hist_length_l (x : Toss) (n : Nat) : (hist_l x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist_l,ih]

variable {M : Value} {C : Toss → Prop}

theoremₛ Fair_l.total_l (fair : Fair_l M) (n : Nat) (w : List Bool) :
    Coin.total_l M n w = 2^n * M w := by
  induction n generalizing w with
  | zero => simp [Coin.total_l]
  | succ n ih =>
    rw [Coin.total_l,ih,ih,← Nat.mul_add,fair,Nat.pow_succ,Nat.mul_assoc]

theoremₛ Fair_l.persist_l (fair : Fair_l M) (x : Toss) {n} (dead : M (hist_l x n) = 0) :
    ∀ m, n ≤ m → M (hist_l x m) = 0 := by
  intro m l
  induction l with
  | refl => exact dead
  | @step k h ih =>
    have f := fair (hist_l x k)
    rw [hist_l]
    cases x k <;> omega

theoremₛ Fair_l.live_iff_l (fair : Fair_l M) (x : Toss) :
    ¬ Vanish_l M x ↔ ∀ n, 0 < M (hist_l x n) := by
  constructor
  · exact fun p n => Nat.pos_of_ne_zero (fun h => p ⟨n,fair.persist_l x h⟩)
  · exact fun p ⟨n,t⟩ => Nat.ne_of_gt (p n) (t _ (Nat.le_refl _))

theoremₛ Fair_l.closed_l (fair : Fair_l M) : Closed_l (fun x => ¬ Vanish_l M x) := by
  intro x all
  apply (fair.live_iff_l _).mpr
  intro n
  obtain ⟨y,a,e⟩ := all n
  rw [← e]
  exact (fair.live_iff_l _).mp a n

/-- 每个节点选较大的子值，会得到一条从不下降的无限路径。 -/
theoremₛ Fair_l.ray_l (fair : Fair_l M) : ∃ x : Toss, ∀ n, M [] ≤ M (hist_l x n) := by
  let choice w := decide (M (false::w) < M (true::w))
  let s : Nat → List Bool := Nat.rec [] (fun _ w => choice w :: w)
  let x n := choice (s n)
  have eq n : hist_l x n = s n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_l,ih]
  refine ⟨x,fun n => ?_⟩
  rw [eq]
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have f := fair (s i)
    change M [] ≤ M (choice (s i) :: s i)
    by_cases p : M (false::s i) < M (true::s i)
    · rw [show choice (s i) = true from decide_eq_true p]; omega
    · rw [show choice (s i) = false from decide_eq_false p]; omega

defₛ Active_l (C : Toss → Prop) (w : List Bool) : Prop := ∃ x, C x ∧ hist_l x w.length = w

theoremₛ child_l (C : Toss → Prop) (w : List Bool) :
    Active_l C w ↔ Active_l C (false::w) ∨ Active_l C (true::w) := by
  constructor
  · rintro ⟨x,p,h⟩
    have a : Active_l C (x w.length::w) := ⟨x,p,by rw [List.length_cons,hist_l,h]⟩
    cases e : x w.length with
    | false => exact Or.inl (e ▸ a)
    | true => exact Or.inr (e ▸ a)
  · rintro (⟨x,p,a⟩|⟨x,p,a⟩) <;> rw [List.length_cons,hist_l] at a <;>
      exact ⟨x,p,(List.cons.inj a).2⟩

/-- 两侧都活时平分质量，只有一侧活时把全部质量送入那一侧。 -/
noncomputable def capital_l (C : Toss → Prop) : Value
  | [] => if Active_l C [] then 1 else 0
  | b::w =>
    if Active_l C (b::w) then
      if Active_l C ((!b)::w) then capital_l C w else 2 * capital_l C w
    else 0

theoremₛ positive_l (C : Toss → Prop) (w : List Bool) :
    0 < capital_l C w ↔ Active_l C w := by
  induction w with
  | nil =>
    by_cases a : Active_l C [] <;> simp [capital_l,a]
  | cons b w ih =>
    rw [capital_l]
    by_cases a : Active_l C (b::w)
    · have parent : Active_l C w := by
        apply (child_l C w).mpr
        cases b with
        | false => exact Or.inl a
        | true => exact Or.inr a
      have pos := ih.mpr parent
      rw [ite_eq_left a]
      exact iff_of_true (by split <;> omega) a
    · rw [ite_eq_right a]
      exact iff_of_false (Nat.lt_irrefl _) a

theoremₛ capital_fair_l (C : Toss → Prop) : Fair_l (capital_l C) := by
  intro w
  have h := (positive_l C w).trans (child_l C w)
  by_cases a : Active_l C (false::w) <;> by_cases b : Active_l C (true::w) <;>
    simp only [capital_l,Bool.not_false,Bool.not_true,a,b,ite_true,ite_false] <;>
    simp [a,b] at h <;> omega

theoremₛ capital_live_l (closed : Closed_l C) (x : Toss) :
    ¬ Vanish_l (capital_l C) x ↔ C x := by
  rw [(capital_fair_l C).live_iff_l]
  simp only [positive_l,Active_l,hist_length_l]
  exact ⟨closed x,fun h n => ⟨x,h,rfl⟩⟩

/-- 根值固定为 1。不能最终归零的路径集恰好遍历非空闭集。 -/
theoremₛ support_iff_l (C : Toss → Prop) :
    (∃ M, Fair_l M ∧ M [] = 1 ∧ ∀ x, ¬ Vanish_l M x ↔ C x) ↔
      Closed_l C ∧ ∃ x, C x := by
  constructor
  · rintro ⟨M,fair,init,read⟩
    have eq : (fun x => ¬ Vanish_l M x) = C := funext fun x => propext (read x)
    obtain ⟨x,good⟩ := fair.ray_l
    refine ⟨eq ▸ fair.closed_l,x,(read _).mp ((fair.live_iff_l _).mpr fun n => ?_)⟩
    exact Nat.lt_of_lt_of_le (by omega) (good n)
  · rintro ⟨closed,x,h⟩
    have live : Active_l C [] := ⟨x,h,rfl⟩
    exact ⟨_,capital_fair_l C,by simp only [capital_l,live,ite_true],capital_live_l closed⟩

/-- 一个孤立的无限路径已经足以保留全部有限层均值。 -/
def double_l : Value
  | [] => 1
  | false::w => 2 * double_l w
  | true::_ => 0

theoremₛ double_fair_l : Fair_l double_l := fun _ => rfl

theoremₛ double_sum_l (n : Nat) : total_l double_l n [] = 2^n := by
  rw [double_fair_l.total_l]
  simp [double_l]

theoremₛ double_only_l (x : Toss) :
    ¬ Vanish_l double_l x ↔ ∀ n, x n = false := by
  rw [double_fair_l.live_iff_l]
  constructor
  · intro all n
    have p := all (n+1)
    rw [hist_l] at p
    cases e : x n with
    | false => rfl
    | true => rw [e,double_l] at p; omega
  · intro all n
    induction n with
    | zero => exact Nat.zero_lt_succ _
    | succ i ih => rw [hist_l,all,double_l]; omega

/-- 去掉父子之间的公平条件，只在第一次正面出现的那一层赋正值。 -/
def spike_l (a : Nat → Nat) : Value
  | true::w => if true ∈ w then 0 else 2^(w.length+1) * a w.length
  | _ => 0

theoremₛ spike_tree_l (a : Nat → Nat) (n : Nat) (w : List Bool) :
    total_l (spike_l a) (n+1) w =
      if true ∈ w then 0 else 2^(n+w.length+1) * a (n+w.length) := by
  induction n generalizing w with
  | zero =>
    simp only [total_l,spike_l,Nat.zero_add]
  | succ n ih =>
    rw [total_l,ih,ih]
    by_cases v : true ∈ w <;>
      simp [v,show n+1+w.length = n+(w.length+1) by omega]

theoremₛ spike_vanish_l (a : Nat → Nat) (x : Toss) : Vanish_l (spike_l a) x := by
  by_cases hit : ∃ n, x n = true
  · obtain ⟨i,p⟩ := hit
    have old k (l : i < k) : true ∈ hist_l x k := by
      induction k with
      | zero => exact (Nat.not_lt_zero _ l).elim
      | succ k ih =>
        rw [hist_l,List.mem_cons]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | t
        · exact Or.inl p.symm
        · exact Or.inr (ih t)
    refine ⟨i+2,?_⟩
    rintro (_ | k) l
    · omega
    · rw [hist_l]
      have p := old k (by omega)
      cases x k <;> simp [spike_l,p]
  · refine ⟨0,?_⟩
    rintro (_ | n) _
    · rfl
    · rw [hist_l]
      cases v : x n with
      | false => rfl
      | true => exact (hit ⟨n,v⟩).elim

/-- 每条路径最终恒为零，但有限层均值却可以是任意预定的自然数列。 -/
theoremₛ arbitrary_mean_l (a : Nat → Nat) :
    ∃ M, (∀ x, Vanish_l M x) ∧ ∀ n, total_l M (n+1) [] = 2^(n+1) * a n := by
  exact ⟨spike_l a,spike_vanish_l a,fun n => by simp [spike_tree_l]⟩

end YesMetaZFC.SetTheory.Supertasks.Coin
