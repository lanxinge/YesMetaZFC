import YesMetaZFC.Model.SetTheory.Multiverse.GapWidth

/-! # 保持无限间隔的外部插值 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

/-- 同一内部有界区间中的标记，最左侧和相邻两点间都有无限余量。 -/
structure Spaced_l (N : Structure.{u}) (ν d H : N.Domain) (g : Nat → N.Domain) : Prop where
  top : N.mem H ν
  inside : ∀ i, N.mem (g i) H
  first : Wide_l N d (g 0)
  next : ∀ i, Wide_l N (g i) (g (i+1))

variable {N : Structure.{u}} {ν d H : N.Domain} {g : Nat → N.Domain}
  (Z : N.Models ZF) (w : N.IsOmega ν) (ns : ¬ Omega_std_d ν)

include Z w in
theoremₛ Spaced_l.increasing_l (s : Spaced_l N ν d H g) : Increasing_l N ν g := by
  let kp := ZF.modelsKP Z
  have all i := w.transitive kp _ s.top _ (s.inside i)
  refine ⟨all,?_⟩
  intro i j l
  induction j with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact (s.next i).1
    · exact ((w.isOrdinal kp).mem (all _)).transitive _ (s.next j).1 _ (ih a)

include Z w in
theoremₛ Spaced_l.left_l (s : Spaced_l N ν d H g) (i : Nat) : Wide_l N d (g i) := by
  have less := s.increasing_l Z w
  cases i with
  | zero => exact s.first
  | succ i => exact s.first.extend_l Z w (less.1 _) (less.2 _ _ (Nat.zero_lt_succ _))

include Z w in
theoremₛ Spaced_l.gap_l (s : Spaced_l N ν d H g) {i j} (l : i < j) : Wide_l N (g i) (g j) := by
  have less := s.increasing_l Z w
  rcases Nat.eq_or_lt_of_le l with e | a
  · exact e ▸ s.next i
  · exact (s.next i).extend_l Z w (less.1 _) (less.2 _ _ a)

/-- 分步选择下一点。携带尚未触及的右端点所提供的余量。 -/
private theorem walk_l (P : Nat → N.Domain → Prop) (R : Nat → N.Domain → N.Domain → Prop)
    (start : P 0 d) (one : ∀ n x, P n x → ∃ y, R n x y ∧ P (n+1) y) :
    ∃ a : Nat → N.Domain, a 0 = d ∧ ∀ n, R n (a n) (a (n+1)) := by
  have pick n x : ∃ y, P n x → R n x y ∧ P (n+1) y := by
    by_cases p : P n x
    · exact (one n x p).imp fun y h _ => h
    · exact ⟨d,fun e => (p e).elim⟩
  obtain ⟨F,rule⟩ := Classical.axiomOfChoice fun n => Classical.axiomOfChoice (pick n)
  let a : Nat → N.Domain := Nat.rec d F
  have ok n : P n (a n) := by
    induction n with
    | zero => exact start
    | succ n ih => exact (rule _ _ ih).2
  exact ⟨a,rfl,fun n => (rule _ _ (ok n)).1⟩

include Z w ns in
theoremₛ unanchored_l (Hn : N.mem H ν) (wide : Wide_l N d H) :
    ∃ g, Spaced_l N ν d H g := by
  obtain ⟨a,e,choice⟩ := walk_l (N := N) (fun _ x => Wide_l N x H)
    (fun _ x y => Wide_l N x y ∧ N.mem y H) wide (by
      intro n x v
      obtain ⟨y,l,r⟩ := v.split_l Z w ns
      exact ⟨y,⟨l,r.1⟩,r⟩)
  exact ⟨fun i => a (i+1),Hn,fun i => (choice i).2,e ▸ (choice 0).1,fun i => (choice (i+1)).1⟩

private theorem next_index_l {f} (u : Strict_l f) :
    ∃ t : Nat → Nat, (∀ i, t (f i) = i) ∧
      ∀ n, (n = f (t n) → t n < t (n+1)) ∧ (n ≠ f (t n) → t n = t (n+1)) := by
  obtain ⟨t,least⟩ := Classical.axiomOfChoice fun n =>
    least_index_l (P := fun i => n ≤ f i) ⟨n,u.high_l n⟩
  refine ⟨t,?_,fun n => ?_⟩
  · intro i
    exact Nat.le_antisymm ((least (f i)).2 i (Nat.le_refl _))
      (Nat.le_of_not_lt fun l => Nat.not_lt_of_ge (least _).1 (u _ _ l))
  · have l := (least n).1
    have r := (least (n+1)).1
    have up := (least n).2 _ (Nat.le_of_succ_le r)
    constructor
    · intro e
      exact Nat.lt_of_le_of_ne up fun bad => by rw [← bad] at r; omega
    · intro e
      exact Nat.le_antisymm up ((least _).2 _ (Nat.lt_of_le_of_ne l e))

include Z w ns in
/-- 不改变旧标记，在指定序号处插入新点。每个新间隔仍能继续插入。
名单中的点在所有旧标记以外，要求它们继续留在标记以外。 -/
theoremₛ Spaced_l.interpolate_l (old : Spaced_l N ν d H g)
    {f} (u : Strict_l f) (L : List N.Domain) (clean : ∀ i, g i ∉ L) :
    ∃ h, Spaced_l N ν d H h ∧ (∀ i, h (f i) = g i) ∧ ∀ i, h i ∉ L := by
  obtain ⟨t,anchor,law⟩ := next_index_l u
  let kp := ZF.modelsKP Z
  have rise := old.increasing_l Z w
  let P n x := Wide_l N x (g (t n))
  let R n x y := Wide_l N x y ∧ N.mem y H ∧ y ∉ L ∧ (n = f (t n) → y = g (t n))
  have one n x (v : P n x) : ∃ y, R n x y ∧ P (n+1) y := by
    by_cases hit : n = f (t n)
    · exact ⟨g (t n),⟨v,old.inside _,clean _,fun _ => rfl⟩,old.gap_l Z w ((law n).1 hit)⟩
    obtain ⟨b,l,r,allowed⟩ := Wide_l.avoid_l Z w ns (rise.1 _) v L
    refine ⟨b,⟨l,((w.isOrdinal kp).mem old.top).transitive _ (old.inside _) _ r.1,allowed,
      fun e => (hit e).elim⟩,?_⟩
    unfold P
    rw [← (law n).2 hit]
    exact r
  obtain ⟨a,e,choice⟩ := walk_l P R (old.left_l Z w _) one
  refine ⟨fun i => a (i+1),⟨old.top,fun i => (choice i).2.1,e ▸ (choice 0).1,
    fun i => (choice (i+1)).1⟩,?_,fun i => (choice i).2.2.1⟩
  intro i
  have b := (choice (f i)).2.2.2
  rw [anchor] at b
  exact b rfl

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
