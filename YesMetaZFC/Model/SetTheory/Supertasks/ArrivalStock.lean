import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalShift

import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalSlack

/-! # 从一次严格降和得到任意晚的固定质量

每个未来最低余量时刻，实取和与原前缀和之差完全来自等待项。
若两极限不同，在任意晚处都有一批同号、有限并且允许整体预留的项，
其总量有统一正下界。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Stock_l (b : Plan) (a : Nat → M) (c : M) :=
  ∀ s, ∃ D n, Late_l D s ∧ End_l D n ∧ Reserve_l b D ∧ Positive_l a D ∧ c < mass_l a D n

defₛ KeepPos_l (a : Nat → M) (D : Bits) : Bits := fun i => D i ∧ 0 ≤ a i

variable {a : Nat → M} {D : Bits} {L T : M} {b f : Plan}

theoremₛ waiting_sum_l (growth : Front_l b) (p : Permitted_l b f) (a : Nat → M) (n : Nat) :
    total_l a (b n) - total_l (a ∘ f) n ≤ mass_l a (KeepPos_l a (Wait_l b f n)) (b n) := by
  have e := prefix_sum_l (n := b n) (m := n) a p.1.1 (fun _ h => p.holds_l growth h)
  have u : total_l a (b n) ≤ mass_l a (Gone_l f n) (b n) +
      mass_l a (KeepPos_l a (Wait_l b f n)) (b n) := by
    unfold mass_l
    rw [← total_add_l]
    apply total_le_l
    intro i l
    by_cases yes : Gone_l f n i <;> by_cases pos : 0 ≤ a i <;>
      simp [KeepPos_l,Wait_l,l,yes,pos] <;> grind
  grind

theoremₛ Attains_l.stock_l (h : Attains_l b a T) (growth : Front_l b)
    (shrink : Shrink_l M) (orig : Limit_l (total_l a) L) (lt : T < L) :
    ∃ c, 0 < c ∧ Stock_l b a c := by
  obtain ⟨f,ok,conv⟩ := h
  obtain ⟨ε,pe,ee⟩ := shrink (L-T) (by grind)
  obtain ⟨δ,pd,tiny⟩ := shrink ε pe
  obtain ⟨u,v⟩ := conv δ pd
  obtain ⟨w,z⟩ := orig δ pd
  refine ⟨ε,pe,fun s => ?_⟩
  obtain ⟨m,late⟩ := ok.late_l s
  obtain ⟨n,l,mark⟩ := minima_l b (m+u+w)
  let D := KeepPos_l a (Wait_l b f n)
  refine ⟨D,b n,fun j o => late n (by omega) _ o.1,fun _ o => o.1.1,
    (ok.reserve_l growth mark).sub_l (fun _ g => g.1),fun _ g => g.2,?_⟩
  have a1 := v n (by omega)
  have high := growth.1 n
  have a2 := z (b n) (by omega)
  have y : total_l a (b n) - total_l (a ∘ f) n ≤ mass_l a D (b n) :=
    waiting_sum_l growth ok a n
  grind

/-- 原项趋零时，固定数目的尾项之和可以任意小。 -/
theoremₛ tail_l (shrink : Shrink_l M) (null : Limit_l a 0) (k : Nat)
    (ε : M) (pe : 0 < ε) :
    ∃ s, ∀ D, Late_l D s → ∀ n, tally_l D n ≤ k → mass_l a D n < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨0,fun D _ n e => ?_⟩
    have none i (l : i < n) : ¬ D i := fun t =>
      Nat.not_lt_of_ge (Nat.le_trans e (Nat.zero_le _)) (tally_lt_l t l)
    have eq : mass_l a D n = total_l (fun _ => (0 : M)) n :=
      total_eq_l fun i l => ite_eq_right (none i l)
    rw [eq,total_zero_l]
    exact pe
  | succ k ih =>
    obtain ⟨δ,pd,x⟩ := shrink ε pe
    obtain ⟨b,g⟩ := ih δ pd
    obtain ⟨m,h⟩ := null δ pd
    refine ⟨b+m,fun D late n le => ?_⟩
    have u : ∀ j, D j → b ≤ j := fun j e => Nat.le_trans (Nat.le_add_right _ _) (late j e)
    induction n with
    | zero => exact pe
    | succ n inner =>
      rw [tally_l] at le
      rw [mass_next_l]
      by_cases d : D n
      · rw [ite_eq_left d] at le ⊢
        have l := late n d
        have r := g D u n (by omega)
        have q := h n (by omega)
        grind
      rw [ite_eq_right d] at le ⊢
      rw [AddCommMonoid.add_zero]
      exact inner le

end YesMetaZFC.SetTheory.Supertasks.Arrival
