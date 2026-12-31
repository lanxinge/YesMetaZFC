import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalOrder

import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # 从任意许可排列读出尾部最低余量

未来的余量从不低于当前值时，当前尚未取出的所有已到达项，
在每一时刻都可以整体预留。这样的时刻在任意远处存在。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical

def spare_l (b : Plan) (n : Nat) := b n-n
defₛ Minimum_l (b : Plan) (n : Nat) := ∀ m, n ≤ m → spare_l b n ≤ spare_l b m
defₛ Wait_l (b f : Plan) (n : Nat) : Bits := fun i => i < b n ∧ ¬ Gone_l f n i
defₛ Late_l (D : Bits) (s : Nat) := ∀ i, D i → s ≤ i
defₛ End_l (D : Bits) (s : Nat) := ∀ i, D i → i < s

variable {b f : Plan} {s n : Nat} {D : Bits}

theoremₛ minima_l (b : Plan) : Often_l (Minimum_l b) := by
  intro s
  let P y := ∃ i, s ≤ i ∧ spare_l b i = y
  obtain ⟨m,_,⟨i,l,rfl⟩,least⟩ := first_l (P := P) (n := spare_l b s) ⟨s,Nat.le_refl _,rfl⟩
  exact ⟨i,l,fun j h => Nat.le_of_not_gt fun e => least _ e ⟨j,Nat.le_trans l h,rfl⟩⟩

theoremₛ Reserve_l.sub_l (h : Reserve_l b D) {E : Bits} (sub : ∀ i, E i → D i) :
    Reserve_l b E := fun n => Nat.le_trans
      (Nat.add_le_add_left (tally_mono_l (fun i _ => sub i)) _) (h n)

theoremₛ Permitted_l.holds_l (p : Permitted_l b f) (growth : Front_l b)
    {i : Nat} (l : i < n) : f i < b n :=
  Nat.lt_of_lt_of_le (p.2 i) (growth.2 _ _ l)

theoremₛ Permitted_l.balance_l (p : Permitted_l b f) (growth : Front_l b) (n : Nat) :
    tally_l (Wait_l b f n) (b n) + n = b n := by
  have w : tally_l (Wait_l b f n) (b n) =
      tally_l (fun i => ¬ Gone_l f n i) (b n) :=
    tally_agree_l (fun _ l => and_iff_right l)
  have c := tally_compl_l (Gone_l f n) (b n)
  rw [gone_count_l p.1.1 (fun _ l => p.holds_l growth l)] at c
  omega

theoremₛ Permitted_l.reserve_l (p : Permitted_l b f) (growth : Front_l b)
    (h : Minimum_l b n) : Reserve_l b (Wait_l b f n) := by
  intro m
  rcases Nat.le_total m n with l|l
  · have sub : tally_l (Wait_l b f n) (b m) ≤ tally_l (Wait_l b f m) (b m) := by
      apply tally_mono_l
      rintro _ r ⟨_,no⟩
      exact ⟨r,fun ⟨i,s,v⟩ => no ⟨i,Nat.lt_of_lt_of_le s l,v⟩⟩
    have c := p.balance_l growth m
    omega
  · have e := no_after_l (P := Wait_l b f n) (fun _ v => v.1) (growth.2 _ _ l)
    have a := p.balance_l growth n
    have u := h m l
    have v := growth.1 m
    unfold spare_l at u
    omega

theoremₛ Permitted_l.late_l (p : Permitted_l b f) (s : Nat) :
    ∃ t, ∀ n, t ≤ n → Late_l (Wait_l b f n) s := by
  obtain ⟨g,v⟩ := Classical.axiomOfChoice p.1.2
  obtain ⟨t,l⟩ := finite_bound_l g s
  exact ⟨t,fun n a i h => Nat.le_of_not_lt fun r =>
    h.2 ⟨g i,Nat.lt_of_lt_of_le (l i r) a,v i⟩⟩

end YesMetaZFC.SetTheory.Supertasks.Arrival
