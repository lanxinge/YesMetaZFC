import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Transfer
import YesMetaZFC.Model.SetTheory.Supertasks.EditUrn

/-! # 已读原下标集中的区间数与读取顺序中的断点

每个有限非空整数区间分量恰有一个右端点。即使区间以零开头，
用右端点计数也与区间数完全一致。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Tip_l (P : Bits) (i : Nat) := P i ∧ ¬ P (i+1)
defₛ Pieces_l (P : Bits) (k : Nat) := ∀ m, tally_l (Tip_l P) m ≤ k
defₛ Within_l (b f : Plan) := ∀ n, Pieces_l (Gone_l f n) (b n)
defₛ Break_l (f : Plan) (i : Nat) := f (i+1) ≠ f i+1
defₛ Escapes_l (b : Plan) := ∀ k, ∃ s, ∀ t, s ≤ t → k ≤ b t

variable {n m i k : Nat} {f b : Plan} {P : Bits}

theoremₛ Pieces_l.weaken_l (p : Pieces_l P k) (u : k ≤ m) : Pieces_l P m :=
  fun n => Nat.le_trans (p n) u

theoremₛ tips_change_l (P : Bits) (m : Nat) :
    changes_l P m + (if P 0 then 1 else 0) =
      2*tally_l (Tip_l P) m + if P m then 1 else 0 := by
  induction m with
  | zero => simp only [changes_l,tally_l,Nat.mul_zero,Nat.zero_add]
  | succ m ih =>
    change changes_l P m + (if Switch_l P m then 1 else 0) + _ =
      2*(tally_l (Tip_l P) m + if Tip_l P m then 1 else 0) + _
    by_cases a : P m <;> by_cases d : P (m+1) <;>
      simp only [Switch_l,Tip_l,a,d,not_false_eq_true,not_true_eq_false,iff_false,iff_true,
        and_true,and_false,ite_true,ite_false] at * <;> omega

theoremₛ Pieces_l.changes_l (p : Pieces_l P k) (m : Nat) :
    Velleman.changes_l P m ≤ 2*k+1 := by
  have e := tips_change_l P m
  have l := p m
  split at e <;> split at e <;> omega

theoremₛ Bounded_l.runs_l (h : Bounded_l f) : ∃ k, Within_l (fun _ => k) f := by
  obtain ⟨k,u⟩ := h
  refine ⟨k+1,fun n m => ?_⟩
  change _ ≤ k+1
  have a := u n m
  have e := tips_change_l (Gone_l f n) m
  split at e <;> split at e <;> omega

theoremₛ Within_l.bounded_l (h : Within_l (fun _ => k) f) : Bounded_l f :=
  ⟨2*k+1,fun t m => (h t).changes_l m⟩

theoremₛ tips_via_order_l (inj : Function.Injective f) (n : Nat) :
    Pieces_l (Gone_l f (n+1)) (tally_l (Break_l f) n + 1) := by
  intro m
  obtain ⟨r,bound⟩ := finite_bound_l f (n+1)
  let D i := Break_l f i ∨ i = n
  have map : ∀ x, x < m+r → Tip_l (Gone_l f (n+1)) x → Selected_l f D (n+1) x := by
    rintro x _ ⟨⟨i,l,rfl⟩,no⟩
    refine ⟨i,l,?_,rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e | e
    · exact Or.inr e
    exact Or.inl fun z => no ⟨i+1,Nat.succ_lt_succ e,z⟩
  have size := selected_count_l inj D (n := n+1) (b := m+r) (fun i l => by
    have := bound i l
    omega)
  have a := Nat.le_trans (tally_bound_l _ (Nat.le_add_right m r)) (tally_mono_l map)
  rw [size] at a
  have last : D n := Or.inr rfl
  have s : tally_l D n ≤ tally_l (Break_l f) n :=
    tally_mono_l (fun _ l h => Or.resolve_right h (Nat.ne_of_lt l))
  conv at a => rhs; rw [tally_l,ite_eq_left last]
  omega

theoremₛ empty_pieces_l (f : Plan) (k : Nat) : Pieces_l (Gone_l f 0) k := by
  intro m
  have e : tally_l (Tip_l (Gone_l f 0)) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have no : ¬ Tip_l (Gone_l f 0) m := fun ⟨⟨_,l,_⟩,_⟩ => Nat.not_lt_zero _ l
      rw [tally_l,ite_eq_right no,ih]
  rw [e]
  exact Nat.zero_le _

end YesMetaZFC.SetTheory.Supertasks.Velleman
