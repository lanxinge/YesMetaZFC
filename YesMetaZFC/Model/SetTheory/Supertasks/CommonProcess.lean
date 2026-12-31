import YesMetaZFC.Model.SetTheory.Supertasks.Hotel
import YesMetaZFC.Model.SetTheory.Supertasks.LampFlips

/-! # 罐子、旅馆与灯的同一个标准过程

第 n 次观察时，前 n 个住客入住已取走的球号，第 n 个住客暂住
唯一未取的低号房间。其余人原地不动。编号从 0 开始。
-/
namespace YesMetaZFC.SetTheory.Supertasks
open Urn Hotel

noncomputable def hotel_l (c : Nat → Prop) (n i : Nat) : Nat :=
  if i < n then take_l c i else if i = n then hold_l c n else i

theoremₛ early_l (c : Nat → Prop) {i n} (l : i < n) :
    take_l c i ≤ n ∧ take_l c i ≠ hold_l c n :=
  (hold_gone_l c n _).mp ⟨i,l,rfl⟩

theoremₛ hotel_full_l (c : Nat → Prop) (n : Nat) :
    Full_l (hotel_l c n) ∧ FiniteMove_l (hotel_l c n) := by
  have hn := hold_le_l c n
  have home (i : Nat) (l : n < i) : hotel_l c n i = i :=
    by simp [hotel_l,Nat.ne_of_gt l,Nat.not_lt_of_ge (Nat.le_of_lt l)]
  refine ⟨⟨?_,?_⟩,n+1,home⟩
  · intro i j
    have casesAt k :
        (k < n ∧ hotel_l c n k = take_l c k ∧ take_l c k ≤ n ∧ take_l c k ≠ hold_l c n) ∨
        (k = n ∧ hotel_l c n k = hold_l c n) ∨ (n < k ∧ hotel_l c n k = k) := by
      rcases Nat.lt_trichotomy k n with l | e | l
      · exact Or.inl ⟨l,ite_eq_left l,early_l c l⟩
      · exact Or.inr (Or.inl ⟨e,by simp [hotel_l,e]⟩)
      · exact Or.inr (Or.inr ⟨l,home _ l⟩)
    intro t
    rcases casesAt i with ⟨_,l,_,_⟩ | a | a <;>
      rcases casesAt j with ⟨_,r,_,_⟩ | b | b
    · exact (hold_legal_l c).1 (l.symm.trans (t.trans r))
    all_goals omega
  · intro x
    by_cases l : n < x
    · exact ⟨x,home _ l⟩
    by_cases e : x = hold_l c n
    · exact ⟨n,by simp [hotel_l,e]⟩
    obtain ⟨i,v,p⟩ := (hold_gone_l c n x).mpr ⟨Nat.le_of_not_lt l,e⟩
    exact ⟨i,by simp [hotel_l,v,p]⟩

theoremₛ hotel_limit_l (c : Nat → Prop) : Converges_l (hotel_l c) (take_l c) :=
  fun i => ⟨i+1,fun _ l => ite_eq_left l⟩

theoremₛ room_iff_ball_l (c : Nat → Prop) (x : Nat) :
    Escape_l (hotel_l c) x ↔ Left_l (take_l c) x :=
  ((hotel_limit_l c).escape_iff_l x).symm.trans
    ⟨fun no i e => no ⟨i,e⟩,fun p ⟨i,e⟩ => p i e⟩

theoremₛ common_l (c : Nat → Prop) :
    (∀ n, Full_l (hotel_l c n) ∧ FiniteMove_l (hotel_l c n)) ∧
    Converges_l (hotel_l c) (take_l c) ∧
    ((¬ Lamp.Stable_l (Lamp.light_l c)) ↔ (∀ x, ¬ Escape_l (hotel_l c) x)) ∧
    ∀ x, Escape_l (hotel_l c) x ↔ Left_l (take_l c) x := by
  refine ⟨hotel_full_l c,hotel_limit_l c,?_,room_iff_ball_l c⟩
  exact (Lamp.same_events_l c).trans
    (forall_congr' fun i => not_congr (room_iff_ball_l _ i).symm)

end YesMetaZFC.SetTheory.Supertasks
