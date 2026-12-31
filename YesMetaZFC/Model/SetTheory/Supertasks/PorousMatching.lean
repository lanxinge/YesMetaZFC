import YesMetaZFC.Model.SetTheory.Supertasks.PorousIdeals
import YesMetaZFC.Model.SetTheory.Supertasks.Hotel

/-! # 把各行的有限任务放到互不相交的位置

对每行只取一个子列。所有入选的集合两两不交，仍有无穷多空位。
部分匹配两侧各有无穷多空位时，按空位的秩补成双射。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical YesMetaZFC.Logic.Arithmetic.NatPairing

defₛ FreeLeft_l (R : Mask) : Bits := fun i => ∀ j, ¬ R i j
defₛ FreeRight_l (R : Mask) : Bits := fun j => ∀ i, ¬ R i j

theoremₛ matching_l (R : Mask)
    (fn : ∀ i j k, R i j → R i k → j = k)
    (inj : ∀ i j k, R i k → R j k → i = j)
    (left : Often_l (FreeLeft_l R)) (right : Often_l (FreeRight_l R)) :
    ∃ f, Hotel.Full_l f ∧ ∀ i j, R i j → f i = j := by
  let T i j := R i j ∨ (FreeLeft_l R i ∧ FreeRight_l R j ∧
    tally_l (FreeLeft_l R) i = tally_l (FreeRight_l R) j)
  have pick i : ∃ j, T i j := by
    by_cases yes : ∃ j, R i j
    · exact yes.imp (fun _ a => Or.inl a)
    obtain ⟨j,w,e⟩ := cofinal_rank_l right (tally_l (FreeLeft_l R) i)
    exact ⟨j,Or.inr ⟨fun k v => yes ⟨k,v⟩,w,e.symm⟩⟩
  have single i j k (v : T i j) (u : T i k) : j = k := by
    rcases v with a|⟨c,d,e⟩ <;> rcases u with b|⟨p,q,r⟩
    · exact fn i j k a b
    · exact (p j a).elim
    · exact (c k b).elim
    · exact same_rank_l d q (e.symm.trans r)
  obtain ⟨f,v⟩ := Classical.axiomOfChoice pick
  refine ⟨f,⟨?_,?_⟩,fun i j h => single i _ j (v i) (Or.inl h)⟩
  · intro i j e
    have w := v i
    rw [e] at w
    rcases w with a|⟨c,d,g⟩ <;> rcases v j with b|⟨p,q,r⟩
    · exact inj _ _ _ a b
    · exact (q i a).elim
    · exact (d j b).elim
    · exact same_rank_l c p (g.trans r.symm)
  · intro j
    by_cases yes : ∃ i, R i j
    · exact yes.imp (fun i a => single i _ j (v i) (Or.inl a))
    obtain ⟨i,w,e⟩ := cofinal_rank_l left (tally_l (FreeRight_l R) j)
    exact ⟨i,single i _ j (v i) (Or.inr ⟨w,fun k g => yes ⟨k,g⟩,e⟩)⟩

structure ThinRows_l (R : Nat → Mask) (v : Nat → Plan) : Prop where
  late : ∀ i n, n ≤ v i n
  disjoint : ∀ i n j m x, R i (v i n) x → R j (v j m) x → i = j ∧ n = m
  room : Often_l (fun x => ∀ i n, ¬ R i (v i n) x)

variable {R : Nat → Mask}

theoremₛ thin_rows_l (g : ∀ i, Moving_l (R i)) : ∃ v, ThinRows_l R v := by
  obtain ⟨_,v⟩ := Classical.axiomOfChoice g
  obtain ⟨b,lim⟩ := Classical.axiomOfChoice fun i =>
    Classical.axiomOfChoice fun n => (v i n).1.finite_l
  let t : Plan := Nat.rec 0 (fun k a => a + b (unpair_l k).1 (a+1) + 1)
  have step k : t k < t (k+1) := by
    change t k < t k + b (unpair_l k).1 (t k+1) + 1
    omega
  have high k : k ≤ t k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (step _)
  have mono {i j} (l : i ≤ j) : t i ≤ t j := by
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step _))
  let f (i n : Nat) := t (pair_l i n)+1
  have span i n x (p : R i (f i n) x) :
      t (pair_l i n) < x ∧ x < t (pair_l i n+1) := by
    refine ⟨(v i _).2 _ p,?_⟩
    change x < t (pair_l i n) + b (unpair_l (pair_l i n)).1 (f i n) + 1
    rw [unpair_pair_l]
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (lim i _ _ p)) (Nat.le_add_left _ _))
  refine ⟨f,fun i n => Nat.le_succ_of_le (Nat.le_trans (pair_le i n).2 (high _)),?_,?_⟩
  · intro i n j m x a c
    obtain ⟨h,w⟩ := span i n x a
    obtain ⟨l,q⟩ := span j m x c
    have e : pair_l i n = pair_l j m := by
      rcases Nat.lt_trichotomy (pair_l i n) (pair_l j m) with u|u|u
      · exact (Nat.not_lt_of_ge (Nat.le_trans (mono u) (Nat.le_of_lt l)) w).elim
      · exact u
      · exact (Nat.not_lt_of_ge (Nat.le_trans (mono u) (Nat.le_of_lt h)) q).elim
    have z := congrArg unpair_l e
    simpa only [unpair_pair_l,Prod.mk.injEq] using z
  · intro k
    refine ⟨t k,high k,fun i n p => ?_⟩
    obtain ⟨l,q⟩ := span i n _ p
    rcases Nat.lt_or_ge (pair_l i n) k with u|u
    · exact Nat.not_lt_of_ge (mono u) q
    · exact Nat.not_lt_of_ge (mono u) l

end YesMetaZFC.SetTheory.Supertasks.Porosity
