import YesMetaZFC.Model.SetTheory.Supertasks.FixedTargets
import YesMetaZFC.Model.SetTheory.Supertasks.UrnSlack
import YesMetaZFC.Model.SetTheory.Supertasks.GammaScales

/-! # 固定终态还剩多少个自由轮次

若某次前缀恰好只到达了需要取走的球，所有日程的已取集合必须相同。
前后两次都恰好时，中间的操作唯一。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
open Masks Classical

defₛ Loose_l (K : Nat) (S : Bits) (n : Nat) := n < tally_l (fun x => ¬ S x) (K*n)
defₛ Open_l (K : Nat) (S : Bits) (i : Nat) := Loose_l K S (i+1)
defₛ Approx_l (r : Plan) (G : Nat → Plan) := Imitates_l r id G

variable {K n : Nat} {r g : Plan} {S : Bits}

theoremₛ required_l (h : Realizes_l K S r) (i : Nat) : ¬ S (r i) := by
  rw [← h.2]
  exact fun v => v _ rfl

theoremₛ tight_l (h : Realizes_l K S r) (tight : ¬ Loose_l K S n)
    {x : Nat} (arrival : x < K*n) (needed : ¬ S x) : Gone_l r n x := by
  apply Classical.byContradiction
  intro no
  have bound : tally_l (fun z => Gone_l r n z ∨ z = x) (K*n) ≤
      tally_l (fun z => ¬ S z) (K*n) := by
    apply tally_mono_l
    rintro _ _ (⟨i,_,rfl⟩|rfl)
    · exact required_l h _
    exact needed
  rw [tally_add_l no,ite_eq_left arrival,h.1.count_l] at bound
  exact tight bound

theoremₛ forced_l (a : Realizes_l K S r) (b : Realizes_l K S g)
    (before : ¬ Loose_l K S n) (after : ¬ Open_l K S n) : r n = g n := by
  have past := tight_l b after (a.1.2 n) (required_l a n)
  rcases (gone_succ_l _ _ _).mp past with v|e
  · obtain ⟨i,l,e⟩ := v
    have available : r n < K*n :=
      e ▸ Nat.lt_of_lt_of_le (b.1.2 i) (Nat.mul_le_mul_left K l)
    obtain ⟨j,q,t⟩ := tight_l a before available (required_l a n)
    exact (Nat.ne_of_lt q (a.1.1 t)).elim
  exact e

theoremₛ mismatch_bound_l (a : Realizes_l K S r) (b : Realizes_l K S g) (n : Nat) :
    mismatches_l r g n ≤ 2*tally_l (Open_l K S) n := by
  have eq m : tally_l (Loose_l K S) (m+1) = tally_l (Open_l K S) m := by
    induction m with
    | zero => simp [tally_l,Loose_l]
    | succ m ih => rw [tally_l,ih,tally_l.eq_2 (Open_l K S) m]; rfl
  have u := tally_bound_l (Loose_l K S) (Nat.le_succ n)
  rw [eq] at u
  have e : mismatches_l r g n ≤ tally_l (Loose_l K S) n + tally_l (Open_l K S) n := by
    apply tally_cover_l
    intro i d
    by_cases t : Loose_l K S i
    · exact Or.inl t
    exact Or.inr (Classical.byContradiction (fun c => d (forced_l a b t c)))
  omega

theoremₛ low_l (h : Gamma.Trace.Low_l (Open_l K S)) (a : Realizes_l K S r) :
    ∀ p b : Nat, ∃ n, b ≤ n ∧ ∀ g, Realizes_l K S g → p*mismatches_l r g n ≤ n := by
  intro p b
  obtain ⟨n,l,e⟩ := h (2*p) b
  refine ⟨n,l,fun g t => Nat.le_trans (Nat.mul_le_mul_left p (mismatch_bound_l a t n)) ?_⟩
  rw [← Nat.mul_assoc,Nat.mul_comm p]
  exact e

theoremₛ approx_all_l (h : Gamma.Trace.Low_l (Open_l K S)) (a : Realizes_l K S r)
    {G : Nat → Plan} (b : ∀ j, Realizes_l K S (G j)) : Approx_l r G := by
  intro p m
  obtain ⟨n,l,e⟩ := low_l h a p m
  exact ⟨n,l,l,e _ (b n)⟩

/-- 从空余时间中每隔一个取一个，所选轮次不会相邻。 -/
defₛ EveryOther_l (A : Bits) (i : Nat) := A i ∧ tally_l A i % 2 = 0

theoremₛ half_l (A : Bits) (n : Nat) :
    2*tally_l (EveryOther_l A) n = tally_l A n + tally_l A n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_l,tally_l.eq_2 A]
    by_cases p : A n
    · simp only [EveryOther_l,p,true_and,ite_true]
      split <;> omega
    · simp only [EveryOther_l,p,false_and,ite_false,Nat.add_zero]
      exact ih

theoremₛ separated_l {A : Bits} {i} (h : EveryOther_l A i) : ¬ EveryOther_l A (i+1) := by
  intro c
  have e := c.2
  rw [tally_l,ite_eq_left h.1] at e
  have := h.2
  omega

theoremₛ fifo_l (h : Capacity_l K S) :
    ∃ r, Realizes_l K S r ∧ ∀ i, Open_l K S i → r (i+1) < K*(i+1) := by
  let Q (i : Nat) := ¬ S i
  obtain ⟨f,g⟩ := Classical.axiomOfChoice fun i =>
    rank_l Q (k := i) (n := K*(i+1)) (h (i+1))
  have inj : Function.Injective f := fun i j e => (g i).2.2.symm.trans
    ((congrArg (tally_l Q) e).trans (g j).2.2)
  refine ⟨f,⟨⟨inj,fun i => (g i).1⟩,funext fun x => propext ⟨?_,?_⟩⟩,fun i u => ?_⟩
  · intro never
    apply Classical.byContradiction
    intro v
    exact never (tally_l Q x) (same_rank_l (g _).2.1 v (g _).2.2)
  · exact fun s i e => (g i).2.1 (e ▸ s)
  · obtain ⟨j,l,v,e⟩ := rank_l Q u
    rwa [same_rank_l (g (i+1)).2.1 v ((g (i+1)).2.2.trans e.symm)]

end YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
