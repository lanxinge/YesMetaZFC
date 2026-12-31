import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Batches

/-! # 有界段数亏损时，有限交换就够用 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel Arrival Lean.Grind
variable {b f σ : Plan} {m n d : Nat}

theoremₛ align_l (p : Full_l σ) (d : Nat) :
    ∃ f, Full_l f ∧ (∀ i, i < d → f i = i) ∧ ∃ n, ∀ i, n ≤ i → f i = σ i := by
  induction d with
  | zero => exact ⟨σ,p,fun _ _ => by omega,0,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨f,πf,early,n,late⟩ := ih
    obtain ⟨j,e⟩ := πf.2 d
    have high : d ≤ j := Nat.le_of_not_gt fun l => Nat.ne_of_lt l ((early j l).symm.trans e)
    refine ⟨_,πf.exchange_l d j,fun i l => ?_,n+d+j+1,fun i l => ?_⟩
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
      · simpa only [exchange_l,ite_true] using e
      simp only [exchange_l,Nat.ne_of_lt lt,show i ≠ j by omega,ite_false]
      exact early _ lt
    simp only [exchange_l,show i ≠ d by omega,show i ≠ j by omega,ite_false]
    exact late _ (by omega)

theoremₛ aligned_within_l (pos : ∀ n, 1 ≤ b (n+1))
    (low : ∀ t, t ≤ b t+d) (p : Function.Injective f) (h : ∀ i, i < d+1 → f i = i) :
    Within_l b f := by
  have no : tally_l (Break_l f) d = 0 := by
    have e := tally_mono_l (P := Break_l f) (Q := fun _ => False) (n := d) (by
      intro i l v
      exact v (by rw [h _ (Nat.succ_lt_succ l),h _ (by omega)]))
    rw [tally_empty_l] at e
    omega
  intro t
  cases t with
  | zero => exact empty_pieces_l _ _
  | succ t =>
    apply (tips_via_order_l p t).weaken_l
    have u := tally_gap_l (Break_l f) t d
    have z := pos t
    have w := low (t+1)
    omega

theoremₛ aligned_sets_l (p : Full_l f) (q : Full_l σ) (eq : ∀ i, n ≤ i → f i = σ i)
    (l : n ≤ m) : Gone_l f m = Gone_l σ m := by
  have one {f g : Plan} (inj : Function.Injective f) (all : Function.Surjective g)
      (e : ∀ i, n ≤ i → f i = g i) {i} (x : Gone_l f m i) : Gone_l g m i := by
    obtain ⟨j,r,v⟩ := x
    obtain ⟨k,w⟩ := all i
    refine ⟨k,Nat.lt_of_not_ge fun h => ?_,w⟩
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le r h) (inj (v.trans (w.symm.trans (e _ (Nat.le_trans l h)).symm)))
  exact funext fun _ => propext ⟨one p.1 q.2 eq,one q.1 p.2 (fun i u => (eq i u).symm)⟩

universe u
theoremₛ BoundedLoss_l.align_l (h : BoundedLoss_l b) (pos : ∀ n, 1 ≤ b (n+1))
    (q : Full_l σ) : ∃ f, Full_l f ∧ Within_l b f ∧ ∃ n, ∀ m, n ≤ m →
      ∀ {M : Type u} [IntModule M] (a : Nat → M), total_l (a ∘ f) m = total_l (a ∘ σ) m := by
  obtain ⟨d,low⟩ := h
  obtain ⟨f,p,early,n,e⟩ := Velleman.align_l q (d+1)
  refine ⟨f,p,aligned_within_l pos low p.1 early,n,fun m l => ?_⟩
  intro M _ a
  obtain ⟨x,v⟩ := finite_bound_l f m
  obtain ⟨y,w⟩ := finite_bound_l σ m
  rw [prefix_sum_l a p.1 (n := x+y) (fun i u => Nat.lt_of_lt_of_le (v i u) (Nat.le_add_right _ _)),
    prefix_sum_l a q.1 (n := x+y) (fun i u => Nat.lt_of_lt_of_le (w i u) (Nat.le_add_left _ _)),
    aligned_sets_l p q e l]

end YesMetaZFC.SetTheory.Supertasks.Velleman
