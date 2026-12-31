import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Singleton

/-! # 有限分部求和，把重排的影响集中到前缀边界 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival

noncomputable def gate_l (P : Bits) (i : Nat) (x : Rat) : Rat := if P i then x else 0
noncomputable def edge_l (P : Bits) (Y : Path) (i : Nat) :=
  gate_l P i (Y (i+1))-gate_l P (i+1) (Y (i+1))

defₛ Preserves_l (f : Plan) : Prop :=
  ∀ a : Path, Cauchy_l (total_l a) → Cauchy_l (total_l (a ∘ f))

variable {a Y : Path} {P : Bits} {m n i : Nat} {f : Plan}

theoremₛ summation_l (P : Bits) (Y : Path) (m : Nat) :
    mass_l (step_l Y) P m + gate_l P 0 (Y 0) =
      total_l (edge_l P Y) m + gate_l P m (Y m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mass_next_l,total_l.eq_2 (edge_l P Y) m,step_l,edge_l]
    unfold gate_l at *
    by_cases t : P m <;> simp only [t,ite_true,ite_false] at * <;> grind

theoremₛ at_cut_l (inj : Function.Injective f) (n m : Nat)
    (bound : ∀ i, i < n → f i < m) (Y : Path) :
    total_l (step_l Y ∘ f) n + gate_l (Gone_l f n) 0 (Y 0) =
      total_l (edge_l (Gone_l f n) Y) m := by
  rw [prefix_sum_l _ inj bound,summation_l]
  have no : ¬ Gone_l f n m := fun ⟨i,l,e⟩ => Nat.ne_of_lt (bound i l) e
  have eq : gate_l (Gone_l f n) m (Y m) = 0 := ite_eq_right no
  rw [eq]
  grind

theoremₛ step_total_l (a : Path) (d : Rat) :
    step_l (fun i => total_l a i-d) = a := by
  funext i
  simp only [step_l,total_l]
  grind

theoremₛ sum_step_l (Y : Path) (n : Nat) :
    total_l (step_l Y) n = Y n-Y 0 := by
  induction n with
  | zero => rw [total_l]; grind
  | succ n ih => rw [total_l,ih,step_l]; grind

theoremₛ edge_zero_l (Y : Path) (h : P i ↔ P (i+1)) : edge_l P Y i = 0 := by
  simp only [edge_l,gate_l,h]
  grind

theoremₛ edge_estimate_l {e : Rat} (p : 0 < e)
    (small : ∀ i, Switch_l P i → Near_l e (Y (i+1))) (m : Nat) :
    Near_l ((changes_l P m : Rat)*e) (total_l (edge_l P Y) m) := by
  induction m with
  | zero =>
    have z : changes_l P 0 = 0 := rfl
    rw [z,total_l]
    unfold Near_l
    grind
  | succ m ih =>
    have step : changes_l P (m+1) = changes_l P m + if Switch_l P m then 1 else 0 := rfl
    rw [total_l,step]
    by_cases yes : Switch_l P m
    · have b := small m yes
      have val : Near_l e (edge_l P Y m) := by
        unfold Near_l edge_l gate_l at *
        split <;> split <;> grind
      rw [ite_eq_left yes,Rat.natCast_add]
      unfold Near_l at *
      grind
    rw [ite_eq_right yes,Nat.add_zero,edge_zero_l Y (Classical.byContradiction yes)]
    unfold Near_l at *
    grind

theoremₛ bounds_l (perm : Hotel.Full_l f) (b : Nat) :
    ∃ s, ∀ t, s ≤ t → ∀ i, i ≤ b → Gone_l f t i := by
  obtain ⟨g,v⟩ := Classical.axiomOfChoice perm.2
  obtain ⟨s,w⟩ := finite_bound_l g (b+1)
  exact ⟨s,fun t l i u => ⟨g i,Nat.lt_of_lt_of_le (w _ (Nat.lt_succ_of_le u)) l,v i⟩⟩

theoremₛ Bounded_l.preserves_l (h : Bounded_l f) (perm : Hotel.Full_l f) :
    Preserves_l f := by
  obtain ⟨K,w⟩ := h
  intro a orig e pos
  have pk : 0 ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le K)
  have den : 0 < 2*(K : Rat)+1 := by grind
  let d := e/(2*(K : Rat)+1)
  have pd : 0 < d := (Rat.lt_div_iff den).mpr (by grind)
  have cap : d*(2*(K : Rat)+1) = e := Rat.div_mul_cancel (by grind)
  obtain ⟨b,u⟩ := orig d pd
  obtain ⟨s,p⟩ := bounds_l perm b
  let X n := total_l a n - total_l a b
  have late n (g : s ≤ n) : Near_l ((K : Rat)*d) (total_l (a ∘ f) n-total_l a b) := by
    obtain ⟨m,r⟩ := finite_bound_l f n
    have eq := at_cut_l perm.1 n m r X
    have same : step_l X = a := step_total_l _ _
    have z : gate_l (Gone_l f n) 0 (X 0) = 0-total_l a b := by
      rw [gate_l,ite_eq_left (p _ g _ (Nat.zero_le _))]
      rfl
    rw [same,z] at eq
    have bound j (hit : Switch_l (Gone_l f n) j) : Near_l d (X (j+1)) := by
      apply u _ _ (Nat.le_refl _)
      apply Nat.le_of_not_gt
      intro early
      exact hit (iff_of_true (p _ g _ (by omega)) (p _ g _ (by omega)))
    have est := (edge_estimate_l pd bound m).weaken_l
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (w n m)) (Rat.le_of_lt pd))
    rw [← eq] at est
    unfold Near_l at *
    grind
  refine ⟨s,fun i j l v => ?_⟩
  have first := late i l
  have last := late j (Nat.le_trans l v)
  unfold Near_l at *
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
