import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Summation

/-! # 在任意晚处用一次小脉冲迫使重排部分和重新摆动 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival
variable {f : Plan} {s t m : Nat} {P : Bits} {Y : Path} {e : Rat}

theoremₛ enough_changes_l (unbounded : ¬ Bounded_l f) (perm : Hotel.Full_l f)
    (s K : Nat) :
    ∃ t m, s ≤ t ∧ s < m ∧ (∀ i, i ≤ s → Gone_l f t i) ∧
      (∀ i, i < t → f i < m) ∧ K ≤ changes_l (Gone_l f t) m := by
  obtain ⟨b,u⟩ := bounds_l perm s
  obtain ⟨r,x⟩ := finite_bound_l f (b+s)
  have hit : ∃ t n, K+r < changes_l (Gone_l f t) n := by
    apply Classical.byContradiction
    intro no
    exact unbounded ⟨K+r,fun t n => Nat.le_of_not_gt fun v => no ⟨t,n,v⟩⟩
  obtain ⟨t,n,l⟩ := hit
  have high : b+s ≤ t := by
    apply Nat.le_of_not_gt
    intro early
    have miss i (h : r ≤ i) : ¬ Gone_l f t i := fun ⟨j,a,v⟩ =>
      Nat.not_lt_of_ge h (v ▸ x j (Nat.lt_trans a early))
    have small : changes_l (Gone_l f t) n ≤ r :=
      Gamma.short_l fun i h _ bad => bad (iff_of_false (miss i h) (miss (i+1) (by omega)))
    omega
  obtain ⟨M,v⟩ := finite_bound_l f t
  have a := changes_le_l (Gone_l f t) (show n ≤ n+M+s+1 by omega)
  exact ⟨t,n+M+s+1,by omega,by omega,u _ (by omega),
    fun i q => Nat.lt_of_lt_of_le (v _ q) (by omega),by omega⟩

theoremₛ enough_scale_l (k : Nat) : ∃ K : Nat, 1 ≤ (K : Rat)*height_l k := by
  induction k with
  | zero => exact ⟨1,by change (1 : Rat) ≤ 1*1; grind⟩
  | succ k ih =>
    obtain ⟨N,v⟩ := ih
    exact ⟨N+N,by rw [Rat.natCast_add,half_l]; grind⟩

theoremₛ pulse_l (h : ∀ i, i ≤ s → P i)
    (v : ∀ i, s ≤ i → i < m → Y (i+1) = if P i then e else -e) :
    total_l (edge_l P Y) m = (changes_l P m : Rat)*e := by
  induction m with
  | zero =>
    have z : changes_l P 0 = 0 := rfl
    rw [total_l,z]
    grind
  | succ m ih =>
    have u := ih (fun i l g => v i l (Nat.lt_succ_of_lt g))
    have step : changes_l P (m+1) = changes_l P m + if Switch_l P m then 1 else 0 := rfl
    rw [total_l,u,step]
    by_cases yes : Switch_l P m
    · have late : s ≤ m := Nat.le_of_not_gt (fun q =>
        yes (iff_of_true (h m (Nat.le_of_lt q)) (h _ q)))
      rw [ite_eq_left yes,Rat.natCast_add]
      have val := v m late (Nat.lt_succ_self m)
      unfold Switch_l at yes
      by_cases x : P m <;> by_cases y : P (m+1) <;>
        simp only [edge_l,gate_l,x,y,ite_true,ite_false] at * <;> grind
    rw [ite_eq_right yes,Nat.add_zero,edge_zero_l Y (Classical.byContradiction yes)]
    grind

theoremₛ rest_l (h : ∀ i, i ≤ s → P i)
    (v : ∀ i, s ≤ i → i < m → Y (i+1) = 0) :
    total_l (edge_l P Y) m = 0 := by
  have eq i (l : i < m) : edge_l P Y i = 0 := by
    by_cases p : s ≤ i
    · simp only [edge_l,gate_l,v i p l,ite_self]
      grind
    exact edge_zero_l _ (iff_of_true (h _ (by omega)) (h _ (by omega)))
  exact (total_eq_l (c := fun _ => 0) eq).trans (total_zero_l _)

defₛ Pulse_l (f : Plan) (k s r : Nat) (z : Path) :=
  s < r ∧ (∀ i, s ≤ i → i < r → Near_l (height_l k) (z i)) ∧
    ∀ Y : Path, Y 0 = 0 → (∀ i, s ≤ i → i < r → Y (i+1) = z i) →
      ∃ t u, s ≤ t ∧ t < u ∧ 1 ≤ total_l (step_l Y ∘ f) t ∧ total_l (step_l Y ∘ f) u = 0

theoremₛ build_pulse_l (unbounded : ¬ Bounded_l f) (perm : Hotel.Full_l f)
    (k s : Nat) : ∃ r z, Pulse_l f k s r z := by
  obtain ⟨K,v⟩ := enough_scale_l k
  obtain ⟨t,m,st,sm,l,b,g⟩ := enough_changes_l unbounded perm s K
  obtain ⟨w,y⟩ := bounds_l perm m
  let u := w+t+1
  obtain ⟨a,p⟩ := finite_bound_l f u
  let r := a+m
  let z i := if i < m then (if Gone_l f t i then height_l k else -height_l k) else 0
  have high : m ≤ r := Nat.le_add_left _ _
  have fit i (q : i < u) : f i < r := Nat.lt_of_lt_of_le (p _ q) (Nat.le_add_right _ _)
  refine ⟨r,z,by omega,?_,fun Y init h => ?_⟩
  · intro i _ _
    have := pos_l k
    unfold z Near_l
    split <;> first | grind | split <;> grind
  refine ⟨t,u,st,by unfold u; omega,?_,?_⟩
  · have eq := at_cut_l perm.1 t m b Y
    have value := pulse_l (Y := Y) (m := m) (e := height_l k) l (fun i j o => by
      rw [h i j (by omega)]
      exact ite_eq_left o)
    rw [value,init,gate_l,ite_self] at eq
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr g)
      (Rat.le_of_lt (pos_l k))
    grind
  have eq := at_cut_l perm.1 u r fit Y
  have value := rest_l (Y := Y) (m := r) (y u (by unfold u; omega)) (fun i q d => by
    rw [h i (by omega) d]
    exact ite_eq_right (Nat.not_lt_of_ge q))
  rw [value,init,gate_l,ite_self] at eq
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
