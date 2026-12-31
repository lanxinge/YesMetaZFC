import PeakRecover
import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Turns

/-! # 辅助块的专用坐标在单调扫过时必到达幅度一 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open Urn Arrival

variable {s : ℕ → ℝ} {c : Codes} {f r : Plan} {n i t k m : ℕ} {V : Table Cell}

theorem auxiliary_l (s : ℕ → ℝ) (c : Codes) (bad : n % 4 ≠ 0) :
    coded_l s c n (guard n) = 1 ∧
      ∀ j, j ≠ n → coded_l s c j (guard n) = 0 := by
  constructor
  · simp [coded_l,bad,aux_l]
  intro j ne
  unfold coded_l
  split
  · rfl
  simp [aux_l,guard,ne.symm]

theorem away_l (a : ∀ j, j ≠ n → V j (guard n) = 0)
    (out : t ≤ left_l n ∨ left_l (n+1) ≤ t) : level_l V t (guard n) = 0 := by
  by_cases eq : t = left_l n
  · rw [eq,zero_l]
  have ne : owner_l t ≠ n := by
    intro e
    obtain ⟨u,v⟩ := where_l t
    rw [e] at u v
    omega
  rw [level_l,a _ ne,mul_zero]

theorem supported_l (a : ∀ j, j ≠ n → V j (guard n) = 0)
    (v : series_l V i (guard n) ≠ 0) : left_l n ≤ i ∧ i < left_l (n+1) := by
  by_contra bad
  exact v (by rw [series_l,away_l a (by omega),away_l a (by omega),sub_self])

theorem all_done_l (q : Function.Bijective f) (a : ∀ j, j ≠ n → V j (guard n) = 0)
    (all : ∀ i, i < left_l (n+1) → Gone_l f t i) :
    read_l V f t (guard n) = 0 := by
  classical
  obtain ⟨b,w⟩ := finite_bound_l f t
  let N := b+left_l (n+1)
  let x i := series_l V i (guard n)
  have eq : mass_l x (Gone_l f t) N = total_l x N := by
    apply total_eq_l
    intro i _
    by_cases yes : Gone_l f t i
    · exact ite_eq_left yes
    exact (ite_eq_right yes).trans (by
      symm
      exact Classical.byContradiction fun bad => yes (all _ (supported_l a bad).2))
  change VellemanReal.sums_l (x ∘ f) t = 0
  rw [VellemanReal.sums_total_l,prefix_sum_l _ q.1 (n := N)
    (fun i u => (w i u).trans_le (Nat.le_add_right _ _)),eq]
  unfold x
  rw [raw_sum_l,away_l a (Or.inr (Nat.le_add_left _ _))]

theorem front_value_l (q : Function.Bijective f)
    (a : ∀ j, j ≠ n → V j (guard n) = 0) (hit : V n (guard n) = 1)
    (cut : ∀ i, left_l n ≤ i → i < left_l (n+1) → (Gone_l f t i ↔ i < peak_l n)) :
    read_l V f t (guard n) = 1 := by
  classical
  obtain ⟨b,w⟩ := finite_bound_l f t
  let N := b+peak_l n
  let x i := series_l V i (guard n)
  have eq : mass_l x (Gone_l f t) N = mass_l x (fun i => i < peak_l n) N := by
    apply total_eq_l
    intro i _
    by_cases yes : x i = 0
    · simp [yes]
    obtain ⟨l,r⟩ := supported_l a yes
    by_cases before : i < peak_l n <;> simp [before,cut _ l r]
  change VellemanReal.sums_l (x ∘ f) t = 1
  rw [VellemanReal.sums_total_l,prefix_sum_l _ q.1 (n := N)
    (fun i u => (w i u).trans_le (Nat.le_add_right _ _)),eq,head_l _ (Nat.le_add_left _ _)]
  unfold x
  rw [raw_sum_l,high_l,hit]

theorem back_value_l (q : Function.Bijective f)
    (a : ∀ j, j ≠ n → V j (guard n) = 0) (hit : V n (guard n) = 1)
    (cut : ∀ i, left_l n ≤ i → i < left_l (n+1) → (Gone_l f t i ↔ peak_l n ≤ i)) :
    read_l V f t (guard n) = -1 := by
  classical
  obtain ⟨b,w⟩ := finite_bound_l f t
  let N := b+left_l (n+1)
  let x i := series_l V i (guard n)
  have eq : mass_l x (Gone_l f t) N + mass_l x (fun i => i < peak_l n) N = total_l x N := by
    unfold mass_l
    rw [← total_add_l]
    apply total_eq_l
    intro i _
    by_cases yes : x i = 0
    · simp [yes]
    obtain ⟨l,r⟩ := supported_l a yes
    rcases lt_or_ge i (peak_l n) with v|v
    · simp [v,cut _ l r,v.not_ge]
    simp [v,cut _ l r,v.not_gt]
  change VellemanReal.sums_l (x ∘ f) t = -1
  rw [VellemanReal.sums_total_l,prefix_sum_l _ q.1 (n := N)
    (fun i u => (w i u).trans_le (Nat.le_add_right _ _))]
  have pe : peak_l n ≤ N := (last_l n).le.trans (Nat.le_add_left _ _)
  rw [head_l _ pe] at eq
  unfold x at *
  rw [raw_sum_l,raw_sum_l,high_l,hit,away_l a (Or.inr (Nat.le_add_left _ _))] at eq
  linarith


structure Guarded_l (V : Table Cell) : Prop where
  idle : ∀ n, n%4 ≠ 0 → V n = aux_l n
  clear : ∀ n, n%4 ≠ 0 → ∀ j, j ≠ n → V j (guard n) = 0

theorem smooth_jump_l {a b : ℕ} (p : Probe_l f r a b) (bad : n%4 ≠ 0)
    (g : Guarded_l V) (v : Smooth_l r (left_l n) (left_l (n+1))) :
    ∃ t, r (peak_l n) ≤ t ∧ |read_l V f t (guard n)| = 1 := by
  have hit : V n (guard n) = 1 := by simp [g.idle n bad,aux_l]
  have away := g.clear n bad
  have lo := Peak.first_l n
  have hi := last_l n
  rcases v.order_l p.inj_l with up|down
  · refine ⟨r (peak_l n),le_rfl,?_⟩
    have e i (l : left_l n ≤ i) (u : i < left_l (n+1)) :
        Gone_l f (r (peak_l n)) i ↔ i < peak_l n := by
      rw [p.time_l]
      refine ⟨fun h => ?_,fun x => up i _ l x hi⟩
      rcases lt_trichotomy i (peak_l n) with z|z|z
      · exact z
      · subst i; omega
      exact ((up _ _ lo.le z u).not_ge h.le).elim
    rw [front_value_l p.perm away hit e,abs_one]
  refine ⟨r (peak_l n)+1,Nat.le_succ _,?_⟩
  have e i (l : left_l n ≤ i) (u : i < left_l (n+1)) :
      Gone_l f (r (peak_l n)+1) i ↔ peak_l n ≤ i := by
    rw [p.time_l]
    constructor
    · intro w
      by_contra! z
      have := down _ _ l z hi
      omega
    intro g
    rcases eq_or_lt_of_le g with h|h
    · subst i; omega
    have := down _ _ lo.le h u
    omega
  rw [back_value_l p.perm away hit e,abs_neg,abs_one]

theorem raw_at_l (q : Function.Bijective f) (eq : Gone_l f t = (fun i => i < t)) (y : Cell) :
    read_l V f t y = level_l V t y := by
  let x i := series_l V i y
  change VellemanReal.sums_l (x ∘ f) t = _
  have small i (l : i < t) : f i < t := by
    have v : Gone_l f t (f i) := ⟨i,l,rfl⟩
    rw [eq] at v
    exact v
  rw [VellemanReal.sums_total_l,prefix_sum_l _ q.1 small,eq,head_l _ le_rfl]
  exact raw_sum_l _ _ _

theorem guard_zero_l {Y : Cell → ℝ} (g : Guarded_l V) (q : Function.Bijective f) (bad : n%4 ≠ 0)
    (h : Weak_l (read_l V f) Y) : Y (guard n) = 0 := by
  obtain ⟨K,v⟩ := bounds_l q (left_l (n+1))
  apply tendsto_nhds_unique (h _)
  exact tendsto_nhds_of_eventually_eq (eventually_atTop.mpr
    ⟨K,fun t l => all_done_l q (g.clear n bad) (fun i w => v _ l i w.le)⟩)

theorem no_smooth_l {a b N : ℕ} {Y : Cell → ℝ} (g : Guarded_l V) (p : Probe_l f r a b)
    (bad : n%4 ≠ 0) (l : a ≤ left_l n)
    (h : Weak_l (read_l V f) Y)
    (far : ∀ i, a ≤ i → N ≤ r i)
    (near : ∀ t, N ≤ t → ∀ y, |read_l V f t y-Y y| < 1) :
    ¬ Smooth_l r (left_l n) (left_l (n+1)) := by
  intro v
  obtain ⟨t,y,e⟩ := smooth_jump_l p bad g v
  have w := near t ((far _ (l.trans (Peak.first_l _).le)).trans y) (guard n)
  rw [guard_zero_l g p.perm bad h,sub_zero,e] at w
  exact (lt_irrefl _ w)

theorem Guarded_l.barrier_l {Y : Cell → ℝ} (guards : Guarded_l V) (q : Good_l 2 f)
    (h : Uniform_l (read_l V f) Y) : Y = (fun _ => 0) := by
  funext y
  apply Classical.byContradiction
  intro ne
  have nz : 0 < |Y y| := abs_pos.mpr ne
  obtain ⟨N,near⟩ := h _ (lt_min nz one_pos)
  have hl := uniform_weak_l h
  obtain ⟨J,firstSeen⟩ := bounds_l q.1 0
  obtain ⟨M,used⟩ := finite_bound_l f (N+J)
  choose r inv using q.1.2
  let u := 4*(M+N)+1
  let a := left_l u
  let b := left_l (u+3)
  have large : M+N ≤ a := by
    have w := starts_l.high_l u
    unfold a
    unfold u at *
    omega
  have far i (l : a ≤ i) : N+J ≤ r i := by
    by_contra! w
    have z := used _ w
    rw [inv] at z
    omega
  have avoid t (l : a ≤ t) (k : t < b) :
      Gone_l f t ≠ (fun i => i < t) := by
    intro full
    have g : u ≤ owner_l t := le_of_not_gt fun v =>
      (where_l t).2.not_ge ((starts_l.le_l v).trans l)
    have d : owner_l t < u+3 := lt_of_not_ge fun v =>
      k.not_ge ((starts_l.le_l v).trans (where_l t).1)
    have bad : owner_l t % 4 ≠ 0 := by unfold u at g d; omega
    have low : aux_l (owner_l t) y = 0 := by
      by_cases e : y = guard (owner_l t)
      · have zero := guard_zero_l guards q.1 bad hl
        rw [← e] at zero
        exact (ne zero).elim
      exact ite_eq_right e
    have bound := (near t (by omega) y).trans_le (min_le_left _ _)
    rw [raw_at_l q.1 full,level_l,guards.idle _ bad,low,mul_zero,
      zero_sub,abs_neg] at bound
    exact (lt_irrefl _ bound)
  have probe : Probe_l f r a b := ⟨q.1,inv,q.2,
    fun i l _ => firstSeen (r i) (by have := far i l; omega) _ le_rfl,avoid⟩
  have no n (l : u ≤ n) (z : n%4 ≠ 0) :
      ¬ Smooth_l r (left_l n) (left_l (n+1)) :=
    no_smooth_l (N := N) guards probe z (starts_l.le_l l) hl
      (fun i v => (Nat.le_add_right N J).trans (far i v))
      (fun t lt i => (near t lt i).trans_le (min_le_right _ _))
  rcases probe.smooth_l (left_l (u+1)) (left_l (u+2)) with v|v|v
  · exact no u le_rfl (by unfold u; omega) v
  · exact no (u+1) (by omega) (by unfold u; omega) v
  exact no (u+2) (by omega) (by unfold u; omega) v


theorem guard_barrier_l {Y : Cell → ℝ} (q : Good_l 2 f)
    (h : Uniform_l (read_l (coded_l s c) f) Y) : Y = (fun _ => 0) := by
  have g : Guarded_l (coded_l s c) := ⟨fun n bad => ite_eq_right bad,
    fun _ bad => (auxiliary_l s c bad).2⟩
  exact g.barrier_l q h

end
end YesMetaZFC.PeakLimits
