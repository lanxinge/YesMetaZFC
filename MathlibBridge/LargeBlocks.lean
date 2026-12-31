import Universal
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.ThreeRuns

/-! # 相同正负权重的级数可以只改顺序，使两段与三段出现不同范围 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Urn Arrival

variable {x z : ℕ → ℝ} {A B f g p q r s : Plan} {i j k t : ℕ} {L : ℝ}

def LargeBlocks_l (x : ℕ → ℝ) (g : Plan) : Prop :=
  Starts_l g ∧ ∀ k : ℕ, (k : ℝ)+1 < sums_l x (g (k+1)) - sums_l x (g k)

theorem large_blocks_l (u : Supply_l x) : ∃ g, LargeBlocks_l x g := by
  choose go a using fun (k i : ℕ) => u.high (sums_l x i + (k : ℝ) + 1)
  let g : Plan := Nat.rec 0 go
  have hi (k : ℕ) : (k : ℝ)+1 < sums_l x (g (k+1)) - sums_l x (g k) := by
    change _ < sums_l x (go k (g k)) - _
    linarith [a k (g k)]
  refine ⟨g,⟨rfl,fun k => ?_⟩,hi⟩
  exact lt_of_not_ge fun l => by linarith [u.mono_l l,hi k,Nat.cast_nonneg (α := ℝ) k]

theorem one_piece_sum_l (p : Function.Bijective f) (zero : Gone_l f t 0)
    (h : Pieces_l (Gone_l f t) 1) (x : ℕ → ℝ) :
    sums_l (x ∘ f) t = sums_l x t := by
  obtain ⟨n,w⟩ := finite_bound_l f t
  have l i (v : i < t) : f i < t+n := (w _ v).trans_le (Nat.le_add_left _ _)
  rw [sums_total_l,sums_total_l,prefix_sum_l _ p.1 l,initial_once_l p zero h,head_l _ (by omega)]

theorem one_no_l (v : ¬ Converges_l x) : AllowedSums_l (fun _ => 1) x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro L ⟨f,p,w,s⟩
  obtain ⟨n,h⟩ := bounds_l p 0
  apply v
  refine ⟨L,?_⟩
  change Tendsto (sums_l x) atTop (𝓝 L)
  exact s.congr' (eventually_atTop.mpr ⟨n,fun t l => one_piece_sum_l p (h _ l _ le_rfl) (w _) x⟩)

theorem two_nonneg_l (pos : ∀ t, 0 ≤ sums_l x t) (v : L ∈ AllowedSums_l (fun _ => 2) x) :
    0 ≤ L := by
  obtain ⟨f,p,w,s⟩ := v
  by_contra! no
  obtain ⟨m,u⟩ := Metric.tendsto_atTop.mp s _ (neg_pos.mpr no)
  obtain ⟨n,h⟩ := bounds_l p 0
  obtain ⟨t,l,e⟩ := often_drop_l (k := 0) p w (m+n)
  have near : dist (sums_l (x ∘ f) t) L < -L := u _ (by omega)
  rw [one_piece_sum_l p (h _ (by omega) _ le_rfl) e,Real.dist_eq,abs_lt] at near
  linarith [pos t]

theorem attained_tail_l (p : Function.Bijective f)
    (w : ∀ᶠ t in atTop, Pieces_l (Gone_l f t) k) (s : Ordered_l (x ∘ f) L) :
    L ∈ AllowedSums_l (fun _ => k) x := by
  obtain ⟨n,a⟩ := eventually_atTop.mp w
  obtain ⟨g,q,h,e⟩ := sort_first_l p a
  refine ⟨g,q,h,?_⟩
  have lim : Tendsto (sums_l (x ∘ f)) atTop (𝓝 L) := s
  apply lim.congr'
  filter_upwards [eventually_ge_atTop n] with t l
  obtain ⟨r,u⟩ := finite_bound_l f t
  obtain ⟨b,v⟩ := finite_bound_l g t
  rw [sums_total_l,sums_total_l,
    prefix_sum_l _ p.1 (n := r+b) (fun i z => (u i z).trans_le (Nat.le_add_right _ _)),
    prefix_sum_l _ q.1 (n := r+b) (fun i z => (v i z).trans_le (Nat.le_add_left _ _)),e t l]

theorem symmetric_layout_l (a : Starts_l g) :
    ∃ p q f, Layout_l g p q ∧ OrderedShuffle_l f ∧
      (∀ i, f (p i) = 2*i) ∧ ∀ i, f (q i) = 2*i+1 := by
  obtain ⟨p,q,h⟩ := layout_l a
  obtain ⟨f,pf,one,two⟩ := h.pair_l.zip_l
  exact ⟨p,q,f,h,⟨pf,p,q,h.pair_l,one,two⟩,one,two⟩

theorem layout_split_l (a : Layout_l g p q) (one : ∀ i, f (p i) = 2*i)
    (two : ∀ i, f (q i) = 2*i+1) (x : ℕ → ℝ) :
    Split_l g g p q x x (paired_l x x ∘ f) := by
  refine ⟨⟨a.1,a.1,fun k i u => (a.2 k i u.1 u.2).1,fun k i u => (a.2 k i u.1 u.2).2⟩,
    fun i => ?_,fun i => ?_⟩
  · rw [Function.comp_apply,one,paired_even_l]
  rw [Function.comp_apply,two,paired_odd_l]

theorem split_nonneg_l (u : Supply_l x) (v : Split_l g g p q x x z) (t : ℕ) :
    0 ≤ sums_l z t := by
  obtain ⟨k,l,r⟩ := v.layout.pairedCuts_l.index_l t
  have a := v.cuts_l k
  have e := v.layout.first.2 k
  unfold pairedCuts_l at l r
  rw [sums_total_l]
  by_cases stop : t ≤ g k + g (k+1)
  · have d := v.left_l a (show g k ≤ t-g k by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : g k ≤ t)] at d
    rw [d]
    apply sub_nonneg.mpr
    simpa only [sums_total_l] using u.mono_l (show g k ≤ t-g k by omega)
  have d := v.right_l a (show g k ≤ t-g (k+1) by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : g (k+1) ≤ t)] at d
  rw [d]
  apply sub_nonneg.mpr
  simpa only [sums_total_l] using u.mono_l (show t-g (k+1) ≤ g (k+1) by omega)

theorem split_unbounded_l (large : LargeBlocks_l x g) (v : Split_l g g p q x x z) :
    ¬ Converges_l z := by
  rintro ⟨L,h⟩
  have e : Tendsto (sums_l z) atTop (𝓝 L) := h
  obtain ⟨C,r⟩ := e.bddAbove_range
  obtain ⟨k,big⟩ := exists_nat_gt C
  have upper : sums_l z (g k+g (k+1)) ≤ C := r (Set.mem_range_self _)
  have a := v.left_l (v.cuts_l k) (large.1.2 k).le le_rfl
  have high := large.2 k
  simp only [sums_total_l] at upper high
  linarith

theorem read_late_l (large : LargeBlocks_l x g) (u : Supply_l x) (a : Layout_l g p q)
    (v : Pairing_l r s) (πf : Function.Bijective f)
    (one : ∀ i, f (r i) = p i) (two : ∀ i, f (s i) = q i)
    (pos : ∀ i, z (p i) = x i) (neg : ∀ i, z (q i) = -x i)
    (limit : Ordered_l (z ∘ f) L) :
    ∀ᶠ t in atTop, Pieces_l (Gone_l f t) (if 0 < L then 2 else 3) := by
  have lo : Tendsto (sums_l (z ∘ f)) atTop (𝓝 L) := limit
  obtain ⟨K,high⟩ := exists_nat_gt (|L|+1)
  have close := (Metric.tendsto_atTop.mp lo 1 one_pos)
  obtain ⟨N,near⟩ := close
  have thresh : ∃ d, ∀ t, d ≤ t → 0 < L → 0 < sums_l (z ∘ f) t := by
    by_cases y : 0 < L
    · obtain ⟨d,e⟩ := Metric.tendsto_atTop.mp lo _ y
      refine ⟨d,fun t l _ => ?_⟩
      have w := e t l
      rw [Real.dist_eq,abs_lt] at w
      linarith
    exact ⟨0,fun _ _ l => (y l).elim⟩
  obtain ⟨d,dpos⟩ := thresh
  refine eventually_atTop.mpr ⟨r (g K)+s (g K)+N+d+1,fun t lt => ?_⟩
  obtain ⟨i,r1⟩ := v.up.cursor_l t
  obtain ⟨j,r2⟩ := v.down.cursor_l t
  have sum : sums_l (z ∘ f) t = sums_l x i - sums_l x j := by
    simp only [sums_total_l]
    exact v.sum_l _ _ _ (fun n => by rw [Function.comp_apply,one,pos])
      (fun n => by rw [Function.comp_apply,two,neg]) r1 r2
  have left := (r1 (g K)).mp (by omega)
  have right := (r2 (g K)).mp (by omega)
  obtain ⟨k,lk,a1,a2⟩ := large.1.here_l (n := min i j) (m := K) (by omega)
  have h := near t (by omega)
  rw [Real.dist_eq,abs_lt,sum] at h
  have cap : max i j < g (k+1+1) := by
    by_contra! fail
    have lb := u.mono_l a2.le
    have ub := u.mono_l fail
    have gap := large.2 (k+1)
    rw [Nat.cast_succ] at gap
    have le : (K : ℝ) ≤ k := Nat.cast_le.mpr lk
    rcases le_total i j with e|e
    · rw [min_eq_left e] at lb
      rw [max_eq_right e] at ub
      linarith [neg_le_abs L]
    rw [min_eq_right e] at lb
    rw [max_eq_left e] at ub
    linarith [le_abs_self L]
  have w := a.near_l (by_slot_l πf.1 one two r1 r2) a1 a2 cap
  apply w.weaken_l
  by_cases yes : 0 < L
  · have top := dpos t (by omega) yes
    have order : j ≤ i := le_of_not_gt fun l => by linarith [u.mono_l l.le]
    simp [order,yes]
  simp only [yes,ite_false]
  split <;> omega

theorem any_order_l (u : Supply_l x) (L : ℝ) :
    ∃ f, OrderedShuffle_l f ∧ Ordered_l (paired_l x x ∘ f) L := by
  let a i := if i = (0 : ℕ) then L else 0
  have sum : Ordered_l a L := by
    apply Metric.tendsto_atTop.mpr
    intro ε p
    refine ⟨1,fun n l => ?_⟩
    have e : ∑ i ∈ Finset.range n, a i = L := by
      simp [a,show 0 < n from l]
    rw [e,dist_self]
    exact p
  have h : Tendsto (sums_l a) atTop (𝓝 L) := sum
  obtain ⟨f,q,v,_⟩ := universal_l u u (terms_l h)
  exact ⟨f,q,(v L).mpr sum⟩

theorem lift_sign_l (u : Supply_l x) (large : LargeBlocks_l x g) (a : Layout_l g p q)
    (v : Split_l g g p q x x z) (L : ℝ) :
    L ∈ AllowedSums_l (fun _ => if 0 < L then 2 else 3) z := by
  obtain ⟨m,⟨_,r,s,slots,h,k⟩,sum⟩ := any_order_l u L
  obtain ⟨f,qf,one,two⟩ := slots.move_l a.pair_l
  have eq : paired_l x x ∘ m = z ∘ f := by
    funext i
    obtain ⟨n,e|e⟩ := slots.covers i
    · subst i
      rw [Function.comp_apply,h,paired_even_l,Function.comp_apply,one,v.up]
    subst i
    rw [Function.comp_apply,k,paired_odd_l,Function.comp_apply,two,v.down]
  rw [eq] at sum
  exact attained_tail_l qf (read_late_l large u a slots qf one two v.up v.down sum) sum

theorem two_zero_l (u : Supply_l x) (a : Layout_l g p q)
    (v : Split_l g g p q x x z) : 0 ∈ AllowedSums_l (fun _ => 2) z := by
  have w (n : ℕ) : Pieces_l (Gone_l (sync_l p q) n) 2 := by
    obtain ⟨A,B,D,e⟩ := a.two_l n
    rw [e]
    exact two_count_l _ _ _
  refine ⟨sync_l p q,a.pair_l.full_l,w,?_⟩
  have even (m : ℕ) : sums_l (z ∘ sync_l p q) (2*m) = 0 := by
    induction m with
    | zero => simp [sums_l]
    | succ m ih =>
      rw [show 2*m.succ = 2*m+1+1 by omega,sums_step_l,sums_step_l,ih,
        Function.comp_apply,Function.comp_apply,even_l,odd_l,v.up,v.down]
      simp
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨n,e⟩ := Metric.tendsto_atTop.mp u.null _ pe
  refine ⟨2*n,fun m l => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · rw [← show 2*(m/2) = m by omega,even,dist_self]
    exact pe
  rw [show m = 2*(m/2)+1 by omega,sums_step_l,even,zero_add,Function.comp_apply,even_l,v.up]
  exact e _ (by omega)

theorem one_two_three_l (u : Supply_l x) :
    ∃ f, OrderedShuffle_l f ∧ ¬ Converges_l (paired_l x x ∘ f) ∧
      AllowedSums_l (fun _ => 1) (paired_l x x ∘ f) = ∅ ∧
      AllowedSums_l (fun _ => 2) (paired_l x x ∘ f) = Set.Ici 0 ∧
      AllowedSums_l (fun _ => 3) (paired_l x x ∘ f) = Set.univ := by
  obtain ⟨g,large⟩ := large_blocks_l u
  obtain ⟨p,q,f,a,πf,one,two⟩ := symmetric_layout_l large.1
  have v := layout_split_l a one two x
  have bad := split_unbounded_l large v
  refine ⟨f,πf,bad,one_no_l bad,?_,?_⟩
  · apply Set.ext
    intro L
    refine ⟨two_nonneg_l (split_nonneg_l u v),fun y => ?_⟩
    rcases eq_or_lt_of_le (show 0 ≤ L from y) with e | e
    · subst L
      exact two_zero_l u a v
    simpa only [e,ite_true] using lift_sign_l u large a v L
  apply Set.eq_univ_of_forall
  intro L
  obtain ⟨h,qh,w,o⟩ := lift_sign_l u large a v L
  exact ⟨h,qh,fun n => (w n).weaken_l (by dsimp only; split <;> omega),o⟩

end YesMetaZFC.VellemanReal
