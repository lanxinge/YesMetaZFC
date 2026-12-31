import Packets
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Weave

/-! # 只改变两列的交错方式，逼近任意指定的零列部分和 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

structure Supply_l (x : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ x n
  null : Tendsto x atTop (𝓝 0)
  high : ∀ c : ℝ, ∃ n, c < sums_l x n

variable {x y a z : ℕ → ℝ} {A B g p q : Plan} {i j k n : ℕ}

theorem sums_step_l (x : ℕ → ℝ) (n : ℕ) :
    sums_l x (n+1) = sums_l x n + x n := Finset.sum_range_succ _ _

theorem Supply_l.mono_l (v : Supply_l x) : Monotone (sums_l x) :=
  fun _ _ l => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun i _ _ => v.pos i)

/-- 至少先取第 i 项。若此时还在目标下方，就走到第一次越过为止。 -/
theorem Supply_l.cross_l (v : Supply_l x) (i : ℕ) (c : ℝ)
    (low : sums_l x (i+1) ≤ c) : ∃ j, i < j ∧
      c ≤ sums_l x j ∧ sums_l x j ≤ c + x (j-1) := by
  obtain ⟨N,h⟩ := v.high c
  have l : i+1 < N := lt_of_not_ge fun e => h.not_ge ((v.mono_l e).trans low)
  obtain ⟨k,_,⟨u,r⟩,first⟩ := Arrival.first_l
    (P := fun t => i < t ∧ c ≤ sums_l x t) (n := N) ⟨by omega,h.le⟩
  refine ⟨k,u,r,?_⟩
  rcases eq_or_lt_of_le (show i+1 ≤ k from u) with e|e
  · exact ((e ▸ low : sums_l x k ≤ c)).trans (le_add_of_nonneg_right (v.pos _))
  have prev : sums_l x (k-1) ≤ c := le_of_not_gt fun bad =>
    first (k-1) (by omega) ⟨by omega,bad.le⟩
  have next := sums_step_l x (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at next
  linarith

theorem advance_l (v : Supply_l x) (w : Supply_l y) (i j : ℕ) (c : ℝ) :
    ∃ a b, i < a ∧ j < b ∧ (a = i+1 ∨ b = j+1) ∧
      |(sums_l x a - sums_l y b)-c| ≤ x (a-1)+y (b-1) := by
  rcases le_total (sums_l x (i+1)-sums_l y (j+1)) c with l|l
  · obtain ⟨a,g,p,q⟩ := v.cross_l i (c+sums_l y (j+1)) (by linarith)
    refine ⟨a,j+1,g,Nat.lt_succ_self _,Or.inr rfl,?_⟩
    rw [abs_le]
    constructor <;> linarith [w.pos (j+1-1),v.pos (a-1)]
  obtain ⟨b,g,p,q⟩ := w.cross_l j (sums_l x (i+1)-c) (by linarith)
  refine ⟨i+1,b,Nat.lt_succ_self _,g,Or.inl rfl,?_⟩
  rw [abs_le]
  constructor <;> linarith [v.pos (i+1-1),w.pos (b-1)]

structure Chase_l (x y a : ℕ → ℝ) (A B : Plan) : Prop where
  up : Starts_l A
  down : Starts_l B
  one : ∀ k, A (k+1) = A k+1 ∨ B (k+1) = B k+1
  close : ∀ k, |(sums_l x (A (k+1)) - sums_l y (B (k+1)))-sums_l a (k+1)| ≤
    x (A (k+1)-1) + y (B (k+1)-1)

theorem chase_l (v : Supply_l x) (w : Supply_l y) (a : ℕ → ℝ) :
    ∃ A B, Chase_l x y a A B := by
  choose f g h using fun k (s : ℕ × ℕ) => advance_l v w s.1 s.2 (sums_l a (k+1))
  let Z : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun k s => (f k s, g k s))
  exact ⟨fun k => (Z k).1,fun k => (Z k).2,
    ⟨rfl,fun k => (h k (Z k)).1⟩,⟨rfl,fun k => (h k (Z k)).2.1⟩,
    fun k => (h k (Z k)).2.2.1,fun k => (h k (Z k)).2.2.2⟩

theorem Chase_l.endpoints_l (v : Chase_l x y a A B) (u : Supply_l x) (w : Supply_l y)
    (ε : ℝ) (pe : 0 < ε) :
    ∃ N, ∀ k, N ≤ k → |(sums_l x (A k) - sums_l y (B k))-sums_l a k| < ε := by
  obtain ⟨r,b⟩ := Metric.tendsto_atTop.mp u.null _ (half_pos pe)
  obtain ⟨s,c⟩ := Metric.tendsto_atTop.mp w.null _ (half_pos pe)
  refine ⟨r+s+1,fun k l => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    have a1 : k+1 ≤ A (k+1) := v.up.high_l _
    have b1 : k+1 ≤ B (k+1) := v.down.high_l _
    have left := b (A (k+1)-1) (by omega)
    have right := c (B (k+1)-1) (by omega)
    rw [Real.dist_eq,sub_zero,abs_lt] at left right
    exact (v.close k).trans_lt (by linarith)

theorem padded_interval_l {b : ℕ → ℝ} (s : Starts_l g) (e : Pad_l g a b)
    (l : At_l g k n) : sums_l b n = sums_l a k ∨ sums_l b n = sums_l a (k+1) := by
  rw [sums_total_l,sums_total_l,sums_total_l]
  rcases eq_or_lt_of_le l.1 with r|r
  · subst n
    exact Or.inl (e.cuts_l s k)
  right
  rw [e.between_l s r l.2.le,e.cuts_l s,Arrival.total_l.eq_2]

/-- 完整的时间窗内，误差由前后两个端点及本轮的一个额外项控制。 -/
theorem segment_error_l (v : Chase_l x y a A B) (u : Supply_l x) (w : Supply_l y)
    {b : ℕ → ℝ} (e : Pad_l (pairedCuts_l A B) a b) (o : Split_l A B p q x y z)
    (l : At_l (pairedCuts_l A B) k n)
    {δ : ℝ} (d : 0 < δ)
    (a1 : |(sums_l x (A k)-sums_l y (B k))-sums_l a k| < δ)
    (a2 : |(sums_l x (A (k+1))-sums_l y (B (k+1)))-sums_l a (k+1)| < δ)
    (xp : x (A k) < δ) (yp : y (B k) < δ) (target : |a k| < δ) :
    |sums_l z n - sums_l b n| < 4*δ := by
  obtain ⟨i,j,lo,hi,le,ge,r⟩ := o.read_l l
  have eq : sums_l z n = sums_l x i - sums_l y j := by
    simpa only [sums_total_l] using (show Arrival.total_l z n = Arrival.total_l x i - Arrival.total_l y j from r)
  have x0 := u.mono_l lo
  have x1 := u.mono_l hi
  have y0 := w.mono_l le
  have y1 := w.mono_l ge
  obtain ⟨left,right⟩ := abs_lt.mp a1
  obtain ⟨left',right'⟩ := abs_lt.mp a2
  have difference := sums_step_l a k
  obtain ⟨down,up⟩ := abs_lt.mp target
  have near : sums_l a k - δ < sums_l b n ∧ sums_l b n < sums_l a k + δ := by
    rcases padded_interval_l o.layout.pairedCuts_l e l with h|h <;> rw [h] <;>
      constructor <;> linarith
  rw [abs_lt]
  rcases v.one k with small|small
  · have one := sums_step_l x (A k)
    rw [← small] at one
    constructor <;> linarith
  have one := sums_step_l y (B k)
  rw [← small] at one
  constructor <;> linarith

theorem chase_error_l (v : Chase_l x y a A B) (u : Supply_l x) (w : Supply_l y)
    {b : ℕ → ℝ} (e : Pad_l (pairedCuts_l A B) a b) (o : Split_l A B p q x y z)
    (null : Tendsto a atTop (𝓝 0)) : Ordered_l (fun i => z i - b i) 0 := by
  unfold Ordered_l
  simp only [Finset.sum_sub_distrib]
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  let δ := ε/4
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨N,s⟩ := v.endpoints_l u w δ d
  obtain ⟨H,p1⟩ := Metric.tendsto_atTop.mp u.null _ d
  obtain ⟨K,p2⟩ := Metric.tendsto_atTop.mp w.null _ d
  obtain ⟨L,p3⟩ := Metric.tendsto_atTop.mp null _ d
  refine ⟨pairedCuts_l A B (N+H+K+L),fun n l => ?_⟩
  obtain ⟨k,hk,lo,hi⟩ := o.layout.pairedCuts_l.here_l l
  have a1 := v.up.high_l k
  have a2 := v.down.high_l k
  have xp := p1 (A k) (by omega)
  have yp := p2 (B k) (by omega)
  have t := p3 k (by omega)
  rw [Real.dist_eq,sub_zero] at xp yp t ⊢
  have bound := segment_error_l v u w e o (k := k) (n := n) ⟨lo,hi⟩ d
    (s _ (by omega)) (s _ (by omega)) ((le_abs_self _).trans_lt xp)
    ((le_abs_self _).trans_lt yp) t
  rw [show 4*δ = ε by unfold δ; ring] at bound
  exact bound

end YesMetaZFC.VellemanReal
