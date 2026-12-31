import FlowChoice
import SwapProfile

/-! # 把可能含有无穷分支的局部有利模型化为一个严格有利的相邻配对 -/

open scoped ENNReal
open Filter Topology
namespace YesMetaZFC.Envelopes
noncomputable section
universe u
variable {V : Type u}

variable {x h : V → ℝ} {p : MeasureTable V} {d h' C : Seq}

theorem GraphLaw_l.path_l (l : GraphLaw_l x h p) :
    ∃ z : ℕ → V, (∀ n, 0 < p (z n) (z (n+1))) ∧
      ∀ n, 1+(x (z (n+1))-x (z n)+h (z (n+1))) * cost_l x h p (z (n+1)) ≤
          (x (z (n+1))-x (z n)-h (z n))*cost_l x h p (z n) := by
  let A := {i : V // total_l x h p i ≠ 0}
  obtain ⟨v,live⟩ := l.live_l
  have step (i : A) : ∃ j : A, 0 < p i.val j.val ∧
      1+(x j.val-x i.val+h j.val)*cost_l x h p j.val ≤
        (x j.val-x i.val-h i.val)*cost_l x h p i.val := by
    obtain ⟨j,a,b,e⟩ := l.select_l i.property
    exact ⟨⟨j,b⟩,a,e⟩
  choose f w using step
  let a : ℕ → A := Nat.rec ⟨v,live⟩ (fun _ i => f i)
  exact ⟨fun n => (a n).val,fun n => (w (a n)).1,fun n => (w (a n)).2⟩

theorem tail_room_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h' n) (hc : ∀ n, 0 ≤ C n)
    (step : ∀ n, 1+(d n+h' (n+1))*C (n+1) ≤ (d n-h' n)*C n) (n : ℕ) : h' n < d n := by
  have a := add_nonneg (hd n).le (hh (n+1))
  have b := mul_nonneg a (hc (n+1))
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith [step n] :
    0 < (d n-h' n)*C n) (hc n))

theorem cost_summable_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h' n) (hc : ∀ n, 0 ≤ C n)
    (step : ∀ n, 1+(d n+h' (n+1))*C (n+1) ≤ (d n-h' n)*C n) :
    Summable (minimal_l d h') := by
  have room := tail_room_l hd hh hc step
  have pos := minimal_pos_l hd hh (fun n => room (n+1))
  let W := minimal_l d h'
  let B n := W n * (d n-h' n)*C n
  have next n : W n + B (n+1) ≤ B n := by
    have m : W (n+1) * (d (n+1)-h' (n+1)) = W n * (d n+h' (n+1)) := by
      rw [show W (n+1) = W n * rates_l d h' n from rfl,rates_l,mul_assoc,
        div_mul_cancel₀ _ (sub_pos.mpr (room _)).ne']
    have u := mul_le_mul_of_nonneg_left (step n) (show 0 ≤ W n from (pos n).le)
    unfold B
    rw [m]
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc] at u
    exact u
  have cap n : (∑ i ∈ Finset.range n, W i) + B n ≤ B 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc]
      exact (add_le_add_right (next n) _).trans ih
  refine summable_of_sum_range_le (fun i => (pos i).le) (c := B 0) (fun n => ?_)
  have tail : 0 ≤ B n := mul_nonneg
    (mul_nonneg (pos n).le (sub_nonneg.mpr (room n).le)) (hc n)
  exact (le_add_of_nonneg_right tail).trans (cap n)

def gaps_l (x : V → ℝ) (z : ℕ → V) : Seq := fun n => x (z (n+1))-x (z n)

/-- 有任意实值顶点和可数支撑的配对表。只要每个可观察点的
交换收益不低于指定非负要求，就能沿原分布支撑中的一条严格递增路径，
重新赋予各边正概率，使所有可观察点的交换收益严格超过原要求。 -/
theorem graph_to_path_l (l : GraphLaw_l x h p) :
    ∃ (z : ℕ → V) (w : Seq), StrictMono (x ∘ z) ∧
      (∀ n, 0 < p (z n) (z (n+1))) ∧ Law_l w ∧
      ∀ n, h (z n) < gain_l w (gaps_l x z) n := by
  obtain ⟨z,use,step⟩ := l.path_l
  have hd n : 0 < gaps_l x z n := sub_pos.mpr (l.ordered _ _ (use n))
  have hh n := l.target (z n)
  have hc n := ENNReal.toReal_nonneg (a := potential_l x h p (z n))
  have room := tail_room_l hd hh hc step
  have s := cost_summable_l hd hh hc step
  obtain ⟨w,law,g⟩ := (strict_profile_iff_l hd hh).mpr
    ⟨room 0,fun n => room (n+1),s⟩
  exact ⟨z,w,strictMono_nat_of_lt_succ (fun n => l.ordered _ _ (use n)),use,law,g⟩

theorem graph_reciprocal_l (l : GraphLaw_l x h p) :
    ∃ z : ℕ → V, StrictMono (x ∘ z) ∧ (∀ n, 0 < p (z n) (z (n+1))) ∧
      Summable (fun n => 1/(x (z (n+1))-x (z n))) := by
  obtain ⟨z,w,inc,use,law,g⟩ := graph_to_path_l l
  have hd n : 0 < gaps_l x z n := sub_pos.mpr (l.ordered _ _ (use n))
  exact ⟨z,inc,use,reciprocal_l law hd (fun n => (l.target _).trans (g n).le)⟩

end
end YesMetaZFC.Envelopes
