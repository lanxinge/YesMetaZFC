import HilbertVisits

/-! # 可见均值与私有方差的分解 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

abbrev Bank := Slot → Public
def Bounded (v : Bank) := ∀ q, ‖v q‖ ≤ 8*weight q.1
def deposit (v : Bank) (q : Slot) : Signal →+ Room where
  toFun f := WithLp.toLp 2
    (expect f • v q,lp.single 2 q (weight q.1 • centered f))
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add,add_smul,smul_add,lp.single_add]
    rfl

@[simp] theorem dep_public (v : Bank) (q : Slot) (f : Signal) :
    publicPart (deposit v q f) = expect f • v q := rfl

@[simp] theorem dep_private (v : Bank) (q : Slot) (f : Signal) :
    privatePart (deposit v q f) = lp.single 2 q (weight q.1 • centered f) := rfl

@[simp] theorem dep_one (v : Bank) (q : Slot) : deposit v q 1 = showPublic (v q) := by
  apply room_eq
  · intro i
    simp
  simp

theorem dep_norm {v : Bank} (b : Bounded v) (q : Slot) (f : Signal) :
    ‖deposit v q f‖ ≤ 9*weight q.1*‖embed f‖ := by
  apply le_trans (norm_room _)
  rw [dep_public,dep_private,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2),
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
  have x := mul_le_mul (mean_le f) (b q) (norm_nonneg _) (norm_nonneg _)
  have y := mul_le_mul_of_nonneg_left (centered_le f) (weight_pos q.1).le
  linarith

def entries (v : Bank) (e : Entry) := deposit v e.1 (feed e)
def ledger (v : Bank) (s : Finset Entry) : Room := ∑ e ∈ s, entries v e

theorem private_sum (v : Bank) (s : Finset Entry) (q : Slot) :
    slot q (privatePart (ledger v s)) = weight q.1 • centered (value (visits s q)) := by
  rw [ledger,map_sum,map_sum,visits_value,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold entries
  rw [dep_private]
  change lp.single (E := fun _ : Slot => Energy) 2 e.1 (weight e.1.1 • centered (feed e)) q = _
  by_cases i : e.1 = q
  · rw [ite_eq_left i,i,lp.single_apply_self]
  rw [ite_eq_right i,lp.single_apply_ne _ _ _ (Ne.symm i),map_zero,smul_zero]

theorem private_error (v : Bank) (s : Finset Entry) (q : Slot) :
    (weight q.1)^2 * error (visits s q) =
      2*‖slot q (privatePart (ledger v s))‖^2 := by
  rw [private_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _),error]
  ring

def rowError (v : Bank) (s : Finset Entry) (d : ℕ) : ℝ :=
  2*‖privatePart (ledger v s)‖^2/(weight d)^2

theorem layer_bound (v : Bank) (s : Finset Entry) (d : ℕ) (I : Finset ℕ) :
    (∑ i ∈ I, error (visits s (d,i))) ≤ rowError v s d := by
  rw [rowError,le_div_iff₀ (sq_pos_of_pos (weight_pos _)),mul_comm,Finset.mul_sum]
  apply le_trans (b := ∑ i ∈ I, 2*‖slot (d,i) (privatePart (ledger v s))‖^2)
  · exact Finset.sum_le_sum fun i _ => (private_error v s (d,i)).le
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row_energy _ _ _) (by norm_num)

theorem cell_bound (v : Bank) (s : Finset Entry) (d i : ℕ) :
    error (visits s (d,i)) ≤ rowError v s d := by
  simpa using layer_bound v s d {i}

def Settles (v : Bank) (π : ℕ → Entry) (y : Room) : Prop :=
  Function.Bijective π ∧ Tendsto (fun n => ledger v (selected π n)) atTop (𝓝 y)

variable {v : Bank} {π : ℕ → Entry} {y : Room}

theorem Settles.row (w : Settles v π y) (z : privatePart y = 0) (d : ℕ) :
    Tendsto (fun n => rowError v (selected π n) d) atTop (𝓝 0) := by
  have a := (privatePart.continuous.tendsto y).comp w.2
  have b := (tendsto_const_nhds (x := (2:ℝ))).mul (a.norm.pow 2)
  simpa only [rowError,Function.comp_apply,z,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div]
    using b.div_const ((weight d)^2)

theorem Settles.cell (w : Settles v π y) (z : privatePart y = 0) (d i : ℕ) :
    Tendsto (fun n => error (visits (selected π n) (d,i))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (w.row z d)
    (fun _ => by unfold error; positivity) (fun n => cell_bound v (selected π n) d i)

end
end YesMetaZFC.HilbertRange
