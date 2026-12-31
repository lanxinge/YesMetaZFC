import PeakCircle

/-! # 圆弧上的候选、离散见证与独立辅助块 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

abbrev Cell := ℕ ⊕ (ℕ × ℕ)
def first : Cell := Sum.inl 0
def second : Cell := Sum.inl 1
def guard (j : ℕ) : Cell := Sum.inl (j+2)
def digit (d j : ℕ) : Cell := Sum.inr (d,j)

def height_l (d : ℕ) : ℝ := 1/((d : ℝ)+1)

theorem heights_l (d : ℕ) : 0 < height_l d ∧ height_l d ≤ 1 :=
  ⟨by unfold height_l; positivity,div_le_self zero_le_one (by simp)⟩

theorem decay_l : Tendsto height_l atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def frame_l (t : ℝ) (y : ℕ → ℕ → ℝ) : Cell → ℝ
  | .inl 0 => X_l t
  | .inl 1 => Y_l t
  | .inl (_+2) => 0
  | .inr (d,j) => y d j

def row_l (t : ℝ) (w : Plan) (n : ℕ) : Cell → ℝ :=
  frame_l t (fun d j => if d < n ∧ w d = j then height_l d else 0)
def branch_l (t : ℝ) (w : Plan) : Cell → ℝ :=
  frame_l t (fun d j => if w d = j then height_l d else 0)
def trace_l (t : ℝ) : Cell → ℝ := frame_l t (fun _ _ => 0)
def aux_l (n : ℕ) (i : Cell) : ℝ := if i = guard n then 1 else 0
def coded_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) : Cell → ℝ :=
  if n%4 = 0 then row_l (s n) (c n) n else aux_l n
def FiniteRow_l (x : I → ℝ) := ∃ F : Finset I, ∀ i, i ∉ F → x i = 0

variable {s : ℕ → ℝ} {c : Codes} {p f : Plan} {i j k n d : ℕ} {L : Cell → ℝ}

theorem aux_zero_l (n : ℕ) : aux_l n first = 0 ∧ aux_l n second = 0 := by
  simp [aux_l,first,second,guard]

theorem frame_bound_l (t : ℝ) (y : ℕ → ℕ → ℝ) (h : ∀ d j, |y d j| ≤ 1)
    (i : Cell) : |frame_l t y i| ≤ 1 := by
  match i with
  | .inl 0 => exact (unit_l t).1
  | .inl 1 => exact (unit_l t).2
  | .inl (_+2) => simp [frame_l]
  | .inr (d,j) => exact h d j

theorem code_bound_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) (i : Cell) :
    |coded_l s c n i| ≤ 1 := by
  unfold coded_l
  split
  · apply frame_bound_l
    intro d j
    split
    · rw [abs_of_pos (heights_l d).1]; exact (heights_l d).2
    norm_num
  unfold aux_l
  split <;> norm_num

theorem branch_bound_l (t : ℝ) (w : Plan) (i : Cell) : |branch_l t w i| ≤ 1 := by
  apply frame_bound_l
  intro d j
  split
  · rw [abs_of_pos (heights_l d).1]; exact (heights_l d).2
  norm_num

theorem trace_bound_l (t : ℝ) (i : Cell) : |trace_l t i| ≤ 1 :=
  frame_bound_l _ _ (fun _ _ => by simp) _

def sites_l (w : Plan) (n : ℕ) : Finset Cell :=
  {first,second} ∪ (Finset.range n).image (fun d => digit d (w d))

theorem code_finite_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) : FiniteRow_l (coded_l s c n) := by
  unfold coded_l
  split
  · refine ⟨sites_l (c n) n,fun i out => ?_⟩
    match i with
    | .inl 0 => exact (out (Finset.mem_union_left _ (Finset.mem_insert_self _ _))).elim
    | .inl 1 =>
      exact (out (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))).elim
    | .inl (_+2) => rfl
    | .inr (d,j) =>
      unfold row_l
      rw [frame_l]
      apply ite_eq_right
      rintro ⟨l,rfl⟩
      exact out (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d,Finset.mem_range.mpr l,rfl⟩))
  exact ⟨{guard n},fun i out => ite_eq_right fun e => out (Finset.mem_singleton.mpr e)⟩

theorem mark_pos_l (s : ℕ → ℝ) (c : Codes) (n d j : ℕ) :
    0 ≤ coded_l s c n (digit d j) ∧ coded_l s c n (digit d j) ≤ 1 := by
  refine ⟨?_,(le_abs_self _).trans (code_bound_l _ _ _ _)⟩
  unfold coded_l
  split
  · simp only [digit,row_l,frame_l]
    split
    · exact (heights_l _).1.le
    exact le_rfl
  simp [aux_l,digit,guard]

end
end YesMetaZFC.PeakLimits
