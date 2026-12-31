import LineSource

/-! # 第一坐标标出饱和面，第二坐标承载输入，其他坐标的目标都固定为零 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

variable {s : ℕ → ℝ} {c : Codes} {f p w : Plan} {t : ℝ} {A : Set ℝ}
  {i j d n k : ℕ}

def page_l (t : ℝ) (y : ℕ → ℕ → ℝ) : Cell → ℝ
  | .inl 0 => 1
  | .inl 1 => t
  | .inl (_+2) => 0
  | .inr (d,j) => y d j

def line_l (t : ℝ) (i : Cell) := 2*page_l t (fun _ _ => 0) i

def signedRow_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) : Cell → ℝ :=
  page_l (s n) (fun d j => if d < n ∧ c n d = j then sign_l n * height_l d else 0)

def lineTable_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) : Cell → ℝ :=
  if n%4 = 0 then signedRow_l s c n else aux_l n

theorem line_vanish_l (t : ℝ) : Vanishing_l (line_l t) := by
  apply finite_vanish_l
  refine ⟨{first,second},fun i u => ?_⟩
  match i with
  | .inl 0 => exact (u (Finset.mem_insert_self _ _)).elim
  | .inl 1 => exact (u (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
  | .inl (_+2) => simp [line_l,page_l]
  | .inr (_,_) => simp [line_l,page_l]

theorem line_guard_l (s : ℕ → ℝ) (c : Codes) : Guarded_l (lineTable_l s c) := by
  refine ⟨fun n bad => ite_eq_right bad,fun n _ j ne => ?_⟩
  unfold lineTable_l
  split
  · rfl
  simp [aux_l,guard,ne.symm]

theorem line_finite_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) :
    FiniteRow_l (lineTable_l s c n) := by
  unfold lineTable_l
  split
  · refine ⟨sites_l (c n) n,fun i out => ?_⟩
    match i with
    | .inl 0 => exact (out (Finset.mem_union_left _ (Finset.mem_insert_self _ _))).elim
    | .inl 1 =>
      exact (out (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))).elim
    | .inl (_+2) => rfl
    | .inr (d,j) =>
      simp only [signedRow_l,page_l]
      apply ite_eq_right
      rintro ⟨l,rfl⟩
      exact out (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d,Finset.mem_range.mpr l,rfl⟩))
  exact ⟨{guard n},fun i out => ite_eq_right fun e => out (Finset.mem_singleton.mpr e)⟩

theorem LineSource_l.line_bound_l (src : LineSource_l A s c) (n : ℕ) (i : Cell) :
    |lineTable_l s c n i| ≤ 1 := by
  unfold lineTable_l
  split
  · match i with
    | .inl 0 => exact abs_one.le
    | .inl 1 => exact (abs_of_nonneg (src.band n).1).le.trans (src.band n).2
    | .inl (_+2) => exact abs_zero.le.trans zero_le_one
    | .inr (d,j) =>
      simp only [signedRow_l,page_l]
      split
      · rw [abs_mul,sign_abs_l,one_mul,abs_of_pos (heights_l _).1]
        exact (heights_l _).2
      simp
  unfold aux_l
  split <;> simp

theorem line_rat_l (rat : RationalValues_l s) (c : Codes) (n : ℕ) (i : Cell) :
    RatValue_l (lineTable_l s c n i) := by
  unfold lineTable_l
  split
  · match i with
    | .inl 0 => exact ⟨1,by simp [signedRow_l,page_l]⟩
    | .inl 1 => exact rat _
    | .inl (_+2) => exact RatValue_l.zero_l
    | .inr (d,j) =>
      simp only [signedRow_l,page_l]
      split
      · obtain ⟨q,e⟩ := height_rat_l d
        unfold sign_l
        split
        · exact ⟨q,by rw [one_mul,e]⟩
        exact ⟨-q,by simp [e]⟩
      exact RatValue_l.zero_l
  unfold aux_l
  split
  · exact ⟨1,by simp⟩
  exact RatValue_l.zero_l

theorem LineSource_l.line_fine_l (src : LineSource_l A s c) (rat : RationalValues_l s) :
    Fine_l (lineTable_l s c) :=
  regular_l (line_finite_l _ _) (line_rat_l rat _) src.line_bound_l

theorem LineSource_l.only_zero_l (src : LineSource_l A s c) :
    OnlyZero_l (series_l (lineTable_l s c)) := by
  intro L
  constructor
  · rintro ⟨f,q,h⟩
    exact (line_guard_l s c).barrier_l q h
  rintro rfl
  exact two_exists_l src.line_bound_l

end
end YesMetaZFC.PeakLimits
