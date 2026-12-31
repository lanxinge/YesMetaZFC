import LineColumn

/-! # 范数收敛使每一层都有最终不变的主导编号 -/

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

theorem full_panel_l (q : Good_l 3 f) (s : ℕ → ℝ) (c : Codes) (d : ℕ) :
    ∀ᶠ n in atTop, ∃ z : Panel_l, read_l (lineTable_l s c) f n first = z.total ∧
      (∀ j, read_l (column_l c d) f n j = z.mass j) ∧
      ∀ j, read_l (lineTable_l s c) f n (digit d j) = z.signed j * height_l d := by
  obtain ⟨b,h⟩ := bounds_l q.1 (left_l (d+1))
  filter_upwards [eventually_ge_atTop b] with n hn
  obtain ⟨u,v,w,x,y,l,uv,vw,wx,xy,e⟩ := five_cuts_l (h n hn) (q.2 n)
  let z : Panel_l :=
    ⟨token_l c d u,token_l c d w,token_l c d y,token_l c d v,token_l c d x⟩
  refine ⟨z,?_,fun j => ?_,fun j => ?_⟩
  · rw [sum_three_l _ q.1 e uv vw wx xy]
    simp only [first_amount_l]
    rfl
  · rw [sum_three_l _ q.1 e uv vw wx xy]
    simp only [column_level_l]
    rfl
  have ru : d < owner_l u := owns_l l
  have rv := ru.trans_le (owner_mono_l uv)
  have rw' := rv.trans_le (owner_mono_l vw)
  have rx := rw'.trans_le (owner_mono_l wx)
  have ry := rx.trans_le (owner_mono_l xy)
  rw [sum_three_l _ q.1 e uv vw wx xy,marker_level_l _ _ _ ru,marker_level_l _ _ _ rv,
    marker_level_l _ _ _ rw',marker_level_l _ _ _ rx,marker_level_l _ _ _ ry]
  simp only [Panel_l.signed,z,add_mul,sub_mul]

theorem fix_column_l (q : Good_l 3 f)
    (u : Uniform_l (read_l (lineTable_l s c) f) (line_l t)) (d : ℕ) :
    ∃ i, ∀ᶠ n in atTop, 3/2 < read_l (column_l c d) f n i := by
  have pos := (heights_l d).1
  obtain ⟨n,h⟩ := u (min (1/4) (height_l d / 16)) (by positivity)
  apply locked_tail_l (column_step_l c d f)
  filter_upwards [full_panel_l q s c d,eventually_ge_atTop n] with m a l
  obtain ⟨z,y,col,sign⟩ := a
  have total : 7/4 < z.total := by
    have near := ((h m l first).trans_le (min_le_left _ _))
    rw [y,line_l,first,page_l,mul_one,abs_lt] at near
    linarith
  have little j : |z.signed j| < 1/16 := by
    have near := (h m l (digit d j)).trans_le (min_le_right _ _)
    rw [sign,line_l,digit,page_l,mul_zero,sub_zero,abs_mul,abs_of_pos pos] at near
    exact (mul_lt_mul_iff_left₀ pos).mp (by linarith)
  obtain ⟨i,g,b⟩ := Panel_l.lock_l total little
  exact ⟨i,by rwa [col],fun j ne => by rw [col]; exact b j ne⟩

end
end YesMetaZFC.PeakLimits
