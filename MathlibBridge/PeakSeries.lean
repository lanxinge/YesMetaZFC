import Band
import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Endpoints

/-! # 同一个排列上的逐坐标收敛与一致收敛

实向量用坐标函数表示。所有计算都是有限个原下标上的有序求和。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

abbrev Table (I : Type u) := ℕ → I → ℝ

def Uniform_l (Y : Table I) (L : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ t, N ≤ t → ∀ i, |Y t i - L i| < ε

def Vanishing_l (x : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset I, ∀ i, i ∉ S → |x i| < ε

def Weak_l (Y : Table I) (L : I → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => Y t i) atTop (𝓝 (L i))

def owner_l (t : ℕ) := Classical.choose (starts_l.index_l t)

theorem where_l (t : ℕ) : At_l left_l (owner_l t) t :=
  Classical.choose_spec (starts_l.index_l t)

theorem owner_eq_l {t k : ℕ} (l : left_l k ≤ t) (r : t < left_l (k+1)) :
    owner_l t = k := At_l.unique_l starts_l (where_l _) ⟨l,r⟩

def fraction_l (t : ℕ) : ℝ :=
  let k := owner_l t
  if t ≤ peak_l k then ((t-left_l k : ℕ) : ℝ)/(k+1) else ((left_l (k+1)-t : ℕ) : ℝ)/(k+1)

def level_l (V : Table I) (t : ℕ) (i : I) := fraction_l t * V (owner_l t) i
def series_l (V : Table I) (t : ℕ) (i : I) := level_l V (t+1) i - level_l V t i
def read_l (V : Table I) (f : Plan) (t : ℕ) (i : I) := ∑ n ∈ Finset.range t, series_l V (f n) i
def Good_l (k : ℕ) (f : Plan) := Function.Bijective f ∧ Within_l (fun _ => k) f

variable {V : Table I} {f p : Plan} {k n t j r s : ℕ} {L : I → ℝ}

theorem fraction_bounds_l (t : ℕ) : 0 ≤ fraction_l t ∧ fraction_l t ≤ 1 := by
  obtain ⟨l,u⟩ := where_l t
  have first : peak_l (owner_l t) = left_l (owner_l t)+(owner_l t+1) := rfl
  have last := split_l (owner_l t)
  unfold fraction_l
  dsimp only
  split
  · refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (show t-left_l (owner_l t) ≤ owner_l t+1 by omega)
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show left_l (owner_l t+1)-t ≤ owner_l t+1 by omega)

theorem zero_l (V : Table I) (k : ℕ) (i : I) : level_l V (left_l k) i = 0 := by
  have owner := owner_eq_l le_rfl (starts_l.2 k)
  have a := (first_l k).le
  simp only [level_l,fraction_l,owner,a,ite_true,Nat.sub_self,Nat.cast_zero,zero_div,zero_mul]

theorem up_l (V : Table I) (h : n ≤ k+1) (i : I) :
    level_l V (left_l k+n) i = ((n : ℝ)/(k+1))*V k i := by
  have p : peak_l k = left_l k+(k+1) := rfl
  have d := split_l k
  have own := owner_eq_l (k := k) (t := left_l k+n) (by omega) (by omega)
  simp only [level_l,fraction_l,own,show left_l k+n ≤ peak_l k by omega,ite_true,
    Nat.add_sub_cancel_left]

theorem high_l (V : Table I) (k : ℕ) (i : I) : level_l V (peak_l k) i = V k i := by
  change level_l V (left_l k+(k+1)) i = _
  rw [up_l V le_rfl,Nat.cast_succ,div_self (by positivity),one_mul]

theorem down_l (V : Table I) (h : n ≤ k+1) (i : I) :
    level_l V (peak_l k+n) i = (1-(n : ℝ)/(k+1))*V k i := by
  rcases eq_or_lt_of_le h with e | e
  · subst n
    rw [← split_l,zero_l,Nat.cast_succ,div_self (by positivity),sub_self,zero_mul]
  by_cases a : n = 0
  · subst n
    simp [high_l]
  have l := first_l k
  have d := split_l k
  have own := owner_eq_l (k := k) (t := peak_l k+n) (by omega) (by omega)
  simp only [level_l,fraction_l,own,show ¬ peak_l k+n ≤ peak_l k by omega,ite_false,
    d,Nat.add_sub_add_left,Nat.cast_sub h,Nat.cast_succ]
  field_simp

theorem raw_sum_l (V : Table I) (t : ℕ) (i : I) :
    Arrival.total_l (fun n => series_l V n i) t = level_l V t i := by
  induction t with
  | zero => exact (zero_l V 0 i).symm
  | succ t ih =>
    rw [Arrival.total_l,ih,series_l]
    ring

theorem sum_three_l {A B C D E : ℕ} (V : Table I) (q : Function.Bijective f)
    (state : Urn.Gone_l f t = Three_l A B C D E) (ab : A ≤ B) (bc : B ≤ C)
    (cd : C ≤ D) (de : D ≤ E) (i : I) :
    read_l V f t i = level_l V A i - level_l V B i + level_l V C i -
      level_l V D i + level_l V E i := by
  change VellemanReal.sums_l ((fun n => series_l V n i) ∘ f) t = _
  rw [VellemanReal.sums_total_l,three_sum_l _ q.1 state ab bc cd de]
  simp only [raw_sum_l]

end
end YesMetaZFC.PeakLimits
