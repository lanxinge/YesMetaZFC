import PeakComplete
import YesMetaZFC.Model.SetTheory.Supertasks.Peak.FullShape

/-! # 三个正端点中只能有一对携带同一标号

把每个活动端点赋予自然数编号、非负重量和一个绝对值等于重量的带号量。
若总重量接近二，每个编号的带号读数又都接近零，
则一个固定的编号承担绝大部分重量。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

structure Token_l where
  key : ℕ
  mass : ℝ
  signed : ℝ
  magnitude : |signed| = mass

namespace Token_l

def amt (a : Token_l) (j : ℕ) : ℝ := if a.key = j then a.mass else 0
def mark (a : Token_l) (j : ℕ) : ℝ := if a.key = j then a.signed else 0

theorem positive_l (a : Token_l) : 0 ≤ a.mass := a.magnitude ▸ abs_nonneg _

theorem marked_l (a : Token_l) (j : ℕ) : |a.mark j| = a.amt j := by
  simp only [mark,amt]
  split
  · exact a.magnitude
  exact abs_zero

theorem sum_amt_l (a : Token_l) (S : Finset ℕ) :
    (∑ j ∈ S, a.amt j) = if a.key ∈ S then a.mass else 0 := by
  simp [amt,Finset.sum_ite_eq]

theorem sum_le_l (a : Token_l) (S : Finset ℕ) : (∑ j ∈ S, a.amt j) ≤ a.mass := by
  rw [sum_amt_l]
  split
  · exact le_rfl
  exact a.positive_l

end Token_l

structure Panel_l where
  a : Token_l
  b : Token_l
  c : Token_l
  d : Token_l
  e : Token_l

namespace Panel_l

def total (z : Panel_l) := z.a.mass-z.d.mass+z.b.mass-z.e.mass+z.c.mass
def mass (z : Panel_l) (j : ℕ) := z.a.amt j-z.d.amt j+z.b.amt j-z.e.amt j+z.c.amt j
def signed (z : Panel_l) (j : ℕ) := z.a.mark j-z.d.mark j+z.b.mark j-z.e.mark j+z.c.mark j
def keys (z : Panel_l) : Finset ℕ := {z.a.key,z.b.key,z.c.key}

def twice (z : Panel_l) (j : ℕ) : Prop :=
  z.a.key = j ∧ z.b.key = j ∨ z.a.key = j ∧ z.c.key = j ∨ z.b.key = j ∧ z.c.key = j

variable {z : Panel_l} {i j : ℕ}

theorem at_most_three_l (z : Panel_l) : z.keys.card ≤ 3 := by
  unfold keys
  have h := Finset.card_insert_le z.a.key {z.b.key,z.c.key}
  have k := Finset.card_insert_le z.b.key {z.c.key}
  have r := Finset.card_singleton z.c.key
  omega

theorem total_le_l (z : Panel_l) : z.total ≤ ∑ j ∈ z.keys, z.mass j := by
  have d := z.d.sum_le_l z.keys
  have e := z.e.sum_le_l z.keys
  have eq (u : Token_l) (h : u.key ∈ z.keys) : (∑ i ∈ z.keys, u.amt i) = u.mass := by
    rw [u.sum_amt_l,ite_eq_left h]
  simp only [mass,Finset.sum_add_distrib,Finset.sum_sub_distrib,total,
    eq z.a (by simp [keys]),eq z.b (by simp [keys]),eq z.c (by simp [keys])]
  linarith

theorem singleton_le_l (h : ¬ z.twice j) : z.mass j ≤ |z.signed j| := by
  have v : |z.a.mark j+z.b.mark j+z.c.mark j| = z.a.amt j+z.b.amt j+z.c.amt j := by
    unfold twice at h
    simp only [Token_l.mark,Token_l.amt]
    split <;> split <;> split <;>
      simp_all [z.a.magnitude,z.b.magnitude,z.c.magnitude]
  have u := abs_add_le (z.signed j) (z.d.mark j+z.e.mark j)
  have r := abs_add_le (z.d.mark j) (z.e.mark j)
  have g : z.signed j+(z.d.mark j+z.e.mark j) = z.a.mark j+z.b.mark j+z.c.mark j := by
    unfold signed
    ring
  rw [g,v] at u
  rw [Token_l.marked_l,Token_l.marked_l] at r
  unfold mass
  linarith

theorem unique_l (p : z.twice i) (q : z.twice j) : i = j := by
  unfold twice at p q
  grind

theorem small_sum_l {F : Finset ℕ} (cap : F ⊆ z.keys)
    (h : ∀ i ∈ F, z.mass i ≤ 1/16) :
    (∑ i ∈ F, z.mass i) ≤ 3/16 := by
  have b : (F.card:ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_card cap).trans z.at_most_three_l
  apply le_trans (Finset.sum_le_sum h)
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith

theorem lock_l (t : 7/4 < z.total) (h : ∀ j, |z.signed j| < 1/16) :
    ∃ i, 3/2 < z.mass i ∧ ∀ j, j ≠ i → z.mass j ≤ 1/16 := by
  have hit : ∃ i ∈ z.keys, 1/16 < z.mass i := by
    by_contra! fail
    have e := z.total_le_l.trans (small_sum_l (Finset.Subset.refl _) fail)
    linarith
  obtain ⟨i,k,v⟩ := hit
  have p : z.twice i := by
    by_contra q
    exact v.not_ge ((singleton_le_l q).trans (h i).le)
  have low j (ne : j ≠ i) : z.mass j ≤ 1/16 :=
    (singleton_le_l (fun q => ne (unique_l q p))).trans (h j).le
  refine ⟨i,?_,low⟩
  have o := small_sum_l (z := z) (Finset.erase_subset i z.keys)
    (fun j a => low j (Finset.mem_erase.mp a).1)
  have u := Finset.sum_erase_add _ z.mass k
  linarith [z.total_le_l]

end Panel_l

/-- 一步只准改变至多一单位，主导编号在充分晚的所有时刻相同。 -/
theorem locked_tail_l {X : ℕ → ℕ → ℝ}
    (step : ∀ n i, |X (n+1) i-X n i| ≤ 1)
    (lock : ∀ᶠ n in atTop, ∃ i, 3/2 < X n i ∧ ∀ j, j ≠ i → X n j ≤ 1/16) :
    ∃ i, ∀ᶠ n in atTop, 3/2 < X n i := by
  obtain ⟨s,u⟩ := eventually_atTop.mp lock
  obtain ⟨i,a,_⟩ := u s le_rfl
  refine ⟨i,eventually_atTop.mpr ⟨s,fun n h => ?_⟩⟩
  induction n, h using Nat.le_induction with
  | base => exact a
  | succ m l ih =>
    obtain ⟨j,b,c⟩ := u (m+1) (by omega)
    by_cases e : i = j
    · rwa [e]
    have p := c i e
    have q := (abs_le.mp (step m i)).1
    linarith

end
end YesMetaZFC.PeakLimits
