import YesMetaZFC.Model.SetTheory.Supertasks.GammaBalls

/-! # 从整段的低一致率到任意前缀

连续 s 段同长，下一组加倍。前缀可能只读了当前段的一部分，
误差由前 s 段的总长度控制。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Masks Urn Classical

def reps_l (t : Nat) := 4*(t+1)
def span_l (b s k : Nat) := b * 2^(k/s)
def cut_l (b s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cut_l b s k + span_l b s k

def slice_l (X : Bits) (a : Nat) : Bits := fun j => X (a+j)
def join_l (b s : Nat) (W : Mask) : Bits := fun i =>
  ∃ k j, j < span_l b s k ∧ cut_l b s k + j = i ∧ W k j

defₛ At_l (t : Nat) (X Y : Bits) : Prop :=
  Often_l (fun n => (2*(t+2))*agree_l X Y n ≤ t*n)

variable {b s t k i j : Nat}

theoremₛ cut_le_l (b s : Nat) (l : i ≤ j) : cut_l b s i ≤ cut_l b s j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [cut_l]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theoremₛ cut_step_l (p : 0 < b) (s k : Nat) : cut_l b s k < cut_l b s (k+1) := by
  rw [cut_l]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos p (Nat.two_pow_pos _))

theoremₛ cut_covers_l (p : 0 < b) (s : Nat) {a n} (l : cut_l b s a ≤ n) :
    ∃ k, a ≤ k ∧ cut_l b s k ≤ n ∧ n < cut_l b s (k+1) := by
  induction l with
  | refl => exact ⟨a,Nat.le_refl _,Nat.le_refl _,cut_step_l p _ _⟩
  | step _ ih =>
    obtain ⟨k,g,h,e⟩ := ih
    rcases Nat.eq_or_lt_of_le e with q|w
    · exact ⟨k+1,Nat.le_succ_of_le g,Nat.le_of_eq q.symm,q ▸ cut_step_l p _ _⟩
    · exact ⟨k,g,Nat.le_succ_of_le h,w⟩

theoremₛ cut_gap_l (b s i d : Nat) :
    cut_l b s i + d * span_l b s i ≤ cut_l b s (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have mono : span_l b s i ≤ span_l b s (i+d) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.div_le_div_right (Nat.le_add_right _ _)))
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_succ,cut_l]
    exact Nat.add_le_add ih mono

theoremₛ span_le_l (p : 0 < s) (l : s ≤ k) (b : Nat) :
    s*span_l b s k ≤ 2*cut_l b s k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have a : span_l b s (s+d) = 2*span_l b s d := by
    rw [Nat.add_comm s d,span_l,span_l,Nat.add_div_right _ p,Nat.pow_succ]
    grind
  have h := cut_gap_l b s d s
  rw [Nat.add_comm d s] at h
  rw [a,Nat.mul_left_comm]
  omega

theoremₛ join_slice_l (b s : Nat) (W : Mask) (k : Nat) {j}
    (f : j < span_l b s k) : slice_l (join_l b s W) (cut_l b s k) j ↔ W k j := by
  refine ⟨?_,fun h => ⟨k,j,f,rfl,h⟩⟩
  rintro ⟨a,i,q,e,h⟩
  have eq : a = k := by
    rcases Nat.lt_trichotomy a k with l|l|l
    · have v := cut_le_l b s l
      rw [cut_l] at v
      omega
    · exact l
    · have v := cut_le_l b s l
      rw [cut_l] at v
      omega
  subst a
  rwa [← Nat.add_left_cancel e]

theoremₛ slice_sum_l (X Y : Bits) (a n : Nat) :
    agree_l X Y (a+n) = agree_l X Y a + agree_l (slice_l X a) (slice_l Y a) n := by
  induction n with
  | zero => simp [agree_l,tally_l]
  | succ n ih =>
    unfold agree_l at *
    rw [Nat.add_succ,tally_l,ih,tally_l.eq_2 (fun i => slice_l X a i ↔ slice_l Y a i) n,Nat.add_assoc]
    rfl

defₛ WeakBlock_l (t b : Nat) (X : Bits) (W : Mask) (k : Nat) :=
  Bad_l (t+1) (span_l b (reps_l t) k) (slice_l X (cut_l b (reps_l t) k)) (W k)

private theorem enough_l {X : Bits} {W : Mask} {a k} (l : a ≤ k)
    (good : ∀ j, a ≤ j → ¬ WeakBlock_l t b X W j) :
    (t+1)*cut_l b (reps_l t) k ≤ (t+1)*cut_l b (reps_l t) a +
      2*(t+2)*agree_l X (join_l b (reps_l t) W) (cut_l b (reps_l t) k) := by
  induction l with
  | refl => exact Nat.le_add_right _ _
  | @step k h ih =>
    let r := reps_l t
    let m := cut_l b r k
    let n := span_l b r k
    have q : (t+1)*n < 2*(t+2)*agree_l (slice_l X m) (W k) n :=
      Nat.lt_of_not_ge (good k h)
    have eq : agree_l (slice_l X m) (slice_l (join_l b r W) m) n =
        agree_l (slice_l X m) (W k) n :=
      agree_cong_l (fun _ _ => Iff.rfl) (fun _ s => join_slice_l _ _ _ _ s)
    change (t+1)*(m+n) ≤ (t+1)*cut_l b r a + 2*(t+2)*agree_l X (join_l b r W) (m+n)
    rw [slice_sum_l X _ m n,eq,Nat.mul_add,Nat.mul_add (2*(t+2)),← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.le_of_lt q)

theoremₛ At_l.blocks_l {X : Bits} {W : Mask} (p : 0 < b)
    (thin : At_l t X (join_l b (reps_l t) W)) :
    Often_l (WeakBlock_l t b X W) := by
  intro a
  apply Classical.byContradiction
  intro no
  have all j (u : a ≤ j) : ¬ WeakBlock_l t b X W j := fun h => no ⟨j,u,h⟩
  let r := reps_l t
  obtain ⟨n,l,h⟩ := thin (cut_l b r (a+r)+2*((t+1)*cut_l b r a)+1)
  obtain ⟨k,i,j,e⟩ := cut_covers_l p r (a := a+r) (n := n) (by omega)
  have m := span_le_l (s := r) (k := k) (by unfold r reps_l; omega) (by omega) b
  have s := enough_l (k := k) (by omega) all
  have le : agree_l X (join_l b r W) (cut_l b r k) ≤ agree_l X (join_l b r W) n :=
    tally_bound_l _ j
  have g := Nat.le_trans (Nat.mul_le_mul_left (2*(t+2)) le) h
  have short : (t+1)*n ≤ (t+1)*cut_l b r k + (t+1)*span_l b r k := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt e)
  rw [show r = 4*(t+1) from rfl, Nat.mul_assoc] at m
  change 4*((t+1)*span_l b r k) ≤ 2*cut_l b r k at m
  change (t+1)*cut_l b r k ≤ (t+1)*cut_l b r a +
    2*(t+2)*agree_l X (join_l b r W) (cut_l b r k) at s
  rw [Nat.succ_mul t n] at short
  omega

end YesMetaZFC.SetTheory.Supertasks.Gamma
