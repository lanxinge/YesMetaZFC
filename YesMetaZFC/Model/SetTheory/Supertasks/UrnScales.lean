import YesMetaZFC.Model.SetTheory.Supertasks.SparseRepair
import YesMetaZFC.Model.SetTheory.Supertasks.TruthTree
import YesMetaZFC.Model.SetTheory.Supertasks.IsolatedSelector

/-! # 观测长度分段、目标快照及有限编码 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical Selectors YesMetaZFC.Logic.Arithmetic.NatPairing

def scale_l : Nat → Nat
  | 0 => 1
  | k+1 => (k+2)*scale_l k

defₛ InBlock_l (k n : Nat) := scale_l (k+1) ≤ n ∧ n < scale_l (k+2)

theoremₛ scale_pos_l (k : Nat) : 0 < scale_l k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih => exact Nat.mul_pos (by omega : 0 < k+2) ih

theoremₛ scale_step_l (k : Nat) : scale_l k < scale_l (k+1) := by
  rw [scale_l]
  simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < k+2) (scale_pos_l k)

theoremₛ scale_high_l (k : Nat) : k < scale_l k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih => exact Nat.lt_of_le_of_lt ih (scale_step_l k)

theoremₛ scale_mono_l {i j} (le : i ≤ j) : scale_l i ≤ scale_l j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step l ih => exact Nat.le_trans ih (Nat.le_of_lt (scale_step_l _))

theoremₛ block_exists_l {b n} (l : scale_l (b+1) ≤ n) : ∃ k, b ≤ k ∧ InBlock_l k n := by
  induction l with
  | refl => exact ⟨b,Nat.le_refl _,Nat.le_refl _,scale_step_l _⟩
  | @step n _ ih =>
    obtain ⟨k,s,a,c⟩ := ih
    rcases Nat.eq_or_lt_of_le c with e | t
    · exact ⟨k+1,Nat.le_succ_of_le s,Nat.le_of_eq e.symm,e ▸ scale_step_l (k+2)⟩
    · exact ⟨k,s,Nat.le_succ_of_le a,t⟩

theoremₛ block_error_l {p k n} (l : 2*p ≤ k) (block : InBlock_l k n) :
    p*(2*scale_l k) ≤ n := by
  rw [← Nat.mul_assoc,Nat.mul_comm p 2]
  apply Nat.le_trans _ block.1
  rw [scale_l]
  exact Nat.mul_le_mul_right _ (by omega)

/-- 把长度与对应的有限日程合成一个自然数。 -/
noncomputable def snapshot_l (r : Plan) (n : Nat) := pair_l n (Yablo.node_l r n)

theoremₛ snapshot_eq_l {r s m n} (e : snapshot_l r m = snapshot_l s n) :
    m = n ∧ Agree_l m r s := by
  have h := congrArg unpair_l e
  simp only [snapshot_l,unpair_pair_l] at h
  exact ⟨congrArg Prod.fst h,(Yablo.node_eq_l (congrArg Prod.snd h)).2⟩

private theorem pair_bound_l {a b t : Nat} (l : a ≤ t) (r : b ≤ t) :
    pair_l a b ≤ t*t+2*t := by
  have u := Nat.mul_self_le_mul_self l
  have v := Nat.mul_self_le_mul_self r
  unfold pair_l
  split <;> omega

private def bound_l (B : Nat) : Nat → Nat
  | 0 => B
  | n+1 => bound_l B n * bound_l B n + 2*bound_l B n + 1

private theorem extends_l (B n : Nat) : B ≤ bound_l B n ∧ n ≤ bound_l B n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | succ k ih => rw [bound_l]; omega

private theorem bound_node_l {B n} {r : Plan} (le : ∀ i, i < n → r i ≤ B) :
    Yablo.node_l r n ≤ bound_l B n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have a := ih (fun i l => le i (Nat.lt_succ_of_lt l))
    have b := Nat.le_trans (le k (Nat.lt_succ_self _)) (extends_l B k).1
    rw [Yablo.node_l,bound_l]
    exact Nat.succ_le_succ (pair_bound_l a b)

def code_limit_l (K k : Nat) :=
  bound_l (K*scale_l (k+2)) (scale_l (k+2)+1)

theoremₛ snapshot_bound_l {K k n} {r : Plan} (law : Legal_l K r) (len : InBlock_l k n) :
    snapshot_l r n ≤ code_limit_l K k := by
  let H := scale_l (k+2)
  let B := K*H
  have bd := bound_node_l (n := n) (B := B) (r := r)
    (fun i l => Nat.le_trans (Nat.le_of_lt (law.2 i))
      (Nat.mul_le_mul_left _ (Nat.le_trans l (Nat.le_of_lt len.2))))
  have h {a b} (v : a ≤ b) : bound_l B a ≤ bound_l B b := by
    induction v with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [bound_l]; omega
  have ge := Nat.le_of_lt len.2
  have pair := pair_bound_l (Nat.le_trans ge (extends_l B H).2) (Nat.le_trans bd (h ge))
  change pair_l n (Yablo.node_l r n) ≤ bound_l B (H+1)
  rw [bound_l]
  exact Nat.le_succ_of_le pair

end YesMetaZFC.SetTheory.Supertasks.Urn
