import YesMetaZFC.Model.SetTheory.Supertasks.MaskSigns

/-! # 固定精度时一个测试器能看见多少个符号列 -/
namespace YesMetaZFC.SetTheory.Supertasks.Masks.Energy
open Urn Classical

defₛ positive_l (j i : Nat) : Prop := sign_l j i = 1

defₛ Flagged_l (T : Bits) (k p j : Nat) : Prop :=
  ∃ n, n ≤ size_l k ∧ ¬ Near_l p (size_l k)
    (tally_l (fun i => T i ∧ positive_l j i) n)
    (tally_l (fun i => T i ∧ ¬ positive_l j i) n)

theoremₛ difference_l (T : Bits) (j n : Nat) :
    dot_l n (bit_l T) (sign_l j) =
      (tally_l (fun i => T i ∧ positive_l j i) n : Int) -
        (tally_l (fun i => T i ∧ ¬ positive_l j i) n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dot_l at *
    rw [sum_l,ih,tally_l,tally_l,Int.natCast_add,Int.natCast_add]
    by_cases t : T n <;> rcases sign_value_l j n with e | e <;>
      simp [t,positive_l,bit_l,e] <;> omega

theoremₛ Flagged_l.vector_l {T k p j} (flag : Flagged_l T k p j) :
    ∃ v, Candidate_l v (size_l k) j ∧ (size_l k : Int) ≤ p * dot_l (size_l k) (bit_l T) v := by
  obtain ⟨n,le,a⟩ := flag
  let x := tally_l (fun i => T i ∧ positive_l j i) n
  let y := tally_l (fun i => T i ∧ ¬ positive_l j i) n
  have either : p*x > p*y + size_l k ∨ p*y > p*x + size_l k := by
    unfold Near_l at a
    unfold x y
    omega
  have e : (p : Int) * dot_l n (bit_l T) (sign_l j) = ↑(p*x) - (↑(p*y) : Int) := by
    rw [difference_l,Int.mul_sub,Int.natCast_mul,Int.natCast_mul]
  rcases either with b | b
  · refine ⟨_,⟨n,le,1,Or.inl rfl,rfl⟩,?_⟩
    rw [cut_dot_l _ _ le,Int.one_mul,e]
    omega
  · refine ⟨_,⟨n,le,-1,Or.inr rfl,rfl⟩,?_⟩
    rw [cut_dot_l _ _ le,Int.neg_mul,Int.one_mul,Int.mul_neg,e]
    omega

/-- 在 k+1 个候选中，每个候选可以独立选择截断点和符号。
固定一个掩码和精度 1/p，能产生大偏差的候选至多 2p² 个。 -/
theoremₛ width_l (T : Bits) (k p : Nat) :
    tally_l (Flagged_l T k p) (k+1) ≤ 2*p*p := by
  let A := Flagged_l T k p
  have choose j : ∃ v, Candidate_l v (size_l k) j ∧
      (¬ A j → ∀ i, v i = 0) ∧
      (A j → (size_l k : Int) ≤ p * dot_l (size_l k) (bit_l T) v) := by
    by_cases v : A j
    · obtain ⟨f,t,hit⟩ := Flagged_l.vector_l v
      exact ⟨f,t,fun no => (no v).elim,fun _ => hit⟩
    · exact ⟨_,⟨0,Nat.zero_le _,1,Or.inl rfl,rfl⟩,fun _ i => ite_eq_right (Nat.not_lt_zero i),
        fun h => (v h).elim⟩
  obtain ⟨V,ok⟩ := Classical.axiomOfChoice choose
  have cap : (k+1)*2^k ≤ size_l k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have nz : 0 < size_l k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact energy_l nz cap T A V (fun j _ => (ok j).2.1)
    (fun j _ => (ok j).1.diag_l)
    (fun j jt i it e => (ok j).1.cross_l (ok i).1
      (Nat.le_of_lt_succ jt) (Nat.le_of_lt_succ it) (Ne.symm e))
    (fun j _ => (ok j).2.2)

end YesMetaZFC.SetTheory.Supertasks.Masks.Energy
