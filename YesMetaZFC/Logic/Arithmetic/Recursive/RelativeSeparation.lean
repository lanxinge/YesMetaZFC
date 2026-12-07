import YesMetaZFC.Logic.Arithmetic.Recursive.JumpHull

/-! # 相对可枚举集的约化与不可分离

两台验证器竞争同一坐标，先出现的证书确定方向，同一阶段出现时优先左侧。
在通用跳跃的两个对角截面上使用约化，得到每个 oracle 自身都无法分离的一对集合。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

private noncomputable def wins_d (v w : Nat → Nat) (extra n : Nat) : Prop :=
  ∃ s, v (pair_l n s) = 1 ∧ ∀ t < s + extra, w (pair_l n t) ≠ 1

private theorem wins_ce_m {X : Nat → Bool} {v w : Nat → Nat} (hv : Prim X v) (hw : Prim X w) (extra : Nat) :
    Ce_d X (wins_d v w extra) := by
  have own : Test_d X (fun z => v z = 1) := ⟨v, hv, fun _ => Iff.rfl⟩
  have other : Test_d X (fun z => w z = 1) := ⟨w, hw, fun _ => Iff.rfl⟩
  have earlier := ((other.pre_m (.pure (.pair (primitive_l.fst_m .left) .right))).not_m).all_m
    (primitive_l.add_m .right (primitive_l.const_m extra))
  apply (own.and_m earlier).ce_m.ex_m.congr_m
  intro i; simp only [wins_d, fst_pair_l, snd_pair_l]

/-- 即使原两侧相交，也可取不交的可枚举子集并保留它们的并。 -/
theorem reduction_m {X : Nat → Bool} {P Q : Nat → Prop} (hp : Ce_d X P) (hq : Ce_d X Q) :
    ∃ A B : Nat → Prop, Ce_d X A ∧ Ce_d X B ∧ (∀ n, A n → ¬B n) ∧
      (∀ n, A n → P n) ∧ (∀ n, B n → Q n) ∧ ∀ n, P n ∨ Q n → A n ∨ B n := by
  obtain_dep ⟨v, hv, ep⟩ := hp
  obtain_dep ⟨w, hw, eq⟩ := hq
  refine_pack ⟨wins_d v w 0, wins_d w v 1, wins_ce_m hv hw _, wins_ce_m hw hv _, ?_,
    fun n ⟨s, hs, _⟩ => (ep n).mpr ⟨s, hs⟩, fun n ⟨s, hs, _⟩ => (eq n).mpr ⟨s, hs⟩, ?_⟩
  · rintro n ⟨s, vs, noW⟩ ⟨t, wt, noV⟩
    rcases Nat.lt_or_ge t s with h | h
    · exact noW t (by omega) wt
    · exact noV s (by omega) vs
  · intro n occurs
    have occurs' : ∃ s, v (pair_l n s)=1 ∨ w (pair_l n s)=1 := by
      rcases occurs with h | h
      · obtain ⟨s, e⟩ := (ep n).mp h; exact ⟨s, .inl e⟩
      · obtain ⟨s, e⟩ := (eq n).mp h; exact ⟨s, .inr e⟩
    obtain ⟨s, hs⟩ := occurs'
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases before : ∃ t < s, v (pair_l n t)=1 ∨ w (pair_l n t)=1
      · obtain_dep ⟨t, ht, e⟩ := before; exact ih t ht e
      · by_cases yes : v (pair_l n s)=1
        · exact .inl ⟨s, yes, fun t ht wt => before ⟨t, by omega, .inr wt⟩⟩
        · refine .inr ⟨s, hs.resolve_left yes, fun t ht vt => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
          · exact before ⟨t, lt, .inl vt⟩
          · exact yes vt

theorem inseparable_m (X : Nat → Bool) :
    ∃ A B : Nat → Prop, Ce_d X A ∧ Ce_d X B ∧ (∀ n, A n → ¬B n) ∧
      ∀ Y : Nat → Bool, Rec_d X (bit_l Y) → (∀ n, A n → Y n=true) → (∀ n, B n → Y n=false) → False := by
  let P (z : Nat) := Jump.jump_d X (pair_l (fst_l z) z)
  let Q (z : Nat) := Jump.jump_d X (pair_l (snd_l z) z)
  have hp : Ce_d X P := (Jump.ce_m X).pre_m (.pure (.pair .left primitive_l.id_m))
  have hq : Ce_d X Q := (Jump.ce_m X).pre_m (.pure (.pair .right primitive_l.id_m))
  obtain_dep ⟨A, B, ha, hb, disj, subA, subB, cover⟩ := reduction_m hp hq
  refine_pack ⟨A, B, ha, hb, disj, fun Y red yes no => ?_⟩
  have z : Ce_d X (fun i => Y i=false) := (red.fiber_m 0).congr_m (fun i => by cases e : Y i <;> simp [bit_l, e])
  have o : Ce_d X (fun i => Y i=true) := (red.fiber_m 1).congr_m (fun i => by simp [bit_l])
  obtain ⟨p, ep⟩ := Jump.complete_m z
  obtain ⟨q, eq⟩ := Jump.complete_m o
  let k := pair_l p q
  have l : P k ↔ Y k=false := by simpa only [P, k, fst_pair_l] using (ep k).symm
  have r : Q k ↔ Y k=true := by simpa only [Q, k, snd_pair_l] using (eq k).symm
  cases b : Y k with
  | false =>
    rcases cover k (.inl (l.mpr b)) with h | h
    · simpa [b] using yes k h
    · simpa [b] using r.mp (subB k h)
  | true =>
    rcases cover k (.inr (r.mpr b)) with h | h
    · simpa [b] using l.mp (subA k h)
    · simpa [b] using no k h

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
