import YesMetaZFC.Logic.Arithmetic.Recursive.ArithmeticClosure
import YesMetaZFC.Tactic.ObtainDep

/-! # 单个 oracle 的有限跳跃及其向下闭包

跳跃的每一层都以关系给出，同时存在的同层表示逐点相同。证明所有有限层分别
存在便足以构造跳跃闭包，整个过程无需选取一条取值于实数的无限序列。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

theorem Rec_d.join_m {X Y Z : Nat → Bool} (hy : Rec_d X (bit_l Y)) (hz : Rec_d X (bit_l Z)) :
    Rec_d X (bit_l (join_l Y Z)) := by
  obtain_dep ⟨p, hp, ep⟩ := hy
  obtain_dep ⟨q, hq, eq⟩ := hz
  let addr (z : Nat) := pair_l (pair_l (fst_l (fst_l z)/2) (snd_l (fst_l z))) (snd_l z)
  let side (z : Nat) := fst_l (fst_l z)%2
  have l := primitive_l.fst_m primitive_l.left
  have a : primitive_l addr := .pair (.pair (.comp primitive_l.div_two_m l) (primitive_l.snd_m .left)) .right
  have b : primitive_l side := .comp primitive_l.mod_two_m l
  refine ⟨_, (Prim.pure b).if_eq_m (.pure .zero) (hp.comp (.pure a)) (hq.comp (.pure a)), fun i => ?_⟩
  by_cases h : fst_l i%2=0
  · simpa only [bit_l, join_l, side, addr, fst_pair_l, snd_pair_l, ite_eq_left h] using ep (pair_l (fst_l i/2) (snd_l i))
  · simpa only [bit_l, join_l, side, addr, fst_pair_l, snd_pair_l, ite_eq_right h] using eq (pair_l (fst_l i/2) (snd_l i))

namespace Jump

inductive Iter_d (X : Nat → Bool) : Nat → (Nat → Bool) → Prop where
  | zero : Iter_d X 0 X
  | succ {n Y J} : Iter_d X n Y → (∀ i, jump_d Y i ↔ J i = true) → Iter_d X (n+1) J

variable {X A B : Nat → Bool} {m n : Nat}

theorem Iter_d.unique_m (h : Iter_d X n A) (k : Iter_d X n B) : A = B := by
  induction h generalizing B with
  | zero => cases k; rfl
  | succ _ e ih =>
    cases k with
    | succ t d =>
      cases ih t
      exact funext (fun i => Bool.eq_iff_iff.mpr ((e i).symm.trans (d i)))

theorem Iter_d.below_m (h : Iter_d X m A) (k : Iter_d X n B) (le : m≤n) : Rec_d B (bit_l A) := by
  induction k generalizing m A with
  | zero =>
    have hm : m=0 := Nat.eq_zero_of_le_zero le
    subst m; cases h; exact Prim.bit.rec_m
  | @succ n Y J k e ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (ih h (by omega)).trans_m (Jump.below_m e)
    · cases h.unique_m (.succ k e); exact Prim.bit.rec_m

/-- 严格较高的有限层不能由任何较低层计算。 -/
theorem Iter_d.strict_m (h : Iter_d X m A) (k : Iter_d X n B) (lt : m<n) : ¬ Rec_d A (bit_l B) := by
  cases k with
  | zero => omega
  | succ prev e =>
    intro red
    exact Jump.strict_m e (red.trans_m (h.below_m prev (by omega)))

noncomputable def Hull_d (X A : Nat → Bool) : Prop := ∃ n J, Iter_d X n J ∧ Rec_d J (bit_l A)

theorem base_m (X : Nat → Bool) : Hull_d X X := ⟨0, X, .zero, Prim.bit.rec_m⟩

theorem ideal_m (X : Nat → Bool) : Ideal_d (Hull_d X) where
  inhabited_m := ⟨X, base_m X⟩
  down_m _ _ h r := by
    obtain_dep ⟨n, J, hn, b⟩ := h
    exact ⟨n, J, hn, r.trans_m b⟩
  join_m _ _ h k := by
    obtain_dep ⟨m, A, ha, ra⟩ := h
    obtain_dep ⟨n, B, hb, rb⟩ := k
    rcases Nat.le_total m n with le | le
    · exact ⟨n, B, hb, (ra.trans_m (ha.below_m hb le)).join_m rb⟩
    · exact ⟨m, A, ha, ra.join_m (rb.trans_m (hb.below_m ha le))⟩

theorem Iter_d.mem_m {F : (Nat → Bool) → Prop} (closed : JumpClosed_d F) (hx : F X) (h : Iter_d X n A) : F A := by
  induction h with
  | zero => exact hx
  | succ _ e ih =>
    obtain_dep ⟨J, hj, eq⟩ := closed _ ih
    have same := funext (fun i => Bool.eq_iff_iff.mpr ((e i).symm.trans (eq i)))
    exact same ▸ hj

theorem least_m {F : (Nat → Bool) → Prop} (down : Down_d F) (closed : JumpClosed_d F) (hx : F X)
    (h : Hull_d X A) : F A := by
  obtain_dep ⟨n, J, hn, r⟩ := h
  exact down J A (hn.mem_m closed hx) r

theorem stages_m {F : (Nat → Bool) → Prop} (closed : JumpClosed_d F) (hx : F X) (n : Nat) :
    ∃ J, Iter_d X n J ∧ F J := by
  induction n with
  | zero => exact ⟨X, .zero, hx⟩
  | succ n ih =>
    obtain_dep ⟨A, ha, hA⟩ := ih
    obtain_dep ⟨J, hj, e⟩ := closed _ hA
    exact ⟨J, .succ ha e, hj⟩

theorem hull_jump_iff_m (X : Nat → Bool) : JumpClosed_d (Hull_d X) ↔ ∀ n, ∃ J, Iter_d X n J := by
  constructor
  · intro closed n
    obtain_dep ⟨J, h, _⟩ := stages_m closed (base_m X) n
    exact ⟨J, h⟩
  · rintro stages A ⟨n, Y, hn, red⟩
    obtain ⟨K, hk⟩ := stages (n+1)
    cases hk with
    | succ prev eK =>
      cases hn.unique_m prev
      obtain ⟨e, he⟩ := complete_m (relative_ce_m red)
      refine ⟨fun i => K (pair_l e i), ⟨n+1, K, .succ hn eK, ?_⟩, fun i => (he i).trans (eK _)⟩
      exact (Prim.bit.comp (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).rec_m

/-- 任何单个生成实数都不能计算全部有限跳跃，甚至不要求归约指标统一。 -/
theorem unbounded_m (stages : ∀ n, ∃ J, Iter_d X n J) (h : Hull_d X A) :
    ∃ n J, Iter_d X n J ∧ ¬ Rec_d A (bit_l J) := by
  obtain_dep ⟨m, Y, hy, red⟩ := h
  obtain ⟨J, hj⟩ := stages (m+1)
  exact ⟨m+1, J, hj, fun r => hy.strict_m hj (Nat.lt_succ_self _) (r.trans_m red)⟩

end Jump
end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
