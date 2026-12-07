import YesMetaZFC.Logic.Arithmetic.Recursive.FiniteOracle
import YesMetaZFC.Logic.Arithmetic.Recursive.OraclePredicates
import YesMetaZFC.Logic.Arithmetic.Recursive.Universal
import YesMetaZFC.Tactic.ObtainDep

/-! # 相对图灵跳跃的可枚举完备性与严格性

跳跃的一个编号由普通程序和输入组成。程序可以猜有限应答表与计算证书，
表的每项由真正的 oracle 核对。任意相对可枚举谓词都多一归约到这个固定谓词。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle.Jump
open NatPairing PrimitiveRecursive Finite
set_option autoImplicit false

noncomputable def jump_d (X : Nat → Bool) (z : Nat) : Prop :=
  ∃ w t k, Match_d X w ∧ Universal.sim_l k (fst_l z) (pair_l w (pair_l (snd_l z) t)) = 2

private theorem match_ce_m {X Y : Nat → Bool} (red : Rec_d X (bit_l Y)) : Ce_d X (Match_d Y) := by
  let a (z : Nat) := entry_l (snd_l (fst_l z)) (snd_l z)
  have ha : primitive_l a := primitive_l.entry_m (primitive_l.snd_m .left) .right
  have line := Ce_d.pre_m (P := fun v => bit_l Y (fst_l v) = snd_l v) red (Prim.pure (.pair .right ha))
  apply (line.all_m primitive_l.left).congr_m
  intro z
  simp only [Match_d, a, fst_pair_l, snd_pair_l, eq_comm]

/-- 能从 X 计算 Y 的应答时，Y 的跳跃仍相对 X 可枚举。 -/
theorem relative_ce_m {X Y : Nat → Bool} (red : Rec_d X (bit_l Y)) : Ce_d X (jump_d Y) := by
  let w (z : Nat) := fst_l (snd_l z)
  let t (z : Nat) := fst_l (snd_l (snd_l z))
  let k (z : Nat) := snd_l (snd_l (snd_l z))
  have hw : primitive_l w := primitive_l.fst_m .right
  have ht : primitive_l t := primitive_l.fst_m (primitive_l.snd_m .right)
  have hk : primitive_l k := primitive_l.snd_m (primitive_l.snd_m .right)
  have sim := Universal.sim_rec_m (.prim_m hk) (.prim_m (primitive_l.fst_m .left))
    (.prim_m (.pair hw (.pair (primitive_l.snd_m .left) ht)))
  apply (((match_ce_m red).pre_m (.pure hw)).and_m ((pure_m X sim).fiber_m 2)).ex_m.congr_m
  intro n
  simp only [jump_d, w, t, k, fst_pair_l, snd_pair_l]
  exact ⟨fun ⟨j, h⟩ => ⟨fst_l j, fst_l (snd_l j), snd_l (snd_l j), h⟩,
    fun ⟨w, t, k, h⟩ => ⟨pair_l w (pair_l t k), by simpa only [fst_pair_l, snd_pair_l] using h⟩⟩

theorem ce_m (X : Nat → Bool) : Ce_d X (jump_d X) := relative_ce_m (Prim.bit (X := X)).rec_m

/-- 归约只把一个固定的普通程序编号与原输入配对。 -/
theorem complete_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) :
    ∃ e, ∀ n, P n ↔ jump_d X (pair_l e n) := by
  obtain_dep ⟨v, hv, ev⟩ := h
  obtain_dep ⟨p, hp, ep⟩ := approx_m hv
  obtain ⟨c, hc⟩ := PrimitiveRecursive.complete_m (hp.eq_test_m (primitive_l.const_m 2))
  refine ⟨Universal.index_l c, fun n => ?_⟩
  simp only [jump_d, fst_pair_l, snd_pair_l]
  constructor
  · intro hn
    obtain ⟨t, ht⟩ := (ev n).mp hn
    obtain ⟨b, hb⟩ := (ep (pair_l n t)).2
    let w := pair_l b (pack_l (bit_l X) b)
    have ok : Match_d X w := match_pack_m X b
    have eq : p (pair_l w (pair_l n t)) = 2 := by
      simpa only [ht] using hb w (by simp [w]) ok
    obtain ⟨k, hk⟩ := Universal.complete_m c (pair_l w (pair_l n t))
    exact ⟨w, t, k, ok, by simpa [hc, eq] using hk k (Nat.le_refl _)⟩
  · rintro ⟨w, t, k, ok, yes⟩
    have hit := Universal.sound_m k c (pair_l w (pair_l n t)) (by omega)
    rw [yes, hc] at hit
    have two : p (pair_l w (pair_l n t)) = 2 := by
      by_cases h : p (pair_l w (pair_l n t)) = 2
      · exact h
      · simp [h] at hit
    rcases (ep (pair_l n t)).1 w ok with zero | value
    · change p (pair_l w (pair_l n t)) = 0 at zero
      rw [two] at zero
      cases zero
    · change p (pair_l w (pair_l n t)) = v (pair_l n t)+1 at value
      rw [two] at value
      exact (ev n).mpr ⟨t, (Nat.succ.inj value).symm⟩

theorem universal_iff_m {X : Nat → Bool} (P : Nat → Prop) :
    Ce_d X P ↔ ∃ e, ∀ n, P n ↔ jump_d X (pair_l e n) := by
  refine ⟨complete_m, ?_⟩
  rintro ⟨e, he⟩
  exact ((ce_m X).pre_m (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).congr_m (fun n => (he n).symm)

theorem computes_m {X J Y : Nat → Bool} (hJ : ∀ i, jump_d X i ↔ J i = true)
    (hy : Ce_d X (fun i => Y i = true)) : Rec_d J (bit_l Y) := by
  obtain ⟨e, he⟩ := complete_m hy
  have out : Y = (fun i => J (pair_l e i)) := funext (fun i => Bool.eq_iff_iff.mpr ((he i).trans (hJ _)))
  rw [out]
  exact (Prim.bit.comp (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).rec_m

theorem below_m {X J : Nat → Bool} (hJ : ∀ i, jump_d X i ↔ J i = true) : Rec_d J (bit_l X) :=
  computes_m hJ (((Prim.bit (X := X)).rec_m.fiber_m 1).congr_m (fun i => by simp [bit_l]))

theorem monotone_m {X Y J K : Nat → Bool} (h : Rec_d Y (bit_l X))
    (hJ : ∀ i, jump_d X i ↔ J i = true) (hK : ∀ i, jump_d Y i ↔ K i = true) : Rec_d K (bit_l J) :=
  computes_m hK ((relative_ce_m h).congr_m hJ)

/-- oracle 不能计算自身跳跃的特征函数。 -/
theorem strict_m {X J : Nat → Bool} (hJ : ∀ i, jump_d X i ↔ J i = true) :
    ¬ Rec_d X (bit_l J) := by
  intro h
  have anti := (h.fiber_m 0).pre_m (.pure (.pair primitive_l.id_m primitive_l.id_m))
  obtain ⟨e, he⟩ := complete_m anti
  have bad := (he e).trans (hJ (pair_l e e))
  change (bit_l J (pair_l e e) = 0 ↔ J (pair_l e e) = true) at bad
  cases v : J (pair_l e e) <;> simp [bit_l, v] at bad

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle.Jump

namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

theorem Ce_d.transport_m {X Y : Nat → Bool} {P : Nat → Prop} (h : Ce_d Y P) (red : Rec_d X (bit_l Y)) :
    Ce_d X P := by
  obtain ⟨e, he⟩ := Jump.complete_m h
  exact ((Jump.relative_ce_m red).pre_m (.pure (.pair (primitive_l.const_m e) primitive_l.id_m))).congr_m
    (fun n => (he n).symm)

/-- 相对可计算性可以沿实际的 oracle 图归约逐层复合。 -/
theorem Rec_d.trans_m {X Y : Nat → Bool} {f : Nat → Nat} (h : Rec_d Y f) (red : Rec_d X (bit_l Y)) :
    Rec_d X f := Ce_d.transport_m h red

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
