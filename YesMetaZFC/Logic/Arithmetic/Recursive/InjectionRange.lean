import YesMetaZFC.Logic.Arithmetic.Recursive.ArithmeticClosure
import YesMetaZFC.Tactic.ObtainDep

/-! # 用自然数上全定义的单射的值域编码可枚举谓词

每个坐标的首份接受证书输出偶数 2n。所有其余阶段输出各自独有的奇数，
因此得到定义在全体自然数上的单射，也能处理空集和有限可枚举集。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

private noncomputable def first_d (v : Nat → Nat) (s : Nat) : Prop :=
  v s = 1 ∧ ∀ u < snd_l s, v (pair_l (fst_l s) u) ≠ 1

private theorem first_test_m {X : Nat → Bool} {v : Nat → Nat} (hv : Prim X v) : Test_d X (first_d v) := by
  have acc : Test_d X (fun s => v s = 1) := ⟨v, hv, fun _ => Iff.rfl⟩
  have prev := acc.pre_m (Prim.pure (.pair (primitive_l.fst_m .left) .right))
  apply (acc.and_m (prev.not_m.all_m primitive_l.right)).congr_m
  intro s; simp only [first_d, fst_pair_l, snd_pair_l]

private theorem first_unique_m {v : Nat → Nat} {s t : Nat} (hs : first_d v s) (ht : first_d v t)
    (coord : fst_l s = fst_l t) : s = t := by
  have lt {a b : Nat} (ha : first_d v a) (hb : first_d v b) (e : fst_l a = fst_l b) : ¬snd_l a < snd_l b := by
    intro h
    have no := hb.2 _ h
    rw [←e, pair_unpair_l] at no
    exact no ha.1
  have same := Nat.le_antisymm (Nat.le_of_not_gt (lt ht hs coord.symm)) (Nat.le_of_not_gt (lt hs ht coord))
  calc
    s = pair_l (fst_l s) (snd_l s) := (pair_unpair_l s).symm
    _ = pair_l (fst_l t) (snd_l t) := by rw [coord, same]
    _ = t := pair_unpair_l t

private theorem first_exists_m (v : Nat → Nat) {n t : Nat} (h : v (pair_l n t)=1) :
    ∃ u, first_d v (pair_l n u) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ j < t, v (pair_l n j)=1
    · obtain_dep ⟨j, lt, hj⟩ := e; exact ih j lt hj
    · exact ⟨t, h, by simpa only [fst_pair_l, snd_pair_l, not_exists, not_and] using e⟩

theorem Ce_d.injective_range_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) :
    ∃ f : Nat → Nat, Prim X f ∧ Function.Injective f ∧ ∀ n, P n ↔ ∃ s, f s = n+n := by
  obtain_dep ⟨v, hv, ev⟩ := h
  obtain_dep ⟨c, hc, ec⟩ := first_test_m hv
  let f (s : Nat) := if c s=1 then fst_l s+fst_l s else s+s+1
  have hf : Prim X f := hc.if_eq_m (.pure (primitive_l.const_m 1)) (.pure (primitive_l.add_m .left .left))
    (.pure (primitive_l.next_m (primitive_l.add_m primitive_l.id_m primitive_l.id_m)))
  refine ⟨f, hf, ?_, fun n => ?_⟩
  · intro s t e
    change (if c s=1 then fst_l s+fst_l s else s+s+1) = (if c t=1 then fst_l t+fst_l t else t+t+1) at e
    by_cases a : c s=1 <;> by_cases b : c t=1 <;> simp only [a, b, ite_true, ite_false] at e
    · exact first_unique_m ((ec s).mpr a) ((ec t).mpr b) (by omega)
    all_goals omega
  · constructor
    · intro hp
      obtain ⟨t, ht⟩ := (ev n).mp hp
      obtain ⟨u, hu⟩ := first_exists_m v ht
      exact ⟨pair_l n u, by simp only [f, ite_eq_left ((ec _).mp hu), fst_pair_l]⟩
    · rintro ⟨s, hs⟩
      by_cases a : c s=1
      · simp only [f, ite_eq_left a] at hs
        have en : fst_l s = n := by omega
        apply (ev n).mpr
        exact ⟨snd_l s, by rw [←en, pair_unpair_l]; exact ((ec _).mpr a).1⟩
      · simp only [f, ite_eq_right a] at hs
        omega

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
