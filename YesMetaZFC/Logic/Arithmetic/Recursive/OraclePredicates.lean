import YesMetaZFC.Logic.Arithmetic.Recursive.Ideal
import YesMetaZFC.Tactic.ObtainDep

/-! # 带一个 oracle 的有界判定与可枚举证书

有界矩阵可以直接由相对原始递归测试判定。集合变量通过有限并的相应坐标读取，
测试的合取、否定和有界全称都在同一 oracle 上执行。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

theorem Ce_d.congr_m {X : Nat → Bool} {P Q : Nat → Prop} (h : Ce_d X P)
    (e : ∀ i, P i ↔ Q i) : Ce_d X Q := by
  obtain_dep ⟨v, hv, s⟩ := h
  exact ⟨v, hv, fun i => (e i).symm.trans (s i)⟩

theorem Ce_d.pre_m {X : Nat → Bool} {P : Nat → Prop} {f : Nat → Nat} (h : Ce_d X P) (hf : Prim X f) :
    Ce_d X (fun i => P (f i)) := by
  obtain_dep ⟨v, hv, e⟩ := h
  refine ⟨fun z => v (pair_l (f (fst_l z)) (snd_l z)), hv.comp (.pair (hf.comp (.pure .left)) (.pure .right)), ?_⟩
  intro i; simpa only [fst_pair_l, snd_pair_l] using e (f i)

theorem Ce_d.and_m {X : Nat → Bool} {P Q : Nat → Prop} (h : Ce_d X P) (k : Ce_d X Q) :
    Ce_d X (fun i => P i ∧ Q i) := by
  obtain_dep ⟨v, hv, e⟩ := h
  obtain_dep ⟨w, hw, d⟩ := k
  refine ⟨fun z => v (pair_l (fst_l z) (fst_l (snd_l z))) * w (pair_l (fst_l z) (snd_l (snd_l z))),
    (hv.comp (.pure (.pair .left (primitive_l.fst_m .right)))).mul_m (hw.comp (.pure (.pair .left (primitive_l.snd_m .right)))), ?_⟩
  intro i
  simp only [e, d, fst_pair_l, snd_pair_l, mul_eq_one_l]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨pair_l a b, by simp [ha, hb]⟩,
    fun ⟨t, ht⟩ => ⟨⟨fst_l t, ht.1⟩, ⟨snd_l t, ht.2⟩⟩⟩

/-- 有界多个相对计算的证书共用一张见证表。 -/
theorem Ce_d.all_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) {b : Nat → Nat} (hb : primitive_l b) :
    Ce_d X (fun i => ∀ j < b i, P (pair_l i j)) := by
  obtain_dep ⟨v, hv, e⟩ := h
  let check (z : Nat) := v (pair_l (pair_l (fst_l (fst_l z)) (snd_l z)) (entry_l (snd_l (fst_l z)) (snd_l z)))
  have hc : Prim X check := hv.comp (.pure (.pair (.pair (primitive_l.fst_m .left) .right)
    (primitive_l.entry_m (primitive_l.snd_m .left) .right)))
  refine ⟨fun z => all_l check z (b (fst_l z)), hc.all_m (.pure primitive_l.id_m) (.pure (.comp hb .left)), ?_⟩
  intro i
  simp only [e, fst_pair_l, all_iff_l, check, snd_pair_l]
  exact ⟨pack_witness_m (b i), fun ⟨t, ht⟩ j hj => ⟨entry_l t j, ht j hj⟩⟩

/-- 从函数图的计算证书读出给定输出值的原像。 -/
theorem Rec_d.fiber_m {X : Nat → Bool} {f : Nat → Nat} (h : Rec_d X f) (b : Nat) :
    Ce_d X (fun n => f n = b) := by
  obtain_dep ⟨v, hv, e⟩ := h
  refine ⟨fun z => v (pair_l (pair_l (fst_l z) b) (snd_l z)),
    hv.comp (.pure (.pair (.pair .left (primitive_l.const_m b)) .right)), fun n => ?_⟩
  simpa only [fst_pair_l, snd_pair_l] using e (pair_l n b)

noncomputable def Test_d (X : Nat → Bool) (P : Nat → Prop) : Prop :=
  ∃ f, Prim X f ∧ ∀ i, P i ↔ f i = 1

namespace Test_d
variable {X : Nat → Bool} {P Q : Nat → Prop}

theorem congr_m (h : Test_d X P) (e : ∀ i, P i ↔ Q i) : Test_d X Q := by
  obtain_dep ⟨f, hf, ef⟩ := h
  exact ⟨f, hf, fun i => (e i).symm.trans (ef i)⟩

theorem ce_m (h : Test_d X P) : Ce_d X P := by
  obtain_dep ⟨f, hf, ef⟩ := h
  exact ⟨_, hf.comp (.pure .left), fun i => (ef i).trans (by simp)⟩

theorem pre_m (h : Test_d X P) {f : Nat → Nat} (hf : Prim X f) : Test_d X (fun n => P (f n)) := by
  obtain_dep ⟨p, hp, e⟩ := h
  exact ⟨_, hp.comp hf, fun n => e (f n)⟩

theorem const_m (p : Prop) : Test_d X (fun _ => p) := by
  by_cases h : p
  · exact ⟨_, .pure (primitive_l.const_m 1), fun _ => by simp [h]⟩
  · exact ⟨_, .pure (primitive_l.const_m 0), fun _ => by simp [h]⟩

theorem eq_m {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    Test_d X (fun i => f i = g i) :=
  ⟨_, .pure (primitive_l.eq_test_m hf hg), fun i => by by_cases h : f i = g i <;> simp [h]⟩

theorem lt_m {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    Test_d X (fun i => f i < g i) :=
  ⟨_, .pure (primitive_l.lt_test_m hf hg), fun i => by by_cases h : f i < g i <;> simp [h]⟩

theorem not_m (h : Test_d X P) : Test_d X (fun i => ¬ P i) := by
  obtain_dep ⟨f, hf, ef⟩ := h
  refine ⟨_, hf.if_eq_m (.pure (primitive_l.const_m 1)) (.pure .zero) (.pure (primitive_l.const_m 1)), ?_⟩
  intro i
  by_cases e : f i = 1 <;> simp [ef, e]

theorem and_m (hp : Test_d X P) (hq : Test_d X Q) : Test_d X (fun i => P i ∧ Q i) := by
  obtain_dep ⟨p, hp, ep⟩ := hp
  obtain_dep ⟨q, hq, eq⟩ := hq
  exact ⟨_, hp.mul_m hq, fun i => by simp only [mul_eq_one_l, ep, eq]⟩

theorem or_m (hp : Test_d X P) (hq : Test_d X Q) : Test_d X (fun i => P i ∨ Q i) :=
  (hp.not_m.and_m hq.not_m).not_m.congr_m (fun i => by by_cases h : P i <;> simp [h])

theorem imp_m (hp : Test_d X P) (hq : Test_d X Q) : Test_d X (fun i => P i → Q i) :=
  (hp.not_m.or_m hq).congr_m (fun i => by by_cases h : P i <;> simp [h])

theorem iff_m (hp : Test_d X P) (hq : Test_d X Q) : Test_d X (fun i => P i ↔ Q i) :=
  ((hp.imp_m hq).and_m (hq.imp_m hp)).congr_m (fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩)

theorem all_m (h : Test_d X P) {b : Nat → Nat} (hb : primitive_l b) :
    Test_d X (fun i => ∀ j < b i, P (pair_l i j)) := by
  obtain_dep ⟨p, hp, ep⟩ := h
  exact ⟨_, hp.all_m (.pure primitive_l.id_m) (.pure hb), fun i => by simp only [ep, all_iff_l]⟩

theorem ex_m (h : Test_d X P) {b : Nat → Nat} (hb : primitive_l b) :
    Test_d X (fun i => ∃ j, j < b i ∧ P (pair_l i j)) :=
  ((h.not_m.all_m hb).not_m).congr_m (fun _ => by simp only [Classical.not_forall, exists_prop, Classical.not_not])

theorem real_m {F : (Nat → Bool) → Prop} (h : Test_d X P) (hI : Ideal_d F) (hx : F X) : Family_d F P := by
  obtain_dep ⟨Y, hy, e⟩ := characteristic_m h.ce_m h.not_m.ce_m
  exact ⟨Y, hI.down_m X Y hx hy, e⟩

end Test_d

/-- 预言机本身可计算时，相对可枚举证书就是普通可枚举证书。 -/
theorem computable_ce_m {X : Nat → Bool} {P : Nat → Prop} (hx : Recursive.Rec_d (bit_l X))
    (h : Ce_d X P) : Recursive.Ce_d P := by
  obtain_dep ⟨v, hv, ev⟩ := h
  have plain {f : Nat → Nat} (hf : Prim X f) : Recursive.Rec_d f := by
    induction hf with
    | pure h => exact .prim_m h
    | bit => exact hx
    | pair _ _ h k => exact h.pair_m k
    | comp _ _ h k => exact h.comp_m k
    | prec _ _ h k => exact h.fold_m k
  exact ((plain hv).graph_m primitive_l.id_m (primitive_l.const_m 1)).ex_m.congr_m (fun i => (ev i).symm)

theorem recursive_ideal_m : Ideal_d (fun X => Recursive.Rec_d (bit_l X)) where
  inhabited_m := ⟨fun _ => false, Recursive.Rec_d.const_m 0⟩
  down_m _ _ hx hy := computable_ce_m hx hy
  join_m X Y hx hy := by
    have half := Recursive.Rec_d.prim_m primitive_l.div_two_m
    have h := Recursive.Rec_d.if_eq_m (Recursive.Rec_d.prim_m primitive_l.mod_two_m)
      (.const_m 0) (hx.comp_m half) (hy.comp_m half)
    have e (i : Nat) : (if i%2=0 then bit_l X (i/2) else bit_l Y (i/2)) = bit_l (join_l X Y) i := by
      by_cases hi : i%2=0 <;> simp [join_l, bit_l, hi]
    simpa only [e] using h

theorem recursive_family_m (P : Nat → Prop) :
    Recursive.RecSet_d P ↔ Family_d (fun X => Recursive.Rec_d (bit_l X)) P := by
  have eq (f : Nat → Bool) : bit_l f = (fun n => (f n).toNat) := by
    funext n; cases hb : f n <;> simp [bit_l, hb]
  constructor
  · intro h
    obtain_dep ⟨f, hf, e⟩ := h.characteristic_m
    exact ⟨f, (congrArg Recursive.Rec_d (eq f)).mpr hf, e⟩
  · rintro ⟨f, hf, e⟩
    exact (Recursive.RecSet_d.char_iff_m e).mpr ((congrArg Recursive.Rec_d (eq f)).mp hf)

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
