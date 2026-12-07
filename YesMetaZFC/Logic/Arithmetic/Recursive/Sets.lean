import YesMetaZFC.Logic.Arithmetic.Recursive.Table
import YesMetaZFC.Tactic.ObtainDep

/-! # 递归数集与布尔运算

正反两面各由原始递归验证器接受。析取证书的首字段指明应当使用哪一个验证器。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def RecSet_d (P : Nat → Prop) : Prop := Ce_d P ∧ Ce_d (fun i => ¬ P i)

theorem Ce_d.or_m {P Q : Nat → Prop} (hp : Ce_d P) (hq : Ce_d Q) :
    Ce_d (fun i => P i ∨ Q i) := by
  obtain_dep ⟨p, h₁, ep⟩ := hp
  obtain_dep ⟨q, h₂, eq⟩ := hq
  let a (z : Nat) := pair_l (fst_l z) (snd_l (snd_l z))
  let v (z : Nat) := if fst_l (snd_l z) = 0 then p (a z) else q (a z)
  have ha : primitive_l a := .pair .left (primitive_l.snd_m .right)
  have hv : Rec_d v := Rec_d.if_eq_m (.prim_m (primitive_l.fst_m .right)) (.const_m 0)
    (.prim_m (.comp h₁ ha)) (.prim_m (.comp h₂ ha))
  apply ((hv.graph_m primitive_l.id_m (primitive_l.const_m 1)).ex_m).congr_m
  intro i
  simp only [v, a, fst_pair_l, snd_pair_l, ep, eq]
  constructor
  · rintro ⟨t, ht⟩
    split at ht
    · exact Or.inl ⟨_, ht⟩
    · exact Or.inr ⟨_, ht⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨pair_l 0 t, by simpa using ht⟩
    · exact ⟨pair_l 1 t, by simpa using ht⟩

namespace RecSet_d
variable {P Q : Nat → Prop}

theorem congr_m (h : RecSet_d P) (e : ∀ x, P x ↔ Q x) : RecSet_d Q :=
  ⟨h.1.congr_m e, h.2.congr_m (fun x => not_congr (e x))⟩

theorem of_rec_m {f : Nat → Nat} (hf : Rec_d f) : RecSet_d (fun x => f x = 1) := by
  refine ⟨hf.graph_m primitive_l.id_m (primitive_l.const_m 1), ?_⟩
  have h := (Rec_d.if_eq_m hf (.const_m 1) (.const_m 0) (.const_m 1)).graph_m
    primitive_l.id_m (primitive_l.const_m 1)
  exact h.congr_m (fun x => by by_cases e : f x = 1 <;> simp [e])

theorem const_m (p : Prop) : RecSet_d (fun _ => p) := by
  by_cases h : p
  · exact (of_rec_m (.const_m 1)).congr_m (fun _ => by simp [h])
  · exact (of_rec_m (.const_m 0)).congr_m (fun _ => by simp [h])

theorem nonempty_m : Nonempty {X // RecSet_d X} := ⟨⟨fun _ => False, const_m False⟩⟩

theorem not_m (h : RecSet_d P) : RecSet_d (fun x => ¬ P x) :=
  ⟨h.2, h.1.congr_m (fun _ => (Classical.not_not).symm)⟩

theorem and_m (hp : RecSet_d P) (hq : RecSet_d Q) : RecSet_d (fun x => P x ∧ Q x) :=
  ⟨hp.1.and_m hq.1, (hp.2.or_m hq.2).congr_m (fun x => by by_cases h : P x <;> simp [h])⟩

theorem or_m (hp : RecSet_d P) (hq : RecSet_d Q) : RecSet_d (fun x => P x ∨ Q x) :=
  ⟨hp.1.or_m hq.1, (hp.2.and_m hq.2).congr_m (fun x => by by_cases h : P x <;> simp [h])⟩

theorem lt_m {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    RecSet_d (fun x => f x < g x) :=
  (of_rec_m (.prim_m (primitive_l.lt_test_m hf hg))).congr_m
    (fun x => by by_cases h : f x < g x <;> simp [h])

theorem eq_m {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    RecSet_d (fun x => f x = g x) :=
  (of_rec_m (.prim_m (primitive_l.eq_test_m hf hg))).congr_m
    (fun x => by by_cases h : f x = g x <;> simp [h])

end RecSet_d
theorem Rec_d.log2_m : Rec_d Nat.log2 := by
  have h₀ := (RecSet_d.eq_m primitive_l.left (primitive_l.const_m 0)).and_m
    (RecSet_d.eq_m primitive_l.right (primitive_l.const_m 0))
  have h₁ := (RecSet_d.lt_m primitive_l.left (primitive_l.pow_two_m .right)).not_m.and_m
    (RecSet_d.lt_m primitive_l.left (primitive_l.pow_two_m (primitive_l.next_m .right)))
  apply (h₀.or_m h₁).1.congr_m
  intro z
  by_cases h : fst_l z = 0
  · simp [h, Nat.two_pow_pos, eq_comm]
  · simpa only [h, false_and, false_or, Nat.not_lt] using (Nat.log2_eq_iff (k := snd_l z) h).symm

end YesMetaZFC.Logic.Arithmetic.Recursive
