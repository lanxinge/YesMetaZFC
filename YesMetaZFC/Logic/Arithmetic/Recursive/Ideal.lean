import YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
import YesMetaZFC.Logic.Arithmetic.Recursive.Decision
import YesMetaZFC.Tactic.ObtainDep

/-! # 图灵理想、有限并和相对证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def join_l (X Y : Nat → Bool) (i : Nat) : Bool := if i%2 = 0 then X (i/2) else Y (i/2)

noncomputable def Down_d (S : (Nat → Bool) → Prop) : Prop :=
  ∀ X Y, S X → Rec_d X (bit_l Y) → S Y

structure Ideal_d (S : (Nat → Bool) → Prop) : Prop where
  inhabited_m : ∃ X, S X
  join_m : ∀ X Y, S X → S Y → S (join_l X Y)
  down_m : Down_d S

noncomputable def Family_d (S : (Nat → Bool) → Prop) (P : Nat → Prop) : Prop :=
  ∃ X, S X ∧ ∀ i, P i ↔ X i = true

theorem family_real_m {S : (Nat → Bool) → Prop} (X : Nat → Bool) :
    Family_d S (fun i => X i = true) ↔ S X := by
  refine ⟨fun ⟨Y, hy, e⟩ => ?_, fun hx => ⟨X, hx, fun _ => Iff.rfl⟩⟩
  have eq : X = Y := funext (fun i => Bool.eq_iff_iff.mpr (e i))
  exact eq ▸ hy

theorem family_nonempty_m {S : (Nat → Bool) → Prop} (h : ∃ X, S X) : Nonempty {P // Family_d S P} := by
  obtain ⟨X, hx⟩ := h
  exact ⟨⟨fun i => X i = true, (family_real_m X).mpr hx⟩⟩

theorem Ideal_d.nonempty_m {S : (Nat → Bool) → Prop} (h : Ideal_d S) : Nonempty {P // Family_d S P} :=
  family_nonempty_m h.inhabited_m

namespace Prim
variable {X Y : Nat → Bool} {f g p q : Nat → Nat}

theorem if_eq_m (hp : Prim X p) (hq : Prim X q) (hf : Prim X f) (hg : Prim X g) :
    Prim X (fun i => if p i = q i then f i else g i) := by
  let b (i : Nat) := if p i = q i then 1 else 0
  have hb : Prim X b := hp.eq_m hq
  have hn : Prim X (fun i => 1-b i) :=
    (Prim.pure (primitive_l.sub_m (primitive_l.const_m 1) primitive_l.id_m)).comp hb
  have h := (Prim.pure (primitive_l.add_m .left .right)).comp ((hb.mul_m hf).pair (hn.mul_m hg))
  have e (i : Nat) : b i * f i + (1-b i) * g i = (if p i = q i then f i else g i) := by
    by_cases hi : p i = q i <;> simp [b, hi]
  simpa only [fst_pair_l, snd_pair_l, e] using h

theorem rec_m (hf : Prim X f) : Rec_d X f := by
  have a : Prim X (fun z => f (fst_l (fst_l z))) := hf.comp (.pure (primitive_l.fst_m .left))
  have b : Prim X (fun z => snd_l (fst_l z)) := .pure (primitive_l.snd_m .left)
  refine ⟨_, a.eq_m b, fun i => ?_⟩
  by_cases h : f (fst_l i) = snd_l i <;> simp [h]

theorem transport_m (h : Prim Y f) (hy : Prim X (bit_l Y)) : Prim X f := by
  induction h with
  | pure h => exact .pure h
  | bit => exact hy
  | pair _ _ ih jh => exact .pair ih jh
  | comp _ _ ih jh => exact .comp ih jh
  | prec _ _ ih jh => exact .prec ih jh

/-- 配对输入的第 k 行只需一次 oracle 查询。 -/
theorem row_m (R : Nat → Nat → Bool) (k : Nat) : Prim (fun z => R (fst_l z) (snd_l z)) (bit_l (R k)) := by
  have h := (Prim.bit (X := fun z => R (fst_l z) (snd_l z))).comp (.pure (.pair (primitive_l.const_m k) primitive_l.id_m))
  change Prim _ (fun i => if R k i then 1 else 0)
  simpa only [bit_l, fst_pair_l, snd_pair_l] using h

theorem join_left_m (X Y : Nat → Bool) : Prim (join_l X Y) (bit_l X) := by
  have h := (Prim.bit (X := join_l X Y)).comp (.pure (primitive_l.mul_m (primitive_l.const_m 2) primitive_l.id_m))
  have eq : (fun i => bit_l (join_l X Y) (2*i)) = bit_l X := by funext i; simp [bit_l, join_l]
  exact eq ▸ h

theorem join_right_m (X Y : Nat → Bool) : Prim (join_l X Y) (bit_l Y) := by
  have h := (Prim.bit (X := join_l X Y)).comp
    (.pure (primitive_l.next_m (primitive_l.mul_m (primitive_l.const_m 2) primitive_l.id_m)))
  have e (n : Nat) : (2*n+1)%2 = 1 := by omega
  have d (n : Nat) : (2*n+1)/2 = n := by omega
  have eq : (fun i => bit_l (join_l X Y) (2*i+1)) = bit_l Y := by funext i; simp [bit_l, join_l, e, d]
  exact eq ▸ h

end Prim

theorem Ce_d.ex_m {X : Nat → Bool} {P : Nat → Prop} (h : Ce_d X P) :
    Ce_d X (fun i => ∃ a, P (pair_l i a)) := by
  obtain_dep ⟨v, hv, e⟩ := h
  refine ⟨_, hv.comp (.pure (.pair (.pair .left (primitive_l.fst_m .right)) (primitive_l.snd_m .right))), ?_⟩
  intro i
  simp only [fst_pair_l, snd_pair_l, e]
  exact ⟨fun ⟨a, b, h⟩ => ⟨pair_l a b, by simpa using h⟩, fun ⟨j, h⟩ => ⟨fst_l j, snd_l j, h⟩⟩

/-- 正反两种相对证书完全判定一个谓词时，特征函数相对于同一 oracle 可计算。 -/
theorem characteristic_m {X : Nat → Bool} {P : Nat → Prop} (pos : Ce_d X P) (neg : Ce_d X (fun i => ¬ P i)) :
    ∃ f : Nat → Bool, Rec_d X (bit_l f) ∧ ∀ i, P i ↔ f i = true := by
  obtain_dep ⟨p, hp, ep⟩ := pos
  obtain_dep ⟨q, hq, eq⟩ := neg
  obtain ⟨f, e⟩ := decide_cert_m p q ep eq
  let a (z : Nat) := pair_l (fst_l (fst_l z)) (snd_l z)
  let y (z : Nat) := snd_l (fst_l z)
  have ha : Prim X a := .pure (.pair (primitive_l.fst_m .left) .right)
  have hy : Prim X y := .pure (primitive_l.snd_m .left)
  have v := hy.if_eq_m (.pure (primitive_l.const_m 1)) (hp.comp ha)
    (hy.if_eq_m (.pure (primitive_l.const_m 0)) (hq.comp ha) (.pure .zero))
  refine ⟨f, ⟨_, v, ?_⟩, e⟩
  intro z
  simp only [a, y, fst_pair_l, snd_pair_l]
  by_cases h₁ : snd_l z = 1
  · simp only [ite_eq_left h₁, ← ep, e]
    rw [h₁]
    cases b : f (fst_l z) <;> simp [bit_l, b]
  · by_cases h₀ : snd_l z = 0
    · simp only [ite_eq_right h₁, ite_eq_left h₀, ← eq, e]
      rw [h₀]
      cases b : f (fst_l z) <;> simp [bit_l, b]
    · simp only [ite_eq_right h₁, ite_eq_right h₀, Nat.zero_ne_one, exists_false, iff_false]
      unfold bit_l
      split <;> omega

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
