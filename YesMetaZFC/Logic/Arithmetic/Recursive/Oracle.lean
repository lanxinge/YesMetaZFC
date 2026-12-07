import YesMetaZFC.Logic.Arithmetic.Recursive.Certificate
import YesMetaZFC.Tactic.ObtainDep

/-! # 相对递归的有限计算证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def bit_l (X : Nat → Bool) (i : Nat) : Nat := if X i then 1 else 0

/-- 普通原始递归运算与实际的 oracle 查询生成相对原始递归运算。 -/
inductive Prim (X : Nat → Bool) : (Nat → Nat) → Prop where
  | pure {f : Nat → Nat} : primitive_l f → Prim X f
  | bit : Prim X (bit_l X)
  | pair {f g : Nat → Nat} : Prim X f → Prim X g → Prim X (fun x => pair_l (f x) (g x))
  | comp {f g : Nat → Nat} : Prim X f → Prim X g → Prim X (fun x => f (g x))
  | prec {f g : Nat → Nat} : Prim X f → Prim X g → Prim X (fun x => run_l f g (fst_l x) (snd_l x))

noncomputable def Ce_d (X : Nat → Bool) (P : Nat → Prop) : Prop :=
  ∃ v : Nat → Nat, Prim X v ∧ ∀ x, P x ↔ ∃ t, v (pair_l x t) = 1

noncomputable def Rec_d (X : Nat → Bool) (f : Nat → Nat) : Prop := Ce_d X (fun x => f (fst_l x) = snd_l x)

namespace Prim
variable {X : Nat → Bool} {f g F : Nat → Nat}

theorem mul_m (hf : Prim X f) (hg : Prim X g) : Prim X (fun x => f x * g x) := by
  simpa only [fst_pair_l,snd_pair_l] using (Prim.pure (primitive_l.mul_m .left .right)).comp (hf.pair hg)

theorem eq_m (hf : Prim X f) (hg : Prim X g) : Prim X (fun x => if f x=g x then 1 else 0) := by
  simpa only [fst_pair_l,snd_pair_l] using (Prim.pure (primitive_l.eq_test_m .left .right)).comp (hf.pair hg)

theorem all_m (h : Prim X F) (hf : Prim X f) (hg : Prim X g) :
    Prim X (fun x => all_l F (f x) (g x)) := by
  let step (x : Nat) := snd_l (snd_l x) * F (pair_l (fst_l x) (fst_l (snd_l x)))
  have hs : Prim X step := (Prim.pure (primitive_l.snd_m .right)).mul_m
    (h.comp (.pure (.pair .left (primitive_l.fst_m .right))))
  have e (a k : Nat) : run_l (fun _ => 1) step a k = all_l F a k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [run_l,all_l,step,ih]
  simpa only [fst_pair_l,snd_pair_l,e] using (Prim.prec (.pure (primitive_l.const_m 1)) hs).comp (hf.pair hg)

end Prim

/-- 证书附带 oracle 应答表。先核对每个应答，再用普通递归函数读该表。 -/
theorem bounded_m (X : Nat → Bool) {f b g : Nat → Nat} (hf : Recursive.Rec_d f) (hb : primitive_l b)
    (law : ∀ n a, (∀ i < b n, entry_l a i = bit_l X i) → f (pair_l n a) = g n) : Rec_d X g := by
  have graph := hf.graph_m (primitive_l.pair (primitive_l.fst_m .left) .right) (primitive_l.snd_m .left)
  obtain_dep ⟨v,hv,eq⟩ := graph
  -- z 的左分量是输入输出，右分量给出应答表及普通计算证书。
  let a (z : Nat) := fst_l (snd_l z)
  let w (z : Nat) := snd_l (snd_l z)
  let test (z : Nat) := v (pair_l (pair_l (fst_l z) (a z)) (w z))
  let line (z : Nat) := if entry_l (fst_l z) (snd_l z) = bit_l X (snd_l z) then 1 else 0
  have ha : primitive_l a := primitive_l.fst_m .right
  have hw : primitive_l w := primitive_l.snd_m .right
  have ht : primitive_l test := .comp hv (.pair (.pair .left ha) hw)
  have hl : Prim X line := (Prim.pure (primitive_l.entry_m .left .right)).eq_m (Prim.bit.comp (.pure .right))
  refine ⟨fun z => all_l line (a z) (b (fst_l (fst_l z))) * test z,
    (hl.all_m (.pure ha) (.pure (.comp hb (primitive_l.fst_m .left)))).mul_m (.pure ht),fun z => ?_⟩
  simp only [all_iff_l,line,mul_eq_one_l,a,w,test,fst_pair_l,snd_pair_l]
  constructor
  · intro h
    let t := pack_l (bit_l X) (b (fst_l z))
    have ok : ∀ i < b (fst_l z), entry_l t i = bit_l X i := fun i hi => entry_pack_l _ hi
    have h' : f (pair_l (fst_l z) t) = snd_l z := (law _ _ ok).trans h
    obtain ⟨u,hu⟩ := (eq (pair_l z t)).mp (by simpa only [fst_pair_l,snd_pair_l] using h')
    exact ⟨pair_l t u,by simpa [ok,hu]⟩
  · rintro ⟨c,one,ok⟩
    have agree (i : Nat) (hi : i < b (fst_l z)) : entry_l (fst_l c) i = bit_l X i := by
      have e := one i hi
      by_cases hc : entry_l (fst_l c) i = bit_l X i <;> simp_all
    have out := (eq (pair_l z (fst_l c))).mpr ⟨snd_l c,ok⟩
    exact (law _ _ agree).symm.trans (by simpa only [fst_pair_l,snd_pair_l] using out)

theorem pure_m (X : Nat → Bool) {f : Nat → Nat} (h : Recursive.Rec_d f) : Rec_d X f := by
  obtain_dep ⟨v,hv,e⟩ := h
  exact ⟨v,.pure hv,e⟩

/-- 先验证普通递归产生的地址，再在该地址查询 oracle。 -/
theorem query_m (X : Nat → Bool) {f : Nat → Nat} (h : Recursive.Rec_d f) : Rec_d X (fun i => bit_l X (f i)) := by
  obtain_dep ⟨v,hv,e⟩ := h
  let p (z : Nat) := pair_l (fst_l (fst_l z)) (fst_l (snd_l z))
  let q (z : Nat) := fst_l (snd_l z)
  let check (z : Nat) := if bit_l X (q z) = snd_l (fst_l z) then 1 else 0
  have l : primitive_l fst_l := .left
  have r : primitive_l snd_l := .right
  have hp : primitive_l p := .pair l.fst_m r.fst_m
  have hc : Prim X check := (Prim.bit.comp (.pure r.fst_m)).eq_m (.pure l.snd_m)
  refine ⟨fun z => v (pair_l (p z) (snd_l (snd_l z))) * check z,
    (Prim.pure (.comp hv (.pair hp r.snd_m))).mul_m hc,fun z => ?_⟩
  simp only [p,q,check,mul_eq_one_l,fst_pair_l,snd_pair_l]
  constructor
  · intro H
    obtain ⟨t,ht⟩ := (e (pair_l (fst_l z) (f (fst_l z)))).mp (by simp)
    exact ⟨pair_l (f (fst_l z)) t,by simp [H,ht]⟩
  · rintro ⟨t,ht,hb⟩
    have eq : f (fst_l z) = fst_l t := by
      simpa only [fst_pair_l,snd_pair_l] using (e (pair_l (fst_l z) (fst_l t))).mpr ⟨snd_l t,ht⟩
    by_cases H : bit_l X (fst_l t) = snd_l z
    · exact eq ▸ H
    · simp [H] at hb

end YesMetaZFC.Logic.Arithmetic.Recursive.Oracle
