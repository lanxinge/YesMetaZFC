import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Closure
import YesMetaZFC.Tactic.ObtainDep

/-! # 有界验证使用的原始递归运算 -/
namespace YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive
open NatPairing
set_option autoImplicit false

noncomputable abbrev fst_l (x : Nat) := (unpair_l x).1
noncomputable abbrev snd_l (x : Nat) := (unpair_l x).2

@[simp] theorem fst_pair_l (a b : Nat) : fst_l (pair_l a b) = a :=
  congrArg Prod.fst (unpair_pair_l a b)

@[simp] theorem snd_pair_l (a b : Nat) : snd_l (pair_l a b) = b :=
  congrArg Prod.snd (unpair_pair_l a b)

namespace primitive_l
variable {f g p q : Nat → Nat}

theorem id_m : primitive_l (fun x => x) := by
  simpa only [pair_unpair_l] using (primitive_l.pair .left .right)

theorem const_m (a : Nat) : primitive_l (fun _ => a) := by
  induction a with
  | zero => exact .zero
  | succ n h => exact primitive_l.comp (f := Nat.succ) (g := fun _ => n) .succ h

theorem fst_m (h : primitive_l f) : primitive_l (fun x => fst_l (f x)) := .comp .left h
theorem snd_m (h : primitive_l f) : primitive_l (fun x => snd_l (f x)) := .comp .right h
theorem next_m (h : primitive_l f) : primitive_l (fun x => f x + 1) := .comp .succ h

theorem fold_m (hf : primitive_l f) (hg : primitive_l g) (hp : primitive_l p) (hq : primitive_l q) :
    primitive_l (fun x => run_l f g (p x) (q x)) := by
  simpa only [fst_pair_l, snd_pair_l] using (primitive_l.comp (.prec hf hg) (.pair hp hq))

theorem pred_m (h : primitive_l f) : primitive_l (fun x => f x - 1) := by
  have step : primitive_l (fun x => fst_l (snd_l x)) := fst_m (.right)
  have e (n : Nat) : run_l (fun _ => 0) (fun x => fst_l (snd_l x)) 0 n = n-1 := by
    cases n <;> simp [run_l]
  simpa only [e] using fold_m .zero step .zero h

theorem add_m (hf : primitive_l f) (hg : primitive_l g) : primitive_l (fun x => f x + g x) := by
  have step : primitive_l (fun x => snd_l (snd_l x) + 1) := next_m (snd_m .right)
  have e (a n : Nat) : run_l (fun x => x) (fun x => snd_l (snd_l x) + 1) a n = a+n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [run_l, snd_pair_l, ih]; rfl
  simpa only [e] using fold_m id_m step hf hg

theorem sub_m (hf : primitive_l f) (hg : primitive_l g) : primitive_l (fun x => f x - g x) := by
  have step : primitive_l (fun x => snd_l (snd_l x) - 1) := pred_m (snd_m .right)
  have e (a n : Nat) : run_l (fun x => x) (fun x => snd_l (snd_l x) - 1) a n = a-n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [run_l, snd_pair_l, ih]
      exact (Nat.sub_succ' a n).symm
  simpa only [e] using fold_m id_m step hf hg

theorem mul_m (hf : primitive_l f) (hg : primitive_l g) : primitive_l (fun x => f x * g x) := by
  have step : primitive_l (fun x => snd_l (snd_l x) + fst_l x) := add_m (snd_m .right) .left
  have e (a n : Nat) : run_l (fun _ => 0) (fun x => snd_l (snd_l x) + fst_l x) a n = a*n := by
    induction n with
    | zero => simp [run_l]
    | succ n ih => simp [run_l, ih, Nat.mul_succ]
  simpa only [e] using fold_m .zero step hf hg

theorem zero_test_m (h : primitive_l f) : primitive_l (fun x => if f x = 0 then 1 else 0) := by
  have e (n : Nat) : run_l (fun _ => 1) (fun _ => 0) 0 n = (if n=0 then 1 else 0) := by
    cases n <;> simp [run_l]
  simpa only [e] using fold_m (const_m 1) .zero .zero h

theorem lt_test_m (hf : primitive_l f) (hg : primitive_l g) :
    primitive_l (fun x => if f x < g x then 1 else 0) := by
  have e (x : Nat) : (f x + 1) - g x = 0 ↔ f x < g x := by omega
  simpa only [e] using zero_test_m (sub_m (next_m hf) hg)

theorem eq_test_m (hf : primitive_l f) (hg : primitive_l g) :
    primitive_l (fun x => if f x = g x then 1 else 0) := by
  have e (x : Nat) : (f x - g x) + (g x - f x) = 0 ↔ f x = g x := by omega
  simpa only [e] using zero_test_m (add_m (sub_m hf hg) (sub_m hg hf))

theorem pow_two_m (hf : primitive_l f) : primitive_l (fun x => 2 ^ f x) := by
  have step : primitive_l (fun x => snd_l (snd_l x) + snd_l (snd_l x)) :=
    add_m (snd_m .right) (snd_m .right)
  have e (n : Nat) : run_l (fun _ => 1) (fun x => snd_l (snd_l x) + snd_l (snd_l x)) 0 n = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run_l, ih, Nat.pow_succ, Nat.mul_two]
  simpa only [e] using fold_m (const_m 1) step .zero hf

end primitive_l

/-- 从第一个元素起嵌套配对。读取时只由验证器检查用到的前缀。 -/
noncomputable def pack_l (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pair_l (f 0) (pack_l (fun j => f (j+1)) n)

theorem pack_congr_m {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) : pack_l f n = pack_l g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack_l,pack_l,h 0 (Nat.zero_lt_succ _),ih (fun i hi => h _ (Nat.succ_lt_succ hi))]

private noncomputable def drop_l (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => snd_l (drop_l a n)

noncomputable def entry_l (a n : Nat) : Nat := fst_l (drop_l a n)

private theorem drop_pair_l (a t n : Nat) : drop_l (pair_l a t) (n+1) = drop_l t n := by
  induction n with
  | zero => simp [drop_l]
  | succ n ih => exact congrArg snd_l ih

theorem entry_pack_l (f : Nat → Nat) {i n : Nat} (h : i < n) : entry_l (pack_l f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [entry_l, pack_l, drop_l]
    | succ i =>
      simp only [pack_l, entry_l, drop_pair_l]
      exact ih (fun j => f (j+1)) (by omega)

/-- 逐项存在的有限多个见证可汇成一个自然数码。 -/
theorem pack_witness_m {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ j < n, ∃ a, P j a) : ∃ t, ∀ j < n, P j (entry_l t j) := by
  have e (k : Nat) (hk : ∀ j < k, ∃ a, P j a) : ∃ f : Nat → Nat, ∀ j < k, P j (f j) := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      obtain_dep ⟨f, hf⟩ := ih (fun j hj => hk j (Nat.lt_trans hj (Nat.lt_succ_self _)))
      obtain_dep ⟨a, ha⟩ := hk k (Nat.lt_succ_self _)
      refine ⟨fun j => if j=k then a else f j, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · simpa only [ite_eq_right (Nat.ne_of_lt hj)] using hf j hj
      · simpa using ha
  obtain_dep ⟨f, hf⟩ := e n h
  exact ⟨pack_l f n, fun j hj => by rw [entry_pack_l f hj]; exact hf j hj⟩

theorem primitive_l.entry_m {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    primitive_l (fun x => entry_l (f x) (g x)) := by
  have e (a n : Nat) : run_l (fun x => x) (fun x => snd_l (snd_l (snd_l x))) a n = drop_l a n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run_l, drop_l, ih]
  exact primitive_l.fst_m (by
    simpa only [e] using primitive_l.fold_m primitive_l.id_m (primitive_l.snd_m (primitive_l.snd_m .right)) hf hg)

/-- 从尾部装入有限表，迭代索引倒数，输出仍是从首项开始的嵌套配对。 -/
theorem pack_run_m (f : Nat → Nat) (a b : Nat) :
    run_l (fun _ => 0) (fun z => pair_l (f (pair_l (fst_l (fst_l z))
      (snd_l (fst_l z) - (fst_l (snd_l z)+1)))) (snd_l (snd_l z))) (pair_l a b) b =
      pack_l (fun j => f (pair_l a j)) b := by
  let g (z : Nat) := pair_l (f (pair_l (fst_l (fst_l z))
    (snd_l (fst_l z) - (fst_l (snd_l z)+1)))) (snd_l (snd_l z))
  have e (j : Nat) (hj : j ≤ b) : run_l (fun _ => 0) g (pair_l a b) j =
      pack_l (fun i => f (pair_l a (b-j+i))) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run_l,ih (by omega),pack_l]
      simp only [g,fst_pair_l,snd_pair_l,Nat.add_zero]
      congr 1
      apply congrArg (fun q => pack_l q j)
      funext i
      rw [show b-j+i = b-(j+1)+(i+1) by omega]
  simpa using e b (Nat.le_refl b)

theorem primitive_l.pack_m {f a b : Nat → Nat} (hf : primitive_l f) (ha : primitive_l a) (hb : primitive_l b) :
    primitive_l (fun x => pack_l (fun j => f (pair_l (a x) j)) (b x)) := by
  have l : primitive_l fst_l := .left
  have r : primitive_l snd_l := .right
  have h := primitive_l.pair
    (.comp hf (.pair l.fst_m (l.snd_m.sub_m r.fst_m.next_m))) r.snd_m
  simpa only [pack_run_m] using primitive_l.fold_m .zero h (.pair ha hb) hb

/-- 商与余数一起迭代，投影得到二除和奇偶性。 -/
theorem primitive_l.half_m : primitive_l (fun n => pair_l (n/2) (n%2)) := by
  let g (z : Nat) := pair_l (fst_l (snd_l (snd_l z)) + snd_l (snd_l (snd_l z))) (1-snd_l (snd_l (snd_l z)))
  have r : primitive_l (fun z => snd_l (snd_l z)) := primitive_l.snd_m .right
  have hg : primitive_l g := .pair (r.fst_m.add_m r.snd_m) ((const_m 1).sub_m r.snd_m)
  have e (n : Nat) : run_l (fun _ => 0) g 0 n = pair_l (n/2) (n%2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run_l,ih]
      simp only [g,fst_pair_l,snd_pair_l]
      congr 1 <;> omega
  simpa only [e] using fold_m .zero hg .zero id_m

theorem primitive_l.div_two_m : primitive_l (fun n => n/2) := by
  simpa only [fst_pair_l] using half_m.fst_m

theorem primitive_l.mod_two_m : primitive_l (fun n => n%2) := by
  simpa only [snd_pair_l] using half_m.snd_m

theorem primitive_l.bit_m {a i : Nat → Nat} (ha : primitive_l a) (hi : primitive_l i) :
    primitive_l (fun x => ((a x).testBit (i x)).toNat) := by
  let g (z : Nat) := snd_l (snd_l z)/2
  have hg : primitive_l g := .comp div_two_m (primitive_l.snd_m .right)
  have e (a j : Nat) : run_l id g a j = a/2^j := by
    induction j with
    | zero => simp [run_l]
    | succ j ih => simp [run_l,g,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]
  simpa only [e,Nat.toNat_testBit] using (.comp mod_two_m (fold_m id_m hg ha hi) :
    primitive_l (fun x => (run_l id g (a x) (i x))%2))

/-- 有界全称验证。乘积等于 1 当且仅当每一项都接受。 -/
noncomputable def all_l (F : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => all_l F a n * F (pair_l a n)

theorem mul_eq_one_l {a b : Nat} : a*b = 1 ↔ a=1 ∧ b=1 := by
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨ha,hb⟩ => by simp [ha,hb]⟩

theorem all_iff_l (F : Nat → Nat) (a n : Nat) :
    all_l F a n = 1 ↔ ∀ j < n, F (pair_l a j) = 1 := by
  induction n with
  | zero => simp [all_l]
  | succ n ih =>
    rw [all_l, mul_eq_one_l, ih]
    exact ⟨fun ⟨h,hn⟩ j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact h j hj
      · exact hn,
      fun h => ⟨fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _)), h n (Nat.lt_succ_self n)⟩⟩

theorem primitive_l.all_m {F f g : Nat → Nat} (hF : primitive_l F)
    (hf : primitive_l f) (hg : primitive_l g) : primitive_l (fun x => all_l F (f x) (g x)) := by
  have step : primitive_l (fun x => snd_l (snd_l x) * F (pair_l (fst_l x) (fst_l (snd_l x)))) :=
    primitive_l.mul_m (primitive_l.snd_m .right) (.comp hF (.pair .left (primitive_l.fst_m .right)))
  have e (a n : Nat) : run_l (fun _ => 1)
      (fun x => snd_l (snd_l x) * F (pair_l (fst_l x) (fst_l (snd_l x)))) a n = all_l F a n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run_l, all_l, ih]
  simpa only [e] using primitive_l.fold_m (primitive_l.const_m 1) step hf hg

end YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive
