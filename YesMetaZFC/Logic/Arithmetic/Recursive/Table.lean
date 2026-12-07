import YesMetaZFC.Logic.Arithmetic.Recursive.Certificate

/-! # 有限表上的递归计算 -/
namespace YesMetaZFC.Logic.Arithmetic.Recursive
open NatPairing PrimitiveRecursive
set_option autoImplicit false

namespace Rec_d
variable {f g h a b : Nat → Nat}

theorem id_m : Rec_d id := .prim_m primitive_l.id_m
theorem const_m (n : Nat) : Rec_d (fun _ => n) := .prim_m (primitive_l.const_m n)
theorem fst_m (hf : Rec_d f) : Rec_d (fun x => fst_l (f x)) := (prim_m .left).comp_m hf
theorem snd_m (hf : Rec_d f) : Rec_d (fun x => snd_l (f x)) := (prim_m .right).comp_m hf
theorem add_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => f x + g x) := by
  simpa using (Rec_d.prim_m (primitive_l.add_m .left .right)).comp_m (hf.pair_m hg)
theorem sub_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => f x - g x) := by
  simpa using (Rec_d.prim_m (primitive_l.sub_m .left .right)).comp_m (hf.pair_m hg)
theorem mul_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => f x * g x) := by
  simpa using (Rec_d.prim_m (primitive_l.mul_m .left .right)).comp_m (hf.pair_m hg)
theorem entry_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => entry_l (f x) (g x)) := by
  simpa using (Rec_d.prim_m (primitive_l.entry_m .left .right)).comp_m (hf.pair_m hg)
theorem eq_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => if f x = g x then 1 else 0) := by
  simpa using (Rec_d.prim_m (primitive_l.eq_test_m .left .right)).comp_m (hf.pair_m hg)
theorem lt_m (hf : Rec_d f) (hg : Rec_d g) : Rec_d (fun x => if f x < g x then 1 else 0) := by
  simpa using (Rec_d.prim_m (primitive_l.lt_test_m .left .right)).comp_m (hf.pair_m hg)

theorem if_eq_m (hf : Rec_d f) (hg : Rec_d g) (ha : Rec_d a) (hb : Rec_d b) :
    Rec_d (fun x => if f x = g x then a x else b x) := by
  let p (x : Nat) := if f x = g x then 1 else 0
  have hp : Rec_d p := eq_m hf hg
  have e (x : Nat) : p x * a x + (1-p x) * b x = (if f x = g x then a x else b x) := by
    by_cases h : f x = g x <;> simp [p,h]
  simpa only [e] using (hp.mul_m ha).add_m (((const_m 1).sub_m hp).mul_m hb)

theorem if_lt_m (hf : Rec_d f) (hg : Rec_d g) (ha : Rec_d a) (hb : Rec_d b) :
    Rec_d (fun x => if f x < g x then a x else b x) := by
  let p (x : Nat) := if f x < g x then 1 else 0
  have hp : Rec_d p := lt_m hf hg
  have e (x : Nat) : (if p x = 1 then a x else b x) = (if f x < g x then a x else b x) := by
    by_cases h : f x < g x <;> simp [p,h]
  simpa only [e] using if_eq_m hp (const_m 1) ha hb

theorem all_m (hf : Rec_d f) (ha : Rec_d a) (hb : Rec_d b) :
    Rec_d (fun x => all_l f (a x) (b x)) := by
  let g (z : Nat) := snd_l (snd_l z) * f (pair_l (fst_l z) (fst_l (snd_l z)))
  have hg : Rec_d g := (snd_m (snd_m id_m)).mul_m (hf.comp_m ((fst_m id_m).pair_m (fst_m (snd_m id_m))))
  have eq (a n : Nat) : run_l (fun _ => 1) g a n = all_l f a n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run_l,all_l,g,ih]
  simpa only [eq] using run_m (const_m 1) hg ha hb

theorem pack_m (hf : Rec_d f) (ha : Rec_d a) (hb : Rec_d b) :
    Rec_d (fun x => pack_l (fun j => f (pair_l (a x) j)) (b x)) := by
  let g (z : Nat) := pair_l (f (pair_l (fst_l (fst_l z))
    (snd_l (fst_l z) - (fst_l (snd_l z)+1)))) (snd_l (snd_l z))
  have hl := fst_m (fst_m id_m)
  have hn := snd_m (fst_m id_m)
  have hj := fst_m (snd_m id_m)
  have hr := snd_m (snd_m id_m)
  have hg : Rec_d g := (hf.comp_m (hl.pair_m (hn.sub_m (hj.add_m (const_m 1))))).pair_m hr
  simpa only [g,pack_run_m] using run_m (const_m 0) hg (ha.pair_m hb) hb

end Rec_d

/-- 每一遍同时更新有限表，上一遍的表作为只读输入。 -/
noncomputable def rounds_l (f : Nat → Nat) (init a b : Nat) : Nat → Nat
  | 0 => pack_l (fun _ => init) b
  | k+1 => pack_l (fun j => f (pair_l a (pair_l (rounds_l f init a b k) j))) b

theorem rounds_entry_m (f : Nat → Nat) (init a b k i : Nat) (h : i < b) :
    entry_l (rounds_l f init a b (k+1)) i = f (pair_l a (pair_l (rounds_l f init a b k) i)) :=
  entry_pack_l _ h

theorem Rec_d.rounds_m {f a b k : Nat → Nat} (init : Nat) (hf : Rec_d f) (ha : Rec_d a) (hb : Rec_d b) (hk : Rec_d k) :
    Rec_d (fun x => rounds_l f init (a x) (b x) (k x)) := by
  open Rec_d in
  let g (z : Nat) := pack_l (fun i => f (pair_l (fst_l (fst_l z)) (pair_l (snd_l (snd_l z)) i))) (snd_l (fst_l z))
  have app : Rec_d (fun z => f (pair_l (fst_l (fst_l (fst_l z)))
      (pair_l (snd_l (snd_l (fst_l z))) (snd_l z)))) :=
    hf.comp_m ((fst_m (fst_m (fst_m id_m))).pair_m
      ((snd_m (snd_m (fst_m id_m))).pair_m (snd_m id_m)))
  have hg : Rec_d g := by
    simpa only [fst_pair_l,snd_pair_l,id] using app.pack_m id_m (snd_m (fst_m id_m))
  have h₀ : Rec_d (fun z => pack_l (fun _ => init) (snd_l z)) := (const_m init).pack_m id_m (snd_m id_m)
  have eq (a b k : Nat) : run_l (fun z => pack_l (fun _ => init) (snd_l z)) g (pair_l a b) k =
      rounds_l f init a b k := by
    induction k with
    | zero => simp [run_l,rounds_l]
    | succ k ih => simp [run_l,rounds_l,g,ih]
  simpa only [eq] using run_m h₀ hg (ha.pair_m hb) hk

end YesMetaZFC.Logic.Arithmetic.Recursive
