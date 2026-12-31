import YesMetaZFC.Model.SetTheory.Supertasks.PorousRows

/-! # 一次选定全部有限前缀可能需要的响应

对每个有限支撑 x、集合号 i 和大小上界 r，若在任意靠后处
添加至多 r 个 1 即可离开第 i 个闭包，预先各选一行这样的添加。
同时命中各行就提供一个共同的可用位置集 A。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical YesMetaZFC.Logic.Arithmetic.NatPairing

defₛ Plus_l (x D : Bits) : Bits := fun i => x i ∨ D i
defₛ Bounded_l (x : Bits) (b : Nat) := ∀ j, x j → j < b
defₛ Out_l (C : Family) (x : Bits) := ∃ m, ¬ Live_l C x m
defₛ Escape_l (C : Family) (x : Bits) (r : Nat) :=
  ∀ n, ∃ D, Size_l D r ∧ Late_l D n ∧ Out_l C (Plus_l x D)

defₛ Responds_l (A : Bits) (C : Nat → Family) :=
  ∀ x b, Bounded_l x b → ∀ i r, Escape_l (C i) x r →
    ∀ n, ∃ D, Size_l D r ∧ Late_l D n ∧ Fits_l D A ∧ Out_l (C i) (Plus_l x D)

defₛ finite_l (a : Nat) : Bits := fun i =>
  i < (unpair_l a).1 ∧
    ∃ x, Gamma.word_l x (unpair_l a).1 = (unpair_l a).2 ∧ x i

variable {x A D : Bits} {b r n : Nat} {H : Family} {C : Nat → Family}

theoremₛ Bounded_l.code_l (h : Bounded_l x b) : ∃ a, finite_l a = x := by
  refine ⟨pair_l b (Gamma.word_l x b),funext fun i => ?_⟩
  simp only [finite_l,unpair_pair_l]
  apply propext
  exact ⟨fun ⟨l,y,e,p⟩ => (Gamma.unpack_l e i l).mp p,fun v => ⟨h i v,x,rfl,v⟩⟩

theoremₛ empty_size_l (r : Nat) : Size_l (fun _ => False) r :=
  fun n => by rw [tally_empty_l]; exact Nat.zero_le _

defₛ Task_l (C : Family) (x : Bits) (r n : Nat) (D : Bits) :=
  Size_l D r ∧ Late_l D n ∧ (Escape_l C x r → Out_l C (Plus_l x D))

theoremₛ task_l (C : Family) (x : Bits) (r n : Nat) : ∃ D, Task_l C x r n D := by
  by_cases h : Escape_l C x r
  · obtain ⟨D,s,l,u⟩ := h n
    exact ⟨D,s,l,fun _ => u⟩
  exact ⟨_,empty_size_l _,fun _ p => p.elim,fun g => (h g).elim⟩

theoremₛ Hits_l.responses_l (h : Hits_l H) (C : Nat → Family) :
    ∃ A, H A ∧ Responds_l A C := by
  let i a := (unpair_l a).1
  let u a := (unpair_l (unpair_l a).2).1
  let r a := (unpair_l (unpair_l a).2).2
  obtain ⟨R,p⟩ := Classical.axiomOfChoice fun a =>
    Classical.axiomOfChoice (task_l (C (i a)) (finite_l (u a)) (r a))
  obtain ⟨A,w,g⟩ := h R (fun a => ⟨r a,fun n => ⟨(p a n).1,(p a n).2.1⟩⟩)
  refine ⟨A,w,fun x b s j t e n => ?_⟩
  obtain ⟨v,eq⟩ := s.code_l
  let a := pair_l j (pair_l v t)
  obtain ⟨m,l,fit⟩ := g a n
  have part : Task_l (C j) x t m (R a m) := by
    simpa only [i,u,r,a,unpair_pair_l,eq] using p a m
  exact ⟨R a m,part.1,fun z y => Nat.le_trans l (part.2.1 z y),fit,part.2.2 e⟩

defₛ Robust_l (C : Family) (x : Bits) (r a : Nat) :=
  ∀ D, Size_l D r → Late_l D a → ∀ m, Live_l C (Plus_l x D) m

theoremₛ robust_l {U : Family} (no : ¬ Escape_l U x r) :
    ∃ a, Robust_l U x r a := by
  apply Classical.byContradiction
  intro fail
  refine no (fun n => Classical.byContradiction fun bad => fail ⟨n,fun D s l m => ?_⟩)
  exact Classical.byContradiction fun h => bad ⟨D,s,l,m,h⟩

theoremₛ Robust_l.later_l {U : Family} (h : Robust_l U x r n) (l : n ≤ b) :
    Robust_l U x r b :=
  fun D s a => h D s (fun i t => Nat.le_trans l (a i t))

end YesMetaZFC.SetTheory.Supertasks.Porosity
