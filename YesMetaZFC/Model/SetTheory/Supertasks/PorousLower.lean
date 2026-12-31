import YesMetaZFC.Model.SetTheory.Supertasks.PorousReorder
import YesMetaZFC.Model.SetTheory.Supertasks.UrnUniversal

/-! # 一致孔长的下多孔性

普通多孔集在所有足够长的前缀后都有统一长度的孔。
固定 k 的强多孔集要求从空前缀起就有长度 k 的孔。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

defₛ Block_l (A : Bits) (k n : Nat) := ∀ i, n ≤ i → i < n+k → A i
defₛ Porous_l (C : Family) := ∃ b k, ∀ x n, b ≤ n → Hole_l C x k n
defₛ Strong_l (k : Nat) (C : Family) := ∀ x n, Hole_l C x k n
defₛ read_l (A : Bits) (x : Plan) : Bits := fun i => A i ∧ x i = 1
defₛ InOrder_l (H : Family) (f : Plan) : Family := fun Z => ∃ X, H X ∧ X ∘ f = Z

variable {H : Family} {A : Bits}

theoremₛ avoid_lower_l (h : Hereditary_l H) (a : H A)
    (C : Nat → Family) (covers : ∀ X, H X → ∃ i, C i X)
    (k : Plan) (holes : ∀ i, ∃ b, ∀ x n, b ≤ n → Hole_l (C i) x (k i) n) :
    ¬ ∀ i, Often_l (Block_l A (k i)) := by
  intro all
  let P i z := ¬ C i (read_l A z)
  have dense i : DenseTest_l (fun _ => True) (P i) := by
    intro x _ m
    obtain ⟨b,u⟩ := holes i
    obtain ⟨n,l,w⟩ := all i (m+b)
    obtain ⟨y,e,out⟩ := u (read_l A x) n (by omega)
    let t : Plan := fun j => if j < n then x j else if y j then 1 else 0
    refine ⟨t,trivial,fun j v => ite_eq_left (by omega : j < n),n+k i,fun z p r => ?_⟩
    apply out
    refine ⟨_,r,fun j s => ?_⟩
    by_cases v : j < n
    · simpa only [read_l,p j s,t,v,ite_true] using (e j v).symm
    have pos := w j (by omega) s
    by_cases o : y j <;> simp [read_l,p j s,t,v,o,pos]
  obtain ⟨z,_,_,none⟩ := dense_meet_l dense (x := fun _ => 0) trivial 0
  obtain ⟨i,v⟩ := covers _ (h A (read_l A z) a (fun _ e => e.1))
  exact none i v

theoremₛ not_thick_l (A : Bits) :
    NotThick_l A ↔ ∃ k b, ∀ n, b ≤ n → ¬ Block_l A k n := by
  constructor
  · rintro ⟨k,u⟩
    refine ⟨k,0,fun n _ h => ?_⟩
    obtain ⟨j,l,v,p⟩ := u n
    exact p (h j l v)
  · rintro ⟨k,b,h⟩
    refine ⟨b+k,fun n => ?_⟩
    apply Classical.byContradiction
    intro no
    exact h (n+b) (by omega) (fun i s v => Classical.byContradiction fun t =>
      no ⟨i,by omega,by omega,t⟩)

theoremₛ miss_block_l (x : Bits) (k n : Nat) :
    Hole_l (fun Z => ¬ Block_l Z k n) x k n := by
  let y j := x j ∨ n ≤ j
  refine ⟨y,fun _ l => or_iff_left (Nat.not_le_of_lt l),?_⟩
  rintro ⟨Z,u,v⟩
  exact u (fun i g e => (v i e).mpr (Or.inr g))

theoremₛ Hole_l.sub_l {C D : Family} {x : Bits} {k n}
    (h : Hole_l C x k n) (sub : ∀ X, D X → C X) : Hole_l D x k n := by
  obtain ⟨y,v,p⟩ := h
  exact ⟨y,v,fun ⟨z,w,e⟩ => p ⟨z,sub z w,e⟩⟩

/-- 对向下闭族的普通多孔性分类，包括 Klinga–Nowik–Wąsik
定理 3.3 与 3.6 对理想的结论。 -/
theoremₛ lower_l (down : Hereditary_l H) :
    Sigma_l Porous_l H ↔ ∀ A, H A → NotThick_l A := by
  constructor
  · rintro ⟨C,v,u⟩ A a
    obtain ⟨b,g⟩ := Classical.axiomOfChoice v
    obtain ⟨k,p⟩ := Classical.axiomOfChoice g
    have no := avoid_lower_l down a C u k (fun i => ⟨b i,p i⟩)
    apply Classical.byContradiction
    intro thick
    refine no (fun i m => Classical.byContradiction fun stop =>
      thick ((not_thick_l A).mpr ⟨k i,m,fun n v g => stop ⟨n,v,g⟩⟩))
  · intro all
    let C k (A : Bits) := ∀ n, ¬ Block_l A k n
    refine ⟨C,fun k => ⟨0,k,fun x n _ => (miss_block_l x k n).sub_l (fun _ g => g n)⟩,
      fun A a => ?_⟩
    obtain ⟨k,v⟩ := all A a
    refine ⟨k,fun n g => ?_⟩
    obtain ⟨j,b,p,t⟩ := v n
    exact t (g j b p)

theoremₛ Hereditary_l.in_order_l (down : Hereditary_l H) {f : Plan} (v : Hotel.Full_l f) :
    Hereditary_l (InOrder_l H f) := by
  obtain ⟨g,p⟩ := Classical.axiomOfChoice v.2
  rintro _ Y ⟨X,h,rfl⟩ sub
  have small : H (Y ∘ g) := down X _ h (fun j e => by
    have t := sub (g j) e
    change X (f (g j)) at t
    rwa [p] at t)
  exact ⟨_,small,funext fun i => congrArg Y (v.1 (p (f i)))⟩

theoremₛ reorder_lower_l (down : Hereditary_l H) :
    Sigma_l Upper_l H ↔ ∃ f, Hotel.Full_l f ∧ Sigma_l Porous_l (InOrder_l H f) := by
  rw [permutation_l down]
  constructor
  · rintro ⟨f,v,g⟩
    refine ⟨f,v,(lower_l (down.in_order_l v)).mpr ?_⟩
    rintro _ ⟨X,t,rfl⟩
    exact g X t
  · rintro ⟨f,v,g⟩
    exact ⟨f,v,fun X t => (lower_l (down.in_order_l v)).mp g _ ⟨X,t,rfl⟩⟩

open YesMetaZFC.Logic.Arithmetic.NatPairing

defₛ Part_l (k b : Nat) (s X : Bits) :=
  Prefix_l b X s ∧ ∀ n, b ≤ n → ¬ Block_l X k n

theoremₛ part_strong_l {k : Nat} (pos : 0 < k) (b : Nat) (s : Bits) :
    Strong_l k (Part_l k b s) := by
  intro x n
  by_cases large : b ≤ n
  · exact (miss_block_l x k n).sub_l (fun _ h => h.2 n large)
  let y i := if i = n then ¬ s i else x i
  refine ⟨y,fun i l => by simp [y,Nat.ne_of_lt l],?_⟩
  rintro ⟨Z,⟨w,_⟩,g⟩
  have e := (w n (by omega)).symm.trans (g n (by omega))
  simp [y] at e

/-- 固定孔长 k 的可数覆盖恰好对应每个成员在某处以后不再有 k 连段。 -/
theoremₛ strong_l (down : Hereditary_l H) {k : Nat} (pos : 0 < k) :
    Sigma_l (Strong_l k) H ↔ ∀ X, H X → ¬ Often_l (Block_l X k) := by
  constructor
  · rintro ⟨C,v,u⟩ X a g
    exact avoid_lower_l down a C u (fun _ => k) (fun i => ⟨0,fun x n _ => v i x n⟩)
      (fun _ => g)
  · intro all
    let C n := Part_l k (unpair_l n).1 (finite_l (unpair_l n).2)
    refine ⟨C,fun _ => part_strong_l pos _ _,fun X h => ?_⟩
    obtain ⟨b,p⟩ := not_often_l (all X h)
    let x i := i < b ∧ X i
    have small : Bounded_l x b := fun _ h => h.1
    obtain ⟨a,t⟩ := small.code_l
    refine ⟨pair_l b a,?_⟩
    simp only [C,unpair_pair_l,t]
    exact ⟨fun _ l => ⟨fun v => ⟨l,v⟩,And.right⟩,p⟩

end YesMetaZFC.SetTheory.Supertasks.Porosity
