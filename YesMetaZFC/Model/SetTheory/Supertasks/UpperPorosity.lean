import YesMetaZFC.Model.SetTheory.Supertasks.GammaHit
import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # Cantor 空间中上多孔性的有限集合判据

采用 Klinga、Nowik、Wąsik, σ-Porosity of Certain Ideals, Definition 4.3。
Upper 允许每点使用不同的 K。One 固定 K=1。两者都只要求无穷多次。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical YesMetaZFC.Logic.Arithmetic.NatPairing

abbrev Family := Bits → Prop

defₛ Prefix_l (n : Nat) (x y : Bits) := ∀ i, i < n → (x i ↔ y i)
defₛ Live_l (C : Family) (x : Bits) (n : Nat) := ∃ y, C y ∧ Prefix_l n y x
defₛ Hole_l (C : Family) (x : Bits) (k n : Nat) :=
  ∃ y, Prefix_l n y x ∧ ¬ Live_l C y (n+k)

defₛ Upper_l (C : Family) := ∀ x, C x → ∃ k, Often_l (Hole_l C x k)
defₛ One_l (C : Family) := ∀ x, C x → Often_l (Hole_l C x 1)
defₛ Sigma_l (U : Family → Prop) (H : Family) :=
  ∃ C : Nat → Family, (∀ i, U (C i)) ∧ ∀ x, H x → ∃ i, C i x

defₛ Hereditary_l (H : Family) := ∀ x y, H x → (∀ j, y j → x j) → H y
defₛ Size_l (D : Bits) (k : Nat) := ∀ n, tally_l D n ≤ k
defₛ Late_l (D : Bits) (n : Nat) := ∀ i, D i → n ≤ i
defₛ Fits_l (D X : Bits) := ∀ i, D i → X i

/-- 每行有独立的大小上界。第 n 项的全部元素必须不小于 n。 -/
defₛ Moving_l (R : Mask) := ∃ k, ∀ n, Size_l (R n) k ∧ Late_l (R n) n

/-- 每张表都有一个成员，在每行完整包含无穷多项。 -/
defₛ Hits_l (H : Family) :=
  ∀ R : Nat → Mask, (∀ i, Moving_l (R i)) →
    ∃ X, H X ∧ ∀ i, Often_l (fun n => Fits_l (R i n) X)

defₛ Obstruction_l (H : Family) :=
  ∃ R : Nat → Mask, (∀ i, Moving_l (R i)) ∧
    ∀ X, H X → ∃ i b, ∀ n, b ≤ n → ¬ Fits_l (R i n) X

variable {x y z D : Bits} {k n m : Nat} {C H : Family}

theoremₛ Prefix_l.symm_l (p : Prefix_l m x y) : Prefix_l m y x := fun i l => (p i l).symm

theoremₛ Prefix_l.trans_l (p : Prefix_l m x y) (q : Prefix_l m y z) :
    Prefix_l m x z := fun i l => (p i l).trans (q i l)

theoremₛ Prefix_l.le_l (p : Prefix_l m x y) (l : n ≤ m) :
    Prefix_l n x y := fun i s => p i (Nat.lt_of_lt_of_le s l)

theoremₛ Live_l.le_l (h : Live_l C x m) (l : n ≤ m) : Live_l C x n :=
  h.imp fun _ v => ⟨v.1,v.2.le_l l⟩

theoremₛ Live_l.prefix_l (h : Live_l C x n) (e : Prefix_l n x y) : Live_l C y n :=
  h.imp fun _ v => ⟨v.1,v.2.trans_l e⟩

theoremₛ Hole_l.enlarge_l (h : Hole_l C x k n) (l : k ≤ m) : Hole_l C x m n :=
  h.imp fun _ v => ⟨v.1,fun g => v.2 (g.le_l (Nat.add_le_add_left l _))⟩

theoremₛ Hole_l.prefix_l (h : Hole_l C x k n) (e : Prefix_l n x y) : Hole_l C y k n :=
  h.imp fun _ v => ⟨v.1.trans_l e,v.2⟩

theoremₛ Sigma_l.upper_l (h : Sigma_l One_l H) : Sigma_l Upper_l H := by
  obtain ⟨C,g,p⟩ := h
  exact ⟨C,fun i x v => ⟨1,g i x v⟩,p⟩

theoremₛ Size_l.finite_l (s : Size_l D k) : ∃ n, ∀ i, D i → i < n := by
  obtain ⟨n,h⟩ := not_often_l (p := D) (by
    intro inf
    obtain ⟨i,p,e⟩ := cofinal_rank_l inf k
    have v := tally_lt_l p (Nat.lt_succ_self i)
    exact Nat.not_lt_of_ge (s (i+1)) (e ▸ v))
  exact ⟨n,fun i p => Nat.lt_of_not_ge fun l => h i l p⟩

theoremₛ obstruction_iff_l (H : Family) : Obstruction_l H ↔ ¬ Hits_l H := by
  constructor
  · rintro ⟨R,r,f⟩ h
    obtain ⟨x,p,g⟩ := h R r
    obtain ⟨i,b,no⟩ := f x p
    obtain ⟨n,l,v⟩ := g i b
    exact no n l v
  intro h
  apply Classical.byContradiction
  intro no
  refine h (fun R r => Classical.byContradiction fun none => no ⟨R,r,fun X u => ?_⟩)
  apply Classical.byContradiction
  intro fail
  refine none ⟨X,u,fun i => Classical.byContradiction fun bad => ?_⟩
  obtain ⟨b,l⟩ := not_often_l bad
  exact fail ⟨i,b,l⟩

end YesMetaZFC.SetTheory.Supertasks.Porosity
