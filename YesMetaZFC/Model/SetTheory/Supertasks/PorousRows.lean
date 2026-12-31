import YesMetaZFC.Model.SetTheory.Supertasks.UpperPorosity

/-! # 从有限集合的遗漏构造一步空洞

若一行的集合最终全都未被完整包含，固定一个临界秩 k。
前 k 项可无穷多次同时取 1，前 k+1 项最终不能同时取 1。
此时第 k+1 个位置就是一个一步空洞。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical YesMetaZFC.Logic.Arithmetic.NatPairing

defₛ Head_l (D X : Bits) (k : Nat) := ∀ i, D i → tally_l D i < k → X i

defₛ Layer_l (R : Mask) (k b : Nat) (X : Bits) :=
  Often_l (fun n => Head_l (R n) X k) ∧ ∀ n, b ≤ n → ¬ Head_l (R n) X (k+1)

variable {R : Mask} {X : Bits} {H : Family} {k b : Nat}

theoremₛ layer_one_l (r : Moving_l R) (k b : Nat) : One_l (Layer_l R k b) := by
  obtain ⟨_,g⟩ := r
  intro X p a
  obtain ⟨n,l,v⟩ := p.1 (a+b)
  have no := p.2 n (by omega)
  have fail : ∃ i, R n i ∧ tally_l (R n) i < k+1 ∧ ¬ X i :=
    Classical.byContradiction fun u => no (fun i h t => Classical.byContradiction fun b =>
      u ⟨i,h,t,b⟩)
  obtain ⟨i,t,m,bad⟩ := fail
  have late := (g n).2 i t
  have e : tally_l (R n) i = k :=
    Nat.le_antisymm (Nat.le_of_lt_succ m) (Nat.le_of_not_lt (fun d => bad (v i t d)))
  let Y j := X j ∨ j = i
  refine ⟨i,by omega,Y,fun j u => or_iff_left (Nat.ne_of_lt u),?_⟩
  rintro ⟨Z,z,q⟩
  apply z.2 n (by omega)
  intro j w u
  have le : j ≤ i := Nat.le_of_not_lt fun s => by
    have more := tally_lt_l t s
    omega
  apply (q j (Nat.lt_succ_of_le le)).mpr
  rcases Nat.eq_or_lt_of_le le with rfl|s
  · exact Or.inr rfl
  · exact Or.inl (v j w (by rw [← e]; exact tally_lt_l w s))

theoremₛ layer_of_miss_l (r : Moving_l R)
    (h : ∃ b, ∀ n, b ≤ n → ¬ Fits_l (R n) X) :
    ∃ k b, Layer_l R k b X := by
  obtain ⟨m,g⟩ := r
  obtain ⟨a,v⟩ := h
  apply Classical.byContradiction
  intro no
  have all j : Often_l (fun n => Head_l (R n) X j) := by
    induction j with
    | zero => exact fun b => ⟨b,Nat.le_refl _,fun _ _ s => (Nat.not_lt_zero _ s).elim⟩
    | succ j ih =>
      apply Classical.byContradiction
      intro miss
      obtain ⟨b,t⟩ := not_often_l miss
      exact no ⟨j,b,ih,t⟩
  obtain ⟨n,l,t⟩ := all m a
  exact v n l (fun i w => t i w (Nat.lt_of_lt_of_le
    (tally_lt_l w (Nat.lt_succ_self i)) ((g n).1 _)))

theoremₛ Obstruction_l.one_l (h : Obstruction_l H) : Sigma_l One_l H := by
  obtain ⟨A,r,v⟩ := h
  let C n :=
    let p := unpair_l n
    let s := unpair_l p.2
    Layer_l (A p.1) s.1 s.2
  refine ⟨C,fun _ => layer_one_l (r _) _ _,fun X p => ?_⟩
  obtain ⟨i,u⟩ := v X p
  obtain ⟨k,b,t⟩ := layer_of_miss_l (r i) u
  exact ⟨pair_l i (pair_l k b),by simpa only [C,unpair_pair_l] using t⟩

end YesMetaZFC.SetTheory.Supertasks.Porosity
