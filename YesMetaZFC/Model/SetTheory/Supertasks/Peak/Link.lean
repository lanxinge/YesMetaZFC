import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.ThreeRuns

/-! # 每次加入一个新位置的有限过程 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

/-- 在两个已读集合之间插入有限多步。检查条件只作用于新产生的状态。 -/
defₛ Link_l (Good : Bits → Prop) (P Q : Bits) :=
  ∀ (f : Plan) (n : Nat), Full_l f → Gone_l f n = P →
    ∃ g m, Full_l g ∧ Agrees_l f g n ∧ n ≤ m ∧ Gone_l g m = Q ∧
      ∀ t, n < t → t ≤ m → Good (Gone_l g t)

variable {P Q R : Bits} {Good H : Bits → Prop} {i n : Nat}

theoremₛ stay_l (Good : Bits → Prop) (P : Bits) : Link_l Good P P :=
  fun f n p e => ⟨f,n,p,fun _ _ => rfl,Nat.le_refl _,e,fun _ a b => by omega⟩

theoremₛ add_l (no : ¬ P i) (change : ∀ x, Q x ↔ P x ∨ x = i)
    (ok : Good Q) : Link_l Good P Q := by
  intro f n p e
  obtain ⟨g,q,a,r⟩ := append_one_l p (n := n) (x := i) (by rw [e]; exact no)
  have eq : Gone_l g (n+1) = Q := by
    rw [r,e]
    exact funext fun _ => propext (change _).symm
  refine ⟨g,n+1,q,a,Nat.le_succ _,eq,fun t s u => ?_⟩
  rw [show t = n+1 by omega,eq]
  exact ok

theoremₛ Link_l.then_l (a : Link_l Good P Q) (b : Link_l Good Q R) : Link_l Good P R := by
  intro f n p e
  obtain ⟨g,m,q,h,l,u,w⟩ := a f n p e
  obtain ⟨z,d,r,v,k,y,j⟩ := b g m q u
  refine ⟨z,d,r,h.trans_l v l,Nat.le_trans l k,y,fun t s stop => ?_⟩
  rcases Nat.le_total t m with lt|lt
  · rw [v.set_l lt]
    exact w t s lt
  rcases Nat.eq_or_lt_of_le lt with rfl|gt
  · rw [v.set_l (Nat.le_refl _)]
    exact w _ s (Nat.le_refl _)
  exact j t gt stop

theoremₛ Link_l.weaken_l (h : Link_l Good P Q) (e : ∀ S, Good S → H S) : Link_l H P Q := by
  intro f n p u
  obtain ⟨g,m,q,v,l,r,y⟩ := h f n p u
  exact ⟨g,m,q,v,l,r,fun t s a => e _ (y t s a)⟩

defₛ Early_l (P : Bits) := ∃ n, ∀ i, P i → i < n

theoremₛ start_l (h : Early_l P) : ∃ f n, Full_l f ∧ Gone_l f n = P := by
  obtain ⟨b,w⟩ := h
  have p : Full_l id := ⟨fun _ _ e => e,fun i => ⟨i,rfl⟩⟩
  obtain ⟨g,full,_,eq⟩ := fill_part_l p w (n := 0) (m := tally_l P b) rfl
    (by intro i r; obtain ⟨_,l,_⟩ := r; omega) (Nat.zero_le _)
  exact ⟨g,_,full,eq⟩

/-- 沿一列有限端点和有限步骤拼接成双射。对任意晚的阶段门槛 s，
之后的全部时刻都属于某个编号至少为 s 的有限过程。 -/
theoremₛ chain_l (A : Mask) (D : Nat → Bits → Prop) (first : Early_l (A 0))
    (increase : ∀ i, A i ≠ A (i+1)) (cover : ∀ i, ∃ n, A n i)
    (step : ∀ n, Link_l (D n) (A n) (A (n+1))) :
    ∃ f, Full_l f ∧ ∀ s, ∃ b, ∀ t, b ≤ t → ∃ n, s ≤ n ∧ D n (Gone_l f t) := by
  let X := Plan × Nat
  let ok (j : Nat) (x : X) := Full_l x.1 ∧ Gone_l x.1 x.2 = A j
  obtain ⟨f0,n0,p0,e0⟩ := start_l first
  have next j (x : X) : ∃ y : X, ok j x →
      ok (j+1) y ∧ Agrees_l x.1 y.1 x.2 ∧ x.2 < y.2 ∧
      ∀ t, x.2 < t → t ≤ y.2 → D j (Gone_l y.1 t) := by
    by_cases valid : ok j x
    · obtain ⟨g,m,q,v,l,r,w⟩ := step j _ _ valid.1 valid.2
      have lt : x.2 < m := Nat.lt_of_le_of_ne l fun a =>
        increase j (valid.2.symm.trans ((v.set_l (Nat.le_refl _)).symm.trans
          (by rw [a]; exact r)))
      exact ⟨(g,m),fun _ => ⟨⟨q,r⟩,v,lt,w⟩⟩
    exact ⟨x,fun e => (valid e).elim⟩
  obtain ⟨F,h⟩ := Classical.axiomOfChoice fun j => Classical.axiomOfChoice (next j)
  let x : Nat → X := Nat.rec (f0,n0) F
  let y j := (x j).1
  let n j := (x j).2
  have valid j : Full_l (y j) ∧ Gone_l (y j) (n j) = A j := by
    induction j with
    | zero => exact ⟨p0,e0⟩
    | succ j ih => exact (h j (x j) ih).1
  have event j : Agrees_l (y j) (y (j+1)) (n j) ∧ n j < n (j+1) ∧
      ∀ t, n j < t → t ≤ n (j+1) → D j (Gone_l (y (j+1)) t) :=
    (h j (x j) (valid j)).2
  have mono {i j} (l : i ≤ j) : n i ≤ n j := by
    induction l with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (event j).2.1)
  have strict : Strict_l n := fun i _ l => Nat.lt_of_lt_of_le (event i).2.1 (mono l)
  have stable {j k} (l : j ≤ k) : Agrees_l (y j) (y k) (n j) := by
    induction l with
    | refl => exact fun _ _ => rfl
    | @step k l ih => exact ih.trans_l (event k).1 (mono l)
  let f i := y (i+1) i
  have agree j : Agrees_l (y j) f (n j) := by
    intro i l
    rcases Nat.le_total j (i+1) with u|u
    · exact stable u i l
    exact (stable u i (strict.high_l (i+1))).symm
  refine ⟨f,⟨?_,?_⟩,fun s => ⟨n s+1,fun t l => ?_⟩⟩
  · intro i j e
    have hi := strict.high_l (i+j+1)
    rw [agree (i+j+1) i (by omega),agree (i+j+1) j (by omega)] at e
    exact (valid (i+j+1)).1.1 e
  · intro i
    obtain ⟨j,a⟩ := cover i
    have w : Gone_l f (n j) i := by rw [(agree j).set_l (Nat.le_refl _),(valid j).2]; exact a
    obtain ⟨k,_,e⟩ := w
    exact ⟨k,e⟩
  obtain ⟨j,_,u,v⟩ := Arrival.first_l (P := fun j => t ≤ n j) (strict.high_l t)
  have late : s < j := Nat.lt_of_not_ge fun w => by have := mono w; omega
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨j,Nat.le_of_lt_succ late,?_⟩
    rw [(agree (j+1)).set_l u]
    exact (event j).2.2 _ (Nat.lt_of_not_ge (v _ (Nat.lt_succ_self _))) u

end YesMetaZFC.SetTheory.Supertasks.Peak
