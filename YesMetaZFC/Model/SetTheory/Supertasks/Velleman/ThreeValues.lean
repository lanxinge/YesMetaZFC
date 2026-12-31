import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Windows

/-! # 经过离散的三个值，局部小振荡推出全窗小振荡 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Three_l (z y : Rat) := y = 0 ∨ y = z ∨ y = -z

defₛ Bridge_l (F : Bits) (Y : Path) (s t : Nat) (e : Rat) :=
  ∀ i j, s ≤ i → i ≤ j → j ≤ t →
    (∀ u, i < u → u < j → ¬ F u) → Near_l e (Y j-Y i)

variable {F : Bits} {Y : Path} {s t i j : Nat} {e z : Rat}

private theorem between_l (p : ∃ u, i ≤ u ∧ u ≤ j ∧ F u) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ F a ∧ F b ∧
      (∀ u, i < u → u < a → ¬ F u) ∧ (∀ u, b < u → u < j → ¬ F u) := by
  obtain ⟨x,l,r,h⟩ := p
  obtain ⟨a,v,⟨y,w⟩,none⟩ := Arrival.first_l (P := fun n => i ≤ n ∧ F n) (n := x) ⟨l,h⟩
  obtain ⟨c,g,u,no⟩ := Arrival.first_l (P := fun n => F (j-n)) (n := j-x)
    (by rwa [Nat.sub_sub_self r])
  refine ⟨a,j-c,y,by omega,by omega,w,u,fun k m d z => none k d ⟨Nat.le_of_lt m,z⟩,?_⟩
  intro k a b yes
  apply no (j-k) (by omega)
  rwa [Nat.sub_sub_self (Nat.le_of_lt b)]

theoremₛ Bridge_l.same_l (p : Bridge_l F Y s t e)
    (sep : ∀ a b, s ≤ a → a ≤ b → b ≤ t → F a → F b → Near_l e (Y b-Y a) → Y a = Y b)
    (u : s ≤ i) (l : i ≤ j) (v : j ≤ t) (a : F i) (b : F j) : Y i = Y j := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases mid : ∃ k, i < k ∧ k < j ∧ F k
    · obtain ⟨k,w,q,c⟩ := mid
      have endstep : ∃ m, i ≤ m ∧ m < j ∧ F m ∧ ∀ x, m < x → x < j → ¬ F x := by
        obtain ⟨m,g,⟨d,y,ok⟩,first⟩ := Arrival.first_l
          (P := fun z => i ≤ j-z ∧ j-z < j ∧ F (j-z)) (n := j-k)
          (by rw [Nat.sub_sub_self (Nat.le_of_lt q)]; exact ⟨by omega,q,c⟩)
        refine ⟨j-m,d,y,ok,fun x lo hi yes => first (j-x) (by omega) ?_⟩
        rw [Nat.sub_sub_self (Nat.le_of_lt hi)]
        exact ⟨by omega,hi,yes⟩
      obtain ⟨m,d,h,t',r⟩ := endstep
      exact (ih m h u d (by omega) a t').trans
        (sep _ _ (by omega) (by omega) v t' b (p _ _ (by omega) (by omega) v r))
    exact sep _ _ u l v a b (p _ _ u l v (fun k x y t => mid ⟨k,x,y,t⟩))

theoremₛ Bridge_l.osc_l (p : Bridge_l F Y s t e) (pos : 0 < e)
    (discrete : ∀ n, s ≤ n → n ≤ t → F n → Three_l z (Y n)) :
    Osc_l Y s t (4*e) := by
  intro i j u l v
  by_cases mid : ∃ n, i ≤ n ∧ n ≤ j ∧ F n
  · obtain ⟨a,b,m,w,g,x,y,r,h⟩ := between_l mid
    have first := p i a u m (by omega) r
    have last := p b j (by omega) g v h
    have small : Near_l (2*e) (Y b-Y a) := by
      by_cases low : Near_l e z
      · have v1 := discrete a (by omega) (by omega) x
        have v2 := discrete b (by omega) (by omega) y
        unfold Three_l Near_l at *
        grind
      have sep : ∀ i j, s ≤ i → i ≤ j → j ≤ t → F i → F j →
          Near_l e (Y j-Y i) → Y i = Y j := by
        intro i j u l v i0 j0 q
        have p1 := discrete i u (by omega) i0
        have p2 := discrete j (by omega) v j0
        unfold Three_l Near_l at *
        grind
      rw [p.same_l sep (by omega : s ≤ a) w (by omega) x y]
      unfold Near_l
      grind
    unfold Near_l at *
    grind
  exact (p i j u l v (fun n d g b => mid ⟨n,by omega,by omega,b⟩)).weaken_l (by grind)

/-- 若两端之间完全没有平坦状态，去掉首末单步后正好是一个忙窗口。 -/
theoremₛ bridge_l (single : ∀ i, s ≤ i → i < t → Near_l e (Y (i+1)-Y i))
    (busy : ∀ i j, s ≤ i → i ≤ j → j ≤ t →
      (∀ n, i ≤ n → n ≤ j → ¬ F n) → Near_l e (Y j-Y i))
    (pos : 0 < e) : Bridge_l F Y s t (3*e) := by
  intro i j u l v no
  by_cases eq : i = j
  · subst j
    unfold Near_l
    grind
  have a := single i u (by omega)
  by_cases e1 : j = i+1
  · subst j
    exact a.weaken_l (by grind)
  have b := single (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at b
  have h := busy (i+1) (j-1) (by omega) (by omega) (by omega)
    (fun n p q => no n (by omega) (by omega))
  unfold Near_l at *
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
