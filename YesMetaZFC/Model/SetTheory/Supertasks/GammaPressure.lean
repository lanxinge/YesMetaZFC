import YesMetaZFC.Model.SetTheory.Supertasks.GammaWindow

/-! # 修改权限的零一分界

只要 E 允许改变任何一次下密度零判定，就能在同一原序列上
任意设定所有参照方向，且每个前缀只用 E 中任意小的固定正比例。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Energy Classical

defₛ Low_l (E : Bits) := ∀ r : Nat, Often_l (fun n => r*tally_l E n ≤ n)
defₛ High_l (E : Bits) := Low_l (fun i => ¬ E i)
defₛ ThickAt_l (E : Bits) (p n : Nat) := n ≤ p*tally_l E n
defₛ Rich_l (E : Bits) := ∃ p, High_l (ThickAt_l E p)
defₛ Changes_l (E : Bits) :=
  ∃ X Z Y, Edits_l E X Z ∧ Zero_l X Y ∧ ¬ Zero_l Z Y
defₛ Universal_l (E : Bits) :=
  ∃ X, (∀ i, support_l X i) ∧
    ∀ (B : Bits) (p : Nat), 16 ≤ p → Edits_l E X (edit_l E X B p) ∧
      (∀ n, p*tally_l (fun i => ¬ (edit_l E X B p i ↔ X i)) n ≤ tally_l E n) ∧
      support_l (edit_l E X B p) = B

variable {E X Z Y : Bits} {p : Nat}

theoremₛ Changes_l.rich_l (h : Changes_l E) : Rich_l E := by
  obtain ⟨X,Z,Y,h,g,no⟩ := h
  have bad : ∃ p : Nat, ¬ Often_l (fun n => p*agree_l Z Y n ≤ n) :=
    Classical.byContradiction fun v => no (fun p => Classical.byContradiction fun u => v ⟨p,u⟩)
  obtain ⟨p,t⟩ := bad
  obtain ⟨b,l⟩ := not_often_l t
  refine ⟨2*p,fun r a => ?_⟩
  obtain ⟨n,u,w⟩ := g (2*r*(2*p)) (a+2*r*b)
  have upper : tally_l (fun i => ¬ ThickAt_l E (2*p) i) n ≤ b+2*p*agree_l X Y n := by
    apply short_l
    intro i j v small
    have compare : agree_l Z Y i ≤ agree_l X Y i + tally_l E i := by
      apply tally_cover_l
      intro k s
      by_cases e : E k
      · exact Or.inr e
      exact Or.inl ((h k e).symm.trans s)
    have q := Nat.le_trans (Nat.mul_le_mul_left _ compare)
      (Nat.mul_le_mul_left p (Nat.add_le_add_right
        (show agree_l X Y i ≤ agree_l X Y n from tally_bound_l _ (Nat.le_of_lt v)) _))
    have too := l i (by omega)
    rw [Nat.mul_add] at q
    unfold ThickAt_l at small
    rw [Nat.mul_assoc] at small j
    omega
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left r upper) ?_⟩
  change 2*r*(2*p)*agree_l X Y n ≤ n at w
  rw [Nat.mul_assoc,Nat.mul_assoc 2 r] at w
  rw [Nat.mul_assoc 2 r] at u
  rw [Nat.mul_add]
  omega

theoremₛ high_possible_l (high : High_l E) (X : Bits) (j : Nat) : Possible_l E X j := by
  intro r a
  obtain ⟨n,l,v⟩ := high r a
  exact ⟨n,l,Nat.le_trans (Nat.mul_le_mul_left r (tally_mono_l (fun _ _ e => e.1))) v⟩

theoremₛ high_all_l (high : High_l E) (X : Bits) :
    ∃ Z, Edits_l E X Z ∧ ∀ i, support_l Z i := by
  obtain ⟨Z,g,h⟩ := max_l E X
  exact ⟨Z,g,fun i => by rw [h]; exact high_possible_l high X i⟩

theoremₛ thick_count_l (E : Bits) (p n : Nat) :
    tally_l (ThickAt_l E p) n ≤ p*tally_l E n+1 := by
  apply short_l
  intro i e v u
  exact Nat.not_lt_of_ge (Nat.le_trans u
    (Nat.mul_le_mul_left _ (tally_bound_l E (Nat.le_of_lt v)))) e

/-- 背景 W 与 X 只在高密度时刻不同，E 上无法消除的方向必已在 W 出现。 -/
theoremₛ forced_l {W : Bits} (same : Edits_l (ThickAt_l E p) W X)
    {i : Nat} (u : Locked_l E X i) : support_l W i := by
  intro r a
  obtain ⟨n,l,t⟩ := u (2*r*(p+1)) (a+2*r)
  have c : agree_l W (positive_l i) n ≤
      tally_l (fixed_l E X i) n + tally_l E n + tally_l (ThickAt_l E p) n := by
    have y : agree_l W (positive_l i) n ≤
        agree_l X (positive_l i) n + tally_l (ThickAt_l E p) n := by
      apply tally_cover_l
      intro j v
      by_cases e : ThickAt_l E p j
      · exact Or.inr e
      exact Or.inl ((same j e).trans v)
    apply Nat.le_trans y
    apply Nat.add_le_add_right
    apply tally_cover_l
    intro j v
    by_cases e : E j
    · exact Or.inr e
    exact Or.inl ⟨e,v⟩
  let z := tally_l (fixed_l E X i) n + tally_l E n
  have v := thick_count_l E p n
  have d := Nat.mul_le_mul_left p (Nat.le_add_left (tally_l E n) (tally_l (fixed_l E X i) n))
  have g : agree_l W (positive_l i) n ≤ (p+1)*z+1 := by
    rw [Nat.succ_mul]; unfold z; omega
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left _ g) ?_⟩
  change 2*r*(p+1)*z ≤ n at t
  rw [Nat.mul_assoc,Nat.mul_assoc 2 r] at t
  rw [Nat.mul_add,Nat.mul_one]
  omega

theoremₛ Rich_l.universal_l (h : Rich_l E) : Universal_l E := by
  obtain ⟨p,thick⟩ := h
  let W := modify_l (fun _ => False) (fun _ => False) 16
  have none i : ¬ support_l W i :=
    fun u => ((intersection_l _ _ (Nat.le_refl 16) i).mp u).1
  obtain ⟨X,same,all⟩ := high_all_l thick W
  refine ⟨X,all,fun B d large => ⟨edits_l _ _ _ _,budget_l _ _ _ (by omega),?_⟩⟩
  funext i
  have no : ¬ Locked_l E X i := fun u => none _ (forced_l same u)
  exact propext ((filter_l E X B large i).trans
    ⟨fun v => v.elim (fun a => (no a).elim) And.left,fun b => Or.inr ⟨b,all i⟩⟩)

theoremₛ Universal_l.changes_l (h : Universal_l E) : Changes_l E := by
  obtain ⟨X,all,v⟩ := h
  obtain ⟨u,_,e⟩ := v (fun _ => False) 16 (Nat.le_refl _)
  exact ⟨X,_,positive_l 0,u,all 0,fun a => (iff_of_eq (congrFun e 0)).mp a⟩

theoremₛ changes_iff_l (E : Bits) : Changes_l E ↔ Rich_l E :=
  ⟨Changes_l.rich_l,fun r => r.universal_l.changes_l⟩

theoremₛ dichotomy_l (E : Bits) : Changes_l E ↔ Universal_l E :=
  ⟨fun h => h.rich_l.universal_l,Universal_l.changes_l⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
