import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # 汤姆孙灯的两种端点问题

二值状态在终点有离散极限，当且仅当某处以后一直不变。
给定逐前缀闭的规则，存在稳定轨迹的问题恰好遍历 Fσ 集。
-/
namespace YesMetaZFC.SetTheory.Supertasks
open Classical

defₛ FSigma_l (P : Plan → Prop) : Prop :=
  ∃ C : Nat → Plan → Prop, (∀ i, Closed_l (C i)) ∧ ∀ x, P x ↔ ∃ i, C i x

namespace Lamp

structure Display_l (A : Plan → Plan → Prop) : Prop where
  closed : ClosedPair_l A
  binary : ∀ x y, A x y → Yablo.Bit_l y
  live : ∀ x, ∃ y, A x y

defₛ Still_l (y : Plan) (k : Nat) : Prop := ∀ n, k ≤ n → y n = y k
defₛ Stable_l (y : Plan) : Prop := ∃ k, Still_l y k

defₛ HasLimit_l (A : Plan → Plan → Prop) (x : Plan) : Prop :=
  ∃ y, A x y ∧ Stable_l y

defₛ Oscillates_l (A : Plan → Plan → Prop) (x : Plan) : Prop :=
  ∃ y, A x y ∧ ¬ Stable_l y

def alt_l (i : Nat) := i % 2

theoremₛ thomson_l : ¬ Stable_l alt_l := by
  rintro ⟨k,h⟩
  have e := h (k+1) (Nat.le_succ _)
  unfold alt_l at e
  omega

theoremₛ no_choice_l (a : Nat) : ¬ ∃ k, ∀ n, k ≤ n → alt_l n = a := by
  rintro ⟨k,p⟩
  exact thomson_l ⟨k,fun n l => (p n l).trans (p k (Nat.le_refl _)).symm⟩

variable {A : Plan → Plan → Prop}

theoremₛ Display_l.fsigma_l (s : Display_l A) : FSigma_l (HasLimit_l A) := by
  let C (k : Nat) x := ∃ y, A x y ∧ Still_l y k
  refine ⟨C,?_,fun x => ⟨fun ⟨y,a,n,v⟩ => ⟨n,y,a,v⟩,fun ⟨n,y,a,v⟩ => ⟨y,a,n,v⟩⟩⟩
  intro k x all
  obtain ⟨u,v⟩ := Classical.axiomOfChoice all
  obtain ⟨f,p⟩ := Classical.axiomOfChoice fun n => (v n).1
  obtain ⟨y,_,hit⟩ := Yablo.bits_compact_l f fun n => s.binary _ _ (p n).1
  refine ⟨y,s.closed _ _ ?_,?_⟩
  · intro m
    obtain ⟨n,l,h⟩ := hit m m
    exact ⟨u n,f n,(p n).1,(v n).2.weaken_l l,h⟩
  · intro j l
    obtain ⟨n,_,h⟩ := hit (j+1) 0
    exact (h _ (Nat.lt_succ_self j)).symm.trans (((p n).2 j l).trans
      (h _ (Nat.lt_succ_of_le l)))

def stop_l (k : Nat) (i : Nat) : Nat := if i < k then alt_l i else 0
defₛ stops_l (C : Nat → Plan → Prop) (x y : Plan) : Prop :=
  y = alt_l ∨ ∃ k, C k x ∧ y = stop_l k

theoremₛ stop_stable_l (k : Nat) : Stable_l (stop_l k) :=
  ⟨k,fun i l => by simp only [stop_l,Nat.not_lt_of_ge l,Nat.lt_irrefl,ite_false]⟩

theoremₛ stop_display_l {C : Nat → Plan → Prop} (closed : ∀ k, Closed_l (C k)) :
    Display_l (stops_l C) := by
  refine ⟨?_,?_,fun x => ⟨alt_l,Or.inl rfl⟩⟩
  · exact closed_layers_l (z := alt_l) (g := stop_l)
      (fun n i l => ite_eq_left l) closed
  · rintro x y (rfl|⟨k,_,rfl⟩) i
    · exact Nat.mod_lt _ (by decide)
    · unfold stop_l alt_l
      split <;> omega

theoremₛ stable_iff_fsigma_l (P : Plan → Prop) :
    (∃ A, Display_l A ∧ ∀ x, HasLimit_l A x ↔ P x) ↔ FSigma_l P := by
  constructor
  · rintro ⟨A,s,e⟩
    exact (show HasLimit_l A = P from funext fun i => propext (e i)) ▸ s.fsigma_l
  · rintro ⟨C,z,law⟩
    refine ⟨_,stop_display_l z,fun x => Iff.trans ?_ (law x).symm⟩
    constructor
    · rintro ⟨_,rfl|⟨k,p,rfl⟩,lim⟩
      · exact (thomson_l lim).elim
      · exact ⟨k,p⟩
    · rintro ⟨k,p⟩
      exact ⟨_,Or.inr ⟨k,p,rfl⟩,stop_stable_l k⟩

end Lamp
end YesMetaZFC.SetTheory.Supertasks
