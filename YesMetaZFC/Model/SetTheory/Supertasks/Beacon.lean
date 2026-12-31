import YesMetaZFC.Model.SetTheory.Supertasks.TaskClassification

/-! # 期限三分中的中间层确实出现

首位决定信号的效力。首位为 0 时，后续至多一次的信号只管比自己早的任务。
首位为 1 时，信号可确认全部任务。把首位本身也算作信号就得到有界版本。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Beacon
open Classical

defₛ Legal_l (x : Plan) : Prop :=
  Yablo.Bit_l x ∧ ∀ i j, 0 < i → 0 < j → x i = 1 → x j = 1 → i = j

defₛ Done_l (early : Bool) (i n : Nat) (x : Plan) : Prop :=
  (early = true ∧ 0 < n ∧ x 0 = 1) ∨
  ∃ j, 0 < j ∧ j < n ∧ x j = 1 ∧ (x 0 = 1 ∨ i < j)

theoremₛ closed_l : Closed_l Legal_l := by
  intro x all
  constructor
  · intro i
    obtain ⟨u,p,a⟩ := all (i+1)
    exact a _ (Nat.lt_succ_self _) ▸ p.1 i
  · intro i j a b u v
    obtain ⟨y,h,e⟩ := all (i+j+1)
    exact h.2 _ _ a b ((e i (by omega)).trans u) ((e j (by omega)).trans v)

theoremₛ local_l (early : Bool) (i n : Nat) (x y : Plan) (e : Agree_l n x y) :
    Done_l early i n x → Done_l early i n y := by
  rintro (⟨v,l,p⟩|⟨j,a,b,t,h⟩)
  · exact Or.inl ⟨v,l,(e _ l).symm.trans p⟩
  · exact Or.inr ⟨j,a,b,(e _ b).symm.trans t,h.imp_left
      (fun s => (e _ (Nat.lt_trans a b)).symm.trans s)⟩

def task_l (early : Bool) : Task where
  legal := Legal_l
  width _ := 2
  closed := closed_l
  bound _ h := h.1
  done := Done_l early
  initial _ _ _ _ e := ⟨local_l _ _ _ _ _ e,local_l _ _ _ _ _ e.symm_l⟩
  persist := by
    rintro _ _ _ _ l (⟨h,s,v⟩|⟨j,a,b,d⟩)
    · exact Or.inl ⟨h,Nat.lt_of_lt_of_le s l,v⟩
    · exact Or.inr ⟨j,a,Nat.lt_of_lt_of_le b l,d⟩

def plan_l (a k i : Nat) : Nat := if i = 0 then a else if i = k then 1 else 0

theoremₛ legal_l {a : Nat} (v : a < 2) (k : Nat) : Legal_l (plan_l a k) := by
  constructor
  · intro i
    unfold plan_l
    split <;> try split
    all_goals omega
  · intro i j ip jp x y
    simp only [plan_l,Nat.ne_of_gt ip,Nat.ne_of_gt jp,ite_false] at x y
    split at x <;> split at y <;> omega

theoremₛ winning_l (early : Bool) (x : Plan) :
    (task_l early).Win_l x ↔ Legal_l x ∧ x 0 = 1 ∧
      (early = true ∨ ∃ j, 0 < j ∧ x j = 1) := by
  constructor
  · rintro ⟨legal,h⟩
    obtain ⟨n,v⟩ := h 0
    rcases v with ⟨p,_,q⟩|⟨j,l,_,t,_⟩
    · exact ⟨legal,q,Or.inl p⟩
    obtain ⟨m,e⟩ := h j
    refine ⟨legal,?_,Or.inr ⟨j,l,t⟩⟩
    rcases e with ⟨_,_,v⟩|⟨s,a,_,u,b⟩
    · exact v
    · exact b.resolve_right (fun gt => Nat.ne_of_lt gt (legal.2 _ _ l a t u))
  · rintro ⟨legal,q,h|⟨j,l,t⟩⟩
    · exact ⟨legal,fun _ => ⟨1,Or.inl ⟨h,Nat.zero_lt_succ _,q⟩⟩⟩
    · exact ⟨legal,fun _ => ⟨j+1,Or.inr ⟨j,l,Nat.lt_succ_self _,t,Or.inl q⟩⟩⟩

theoremₛ example_l (e : Bool) (k : Nat) : (task_l e).Win_l (plan_l 1 (k+1)) := by
  refine (winning_l _ _).mpr ⟨legal_l (by decide) _,rfl,Or.inr ⟨k+1,Nat.zero_lt_succ _,?_⟩⟩
  simp [plan_l]

theoremₛ gap_l (e : Bool) : (task_l e).Gap_l := by
  let S (x : Plan) := Legal_l x ∧ x 0 = 0
  refine ⟨S,?_,?_,?_⟩
  · intro x all
    obtain ⟨y,p,q⟩ := all 1
    exact ⟨closed_l x (fun n => (all n).imp fun _ t => ⟨t.1.1,t.2⟩),
      (q 0 (Nat.zero_lt_succ _)).symm.trans p.2⟩
  · exact fun x h => ⟨h.1,fun p => Nat.zero_ne_one (h.2.symm.trans ((winning_l _ _).mp p).2.1)⟩
  · intro n
    refine ⟨plan_l 0 (n+1),⟨legal_l (by decide) _,rfl⟩,fun i l =>
      ⟨n+2,Or.inr ⟨n+1,Nat.zero_lt_succ _,Nat.lt_succ_self _,?_,Or.inr (by omega)⟩⟩⟩
    simp [plan_l]

theoremₛ bounded_l : (task_l true).Bounded_l (task_l true).Win_l := by
  refine ⟨fun _ => 1,fun x win => ⟨win.1,?_⟩⟩
  exact fun _ => Or.inl ⟨rfl,Nat.zero_lt_succ _,((winning_l _ _).mp win).2.1⟩

theoremₛ covered_l : (task_l false).Covered_l (task_l false).Win_l := by
  refine ⟨fun n _ => n+1,fun x win => ?_⟩
  obtain ⟨h,t,a|⟨j,l,v⟩⟩ := (winning_l _ _).mp win
  · cases a
  · exact ⟨j,h,fun _ => Or.inr ⟨j,l,Nat.lt_succ_self _,v,Or.inl t⟩⟩

theoremₛ unbounded_l : ¬ (task_l false).Bounded_l (task_l false).Win_l := by
  rintro ⟨b,p⟩
  have t := (p _ (example_l false (b 0))).2 0
  rcases t with ⟨h,_⟩|⟨j,l,a,v,_⟩
  · cases h
  · simp [plan_l,Nat.ne_of_gt l,show j ≠ b 0+1 by omega] at v

theoremₛ sharp_l (P : Plan → Prop) :
    ((task_l true).Represents_l P ↔ Closed_l P) ∧
    ((task_l false).Represents_l P ↔ FSigma_l P) :=
  ⟨Task.closed_level_l (gap_l _) ⟨_,example_l true 0⟩ bounded_l P,
    Task.fsigma_level_l (gap_l _) unbounded_l covered_l P⟩

end YesMetaZFC.SetTheory.Supertasks.Beacon
