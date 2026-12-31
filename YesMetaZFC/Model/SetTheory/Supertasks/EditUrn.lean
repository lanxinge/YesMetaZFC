import YesMetaZFC.Model.SetTheory.Supertasks.SingleUrn
import YesMetaZFC.Model.SetTheory.Supertasks.WitnessBound

/-! # 在任意无限稀疏时刻改变罐子终态

基准取球次序可以任意指定。保留例外集之外的操作时，要先预留这些
固定操作将要取出的球，再用剩余球回答容量问题。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Edit_l (r : Plan) (E : Nat → Prop) (s : Plan) : Prop :=
  ∀ i, ¬ E i → s i = r i

defₛ Selected_l (r : Plan) (E : Nat → Prop) (n x : Nat) : Prop :=
  ∃ i, i < n ∧ E i ∧ r i = x

defₛ Free_l (r : Plan) (E : Nat → Prop) (x : Nat) : Prop :=
  ∀ i, ¬ E i → r i ≠ x

defₛ Residual_l (r : Plan) (E S : Nat → Prop) (x : Nat) : Prop :=
  Free_l r E x ∧ ¬ S x

defₛ EditCapacity_l (K : Nat) (r : Plan) (E S : Nat → Prop) : Prop :=
  (∀ x, S x → Free_l r E x) ∧
    ∀ n, tally_l E n ≤ tally_l (Residual_l r E S) (K*n)

variable {r s : Plan} {E S : Nat → Prop} {K n b : Nat}

theoremₛ selected_count_l (inj : Function.Injective r) (E : Nat → Prop)
    (bound : ∀ i, i < n → r i < b) :
    tally_l (Selected_l r E n) b = tally_l E n := by
  induction n with
  | zero =>
    have e : Selected_l r E 0 = Gone_l r 0 := by
      exact funext fun x => propext (iff_of_false (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l)
        (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l))
    rw [e]
    exact gone_count_l inj bound
  | succ n ih =>
    have prev := ih (fun i l => bound i (Nat.lt_succ_of_lt l))
    by_cases en : E n
    · have e : Selected_l r E (n+1) = fun x => Selected_l r E n x ∨ x = r n := by
        refine funext fun x => propext ⟨?_,?_⟩
        · rintro ⟨i,l,v,t⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
          · exact Or.inr t.symm
          · exact Or.inl ⟨i,a,v,t⟩
        · rintro (⟨i,l,v,t⟩|rfl)
          · exact ⟨i,Nat.lt_succ_of_lt l,v,t⟩
          · exact ⟨n,Nat.lt_succ_self _,en,rfl⟩
      have new : ¬ Selected_l r E n (r n) := fun ⟨_,l,_,a⟩ => Nat.ne_of_lt l (inj a)
      rw [e,tally_add_l new,prev,tally_l,ite_eq_left (bound _ (Nat.lt_succ_self _)),ite_eq_left en]
    · have e : Selected_l r E (n+1) = Selected_l r E n := by
        refine funext fun x => propext ⟨?_,fun ⟨i,l,v,t⟩ => ⟨i,Nat.lt_succ_of_lt l,v,t⟩⟩
        rintro ⟨i,l,v,t⟩
        have no : i ≠ n := fun e => en (e ▸ v)
        exact ⟨i,by omega,v,t⟩
      rw [e,prev,tally_l,ite_eq_right en,Nat.add_zero]

theoremₛ Legal_l.selected_l (p : Legal_l K r) (E : Nat → Prop) (n : Nat) :
    tally_l (Selected_l r E n) (K*n) = tally_l E n :=
  selected_count_l p.1 E (fun i l => Nat.lt_of_lt_of_le (p.2 i) (Nat.mul_le_mul_left K l))

theoremₛ Edit_l.necessary_l (edit : Edit_l r E s) (legal : Legal_l K s) :
    EditCapacity_l K r E (Left_l s) := by
  constructor
  · exact fun x v i h e => v i ((edit i h).trans e)
  · intro n
    apply Nat.le_trans (Nat.le_of_eq (legal.selected_l E n).symm)
    apply tally_mono_l
    rintro x _ ⟨i,l,p,rfl⟩
    exact ⟨fun j q t => q (legal.1 ((edit j q).trans t) ▸ p),fun miss => miss i rfl⟩

theoremₛ Legal_l.subset_capacity_l (legal : Legal_l K r) (E : Nat → Prop)
    (sub : ∀ i, S i → Left_l r i) : EditCapacity_l K r E S := by
  refine ⟨fun _ h j _ => sub _ h j,fun n => ?_⟩
  apply Nat.le_trans (Nat.le_of_eq (legal.selected_l E n).symm)
  apply tally_mono_l
  rintro x _ ⟨i,_,p,rfl⟩
  exact ⟨fun j q e => q (legal.1 e ▸ p),fun t => sub _ t i rfl⟩

theoremₛ EditCapacity_l.realize_l (legal : Legal_l K r) (many : Infinitely_l E)
    (cap : EditCapacity_l K r E S) : ∃ s, Edit_l r E s ∧ Legal_l K s ∧ Left_l s = S := by
  let Q := Residual_l r E S
  have pick i : ∃ x, x < K*(i+1) ∧
      (¬ E i → x = r i) ∧ (E i → Q x ∧ tally_l Q x = tally_l E i) := by
    by_cases v : E i
    · have l : tally_l E i < tally_l Q (K*(i+1)) :=
        Nat.lt_of_lt_of_le (tally_lt_l v (Nat.lt_succ_self _)) (cap.2 (i+1))
      obtain ⟨x,b,t⟩ := rank_l Q l
      exact ⟨x,b,fun h => (h v).elim,fun _ => t⟩
    · exact ⟨r i,legal.2 i,fun _ => rfl,fun a => (v a).elim⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice pick
  have edit : Edit_l r E f := fun i => (h i).2.1
  have changed i (v : E i) := (h i).2.2 v
  refine ⟨f,edit,⟨?_,fun i => (h i).1⟩,funext fun x => propext ⟨?_,?_⟩⟩
  · intro i j eq
    by_cases a : E i <;> by_cases b : E j
    · exact same_rank_l a b ((changed i a).2.symm.trans
        ((congrArg (tally_l Q) eq).trans (changed j b).2))
    · exact ((changed i a).1.1 j b ((edit j b).symm.trans eq.symm)).elim
    · exact ((changed j b).1.1 i a ((edit i a).symm.trans eq)).elim
    · exact legal.1 ((edit i a).symm.trans (eq.trans (edit j b)))
  · intro left
    apply Classical.byContradiction
    intro out
    have q : Q x := ⟨fun i v e => left i ((edit i v).trans e),out⟩
    obtain ⟨i,a,l⟩ := cofinal_rank_l many (tally_l Q x)
    exact left i (same_rank_l (changed _ a).1 q ((changed _ a).2.trans l))
  · intro hx i eq
    by_cases a : E i
    · exact (changed i a).1.2 (eq ▸ hx)
    · exact cap.1 x hx i a ((edit i a).symm.trans eq)

theoremₛ edit_iff_l (legal : Legal_l K r) (many : Infinitely_l E) (S : Nat → Prop) :
    (∃ s, Edit_l r E s ∧ Legal_l K s ∧ Left_l s = S) ↔ EditCapacity_l K r E S := by
  refine ⟨?_,EditCapacity_l.realize_l legal many⟩
  rintro ⟨s,e,l,rfl⟩
  exact e.necessary_l l

/-- 任意无限例外集足以把任意原终态削减到其任意子集。 -/
theoremₛ thin_l (legal : Legal_l K r) (many : Infinitely_l E) (sub : ∀ i, S i → Left_l r i) :
    ∃ s, Edit_l r E s ∧ Legal_l K s ∧ Left_l s = S :=
  (legal.subset_capacity_l E sub).realize_l legal many

/-- 同时允许测试轮次和球号，甚至可以针对每个 n 重新指定测试。 -/
theoremₛ Edit_l.discrepancy_l (edit : Edit_l r E s) (P : Nat → Nat → Prop) (n : Nat) :
    let a := tally_l (fun i => P i (r i)) n
    let b := tally_l (fun i => P i (s i)) n
    a ≤ b + tally_l E n ∧ b ≤ a + tally_l E n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [tally_l]
    by_cases h : E n
    · rw [ite_eq_left h]
      split <;> split <;> omega
    · simp only [h,ite_false,edit n h]
      omega

theoremₛ newest_l : Legal_l 10 (fun i => 10*i+9) :=
  ⟨fun _ _ h => by dsimp at h; omega,fun _ => by dsimp; omega⟩

/-- 不同终态可以承载所有实数，差异限制在任意预定的无穷多轮。 -/
theoremₛ family_l (many : Infinitely_l E) :
    ∃ f : (Nat → Prop) → Plan,
      (∀ p, Edit_l (fun i => 10*i+9) E (f p) ∧ Legal_l 10 (f p) ∧
        (∀ j, Left_l (f p) j ↔ ∃ i, p i ∧ j = 10*i)) ∧
        Function.Injective (fun p => Left_l (f p)) := by
  have pick (p : Nat → Prop) := thin_l newest_l many (S := fun j => ∃ i, p i ∧ j = 10*i)
    (by rintro _ ⟨i,_,rfl⟩ k; dsimp; omega)
  obtain ⟨f,h⟩ := Classical.axiomOfChoice pick
  refine ⟨f,fun i => ⟨(h i).1,(h i).2.1,fun j => iff_of_eq (congrFun (h i).2.2 j)⟩,?_⟩
  intro a b e
  have get (p : Nat → Prop) i : Left_l (f p) (10*i) ↔ p i := by
    rw [(h p).2.2]
    refine ⟨?_,fun v => ⟨i,v,rfl⟩⟩
    rintro ⟨j,v,k⟩
    exact (show i = j by omega) ▸ v
  exact funext fun i => propext ((get a i).symm.trans ((iff_of_eq (congrFun e _)).trans (get b i)))

end YesMetaZFC.SetTheory.Supertasks.Urn
