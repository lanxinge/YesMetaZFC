import YesMetaZFC.Model.SetTheory.Supertasks.UrnUniversal

/-! # 只在密度零的时刻修复终态 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ ZeroDensity_l (E : Nat → Prop) : Prop :=
  ∀ p : Nat, ∃ b, ∀ n, b ≤ n → p * tally_l E n ≤ n

defₛ Close_l (s r : Plan) : Prop :=
  ∀ p : Nat, ∃ b, ∀ n, b ≤ n → p * mismatches_l s r n ≤ n

defₛ Squares_l (n : Nat) : Prop := ∃ i, i*i = n

theoremₛ squares_infinite_l : Infinitely_l Squares_l :=
  fun n => ⟨n*n,Nat.le_mul_self n,n,rfl⟩

theoremₛ squares_count_l (n : Nat) : tally_l Squares_l n ≤ n.sqrt+1 := by
  let f (i : Nat) := i*i
  have inj : Function.Injective f := by
    intro i j e
    rcases Nat.lt_trichotomy i j with l | v | l
    · exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self l) e).elim
    · exact v
    · exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self l) e.symm).elim
  have le : tally_l Squares_l n ≤ tally_l (Gone_l f (n.sqrt+1)) n := by
    apply tally_mono_l
    rintro _ v ⟨i,rfl⟩
    exact ⟨i,Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt (Nat.lt_succ_sqrt n)
      (Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.le_of_lt v))),rfl⟩
  have h := gone_count_l (n := n.sqrt+1) (b := n+1) inj
    (fun _ a => Nat.lt_succ_of_le (Nat.le_trans (Nat.mul_self_le_mul_self (Nat.le_of_lt_succ a))
      (Nat.sqrt_le _)))
  exact Nat.le_trans le (Nat.le_trans (tally_bound_l _ (Nat.le_succ _)) (Nat.le_of_eq h))

theoremₛ squares_zero_l : ZeroDensity_l Squares_l := by
  intro p
  let a := p+1
  refine ⟨a*a,fun n l => ?_⟩
  have h : a ≤ n.sqrt := Nat.le_of_not_lt fun v =>
    Nat.not_le_of_lt (Nat.lt_succ_sqrt _) (Nat.le_trans (Nat.mul_self_le_mul_self v) l)
  apply Nat.le_trans (Nat.mul_le_mul_left p (squares_count_l n))
  apply Nat.le_trans _ (Nat.sqrt_le n)
  have t := Nat.mul_le_mul_right n.sqrt h
  unfold a at *
  rw [Nat.add_mul,Nat.one_mul] at t
  rw [Nat.mul_add,Nat.mul_one]
  omega

variable {K : Nat} {S E : Nat → Prop} {s r t : Plan}

theoremₛ Edit_l.close_l (edit : Edit_l r E s) (zero : ZeroDensity_l E) : Close_l s r := by
  intro p
  obtain ⟨b,h⟩ := zero p
  refine ⟨b,fun n l => Nat.le_trans (Nat.mul_le_mul_left p ?_) (h n l)⟩
  exact tally_mono_l fun i _ e => Classical.byContradiction fun no => e (edit i no)

theoremₛ repair_l (legal : Legal_l K r) (survive : ∀ i, S i → Left_l r i) :
    ∃ s, Realizes_l K S s ∧ Close_l s r := by
  obtain ⟨s,e,h,f⟩ := thin_l legal squares_infinite_l survive
  exact ⟨s,⟨h,f⟩,e.close_l squares_zero_l⟩

theoremₛ triangle_l (s r t : Plan) (n : Nat) :
    mismatches_l s t n ≤ mismatches_l r t n + mismatches_l s r n := by
  have e : Edit_l r (fun i => s i ≠ r i) s := fun _ p => Classical.byContradiction p
  exact (e.discrepancy_l (fun i x => x ≠ t i) n).2

theoremₛ Close_l.preserves_l (near : Close_l s r) {L : Plan} {G : Nat → Plan}
    (fit : Imitates_l r L G) : Imitates_l s L G := by
  intro p b
  obtain ⟨k,late⟩ := near (2*p)
  obtain ⟨i,u,v,hit⟩ := fit (2*p) (b+k)
  have c := late _ (Nat.le_trans (Nat.le_add_left _ _) v)
  have l := triangle_l s r (G i) (L i)
  refine ⟨i,by omega,by omega,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ l)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at c hit
  omega

end YesMetaZFC.SetTheory.Supertasks.Urn
