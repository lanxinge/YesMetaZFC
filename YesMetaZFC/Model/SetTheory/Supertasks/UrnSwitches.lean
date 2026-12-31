import YesMetaZFC.Model.SetTheory.Supertasks.UrnFreedom

/-! # 把二进制列嵌入固定终态的合法取球历史

只把相邻两次的顺序对换。读取任意候选历史在每对的第一轮是否
按原次序取球，一致位逐一给出模仿误差的下界。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
open Masks Classical

defₛ Turn_l (A Y : Bits) (i : Nat) := EveryOther_l A i ∧ Y (tally_l (EveryOther_l A) i)
noncomputable def swap_l (A Y : Bits) (i : Nat) :=
  if Turn_l A Y i then i+1 else if 0 < i ∧ Turn_l A Y (i-1) then i-1 else i

variable {A Y S : Bits} {r : Plan} {K i : Nat}

theoremₛ on_l (a : EveryOther_l A i) (Y : Bits) :
    swap_l A Y i = if Y (tally_l (EveryOther_l A) i) then i+1 else i := by
  have no : ¬ (0 < i ∧ Turn_l A Y (i-1)) := by
    rintro ⟨l,t⟩
    exact separated_l t.1 (by rwa [Nat.sub_add_cancel l])
  rw [swap_l,ite_eq_right no]
  by_cases y : Y (tally_l (EveryOther_l A) i) <;> simp [Turn_l,a,y]

theoremₛ inverse_l (A Y : Bits) (i : Nat) : swap_l A Y (swap_l A Y i) = i := by
  by_cases t : Turn_l A Y i
  · have u : ¬ Turn_l A Y (i+1) := fun h => separated_l t.1 h.1
    simp [swap_l,t,u]
  by_cases p : 0 < i ∧ Turn_l A Y (i-1)
  · have e : swap_l A Y i = i-1 := by rw [swap_l,ite_eq_right t,ite_eq_left p]
    rw [e,swap_l,ite_eq_left p.2,Nat.sub_add_cancel p.1]
  simp [swap_l,t,p]

theoremₛ switch_l (law : Realizes_l K S r)
    (ready : ∀ j, Open_l K S j → r (j+1) < K*(j+1)) (Y : Bits) :
    Realizes_l K S (r ∘ swap_l (Open_l K S) Y) := by
  let f := swap_l (Open_l K S) Y
  have inv i : f (f i) = i := inverse_l _ _ i
  refine ⟨⟨law.1.1.comp (fun i j e =>
    (inv i).symm.trans ((congrArg f e).trans (inv j))),?_⟩,?_⟩
  · intro i
    simp only [Function.comp_apply,swap_l]
    split
    · next a => exact ready i a.1.1
    split
    · exact Nat.lt_of_lt_of_le (law.1.2 _) (Nat.mul_le_mul_left _ (by omega))
    exact law.1.2 i
  refine Eq.trans ?_ law.2
  refine funext fun x => propext ⟨fun h i e => h (f i) ?_,fun h i => h _⟩
  change r (f (f i)) = x
  rwa [inv]

defₛ read_l (r a y : Plan) : Bits := fun i => y (a i) = r (a i)

theoremₛ read_error_l {a : Plan} (record : ∀ i, EveryOther_l A (a i) ∧
    tally_l (EveryOther_l A) (a i) = i)
    (inj : Function.Injective r) (y : Plan) (Y : Bits) (n : Nat) :
    Gamma.agree_l (read_l r a y) Y (tally_l (EveryOther_l A) n) ≤
      mismatches_l y (r ∘ swap_l A Y) n := by
  let P := EveryOther_l A
  let Q k := read_l r a y k ↔ Y k
  have count := Gamma.Trace.ranked_count_l P Q n
  unfold Gamma.agree_l
  rw [← count]
  apply tally_mono_l
  rintro j _ ⟨p,e⟩ same
  change y j = r (swap_l A Y j) at same
  rw [on_l p Y] at same
  have idx : a (tally_l P j) = j :=
    same_rank_l (record _).1 p (record _).2
  change y (a (tally_l P j)) = r (a (tally_l P j)) ↔ Y (tally_l P j) at e
  rw [idx] at e
  split at same
  · next t => exact Nat.ne_of_lt (Nat.lt_succ_self _) (inj ((e.mpr t).symm.trans same))
  · next t => exact t (e.mp same)

theoremₛ frequent_l (h : ¬ Gamma.Trace.Low_l A) :
    ∃ d b, 0 < d ∧ ∀ n, b ≤ n → n < d*tally_l (EveryOther_l A) n := by
  have miss : ∃ p : Nat, ¬ Often_l (fun n => p*tally_l A n ≤ n) :=
    Classical.byContradiction fun no => h fun p => Classical.byContradiction fun f =>
      no ⟨p,f⟩
  obtain ⟨p,e⟩ := miss
  obtain ⟨b,v⟩ := not_often_l e
  have pos : 0 < p := Nat.zero_lt_of_ne_zero fun z =>
    v b (Nat.le_refl _) (by rw [z,Nat.zero_mul]; exact Nat.zero_le _)
  refine ⟨p*2,b,by omega,fun n l => ?_⟩
  have a := half_l A n
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge (v n l)) (Nat.mul_le_mul_left p (by omega))

/-- 在固定终态下将任意二进制目标编码成一条不随时间变动的可行日程。
解码器对所有候选日程有定义，不预设它们本身合法。 -/
theoremₛ encode_l (cap : Capacity_l K S) (h : ¬ Gamma.Trace.Low_l (Open_l K S)) :
    ∃ (E : Bits → Plan) (D : Plan → Bits),
      (∀ Y, Realizes_l K S (E Y)) ∧
      ∀ y Y, Approx_l y (fun _ => E Y) → Gamma.Zero_l (D y) Y := by
  obtain ⟨r,law,early⟩ := fifo_l cap
  obtain ⟨d,b,p,high⟩ := frequent_l h
  let T := EveryOther_l (Open_l K S)
  have inf : Infinitely_l T := by
    intro j
    have l := high (b+d*j) (Nat.le_add_right _ _)
    have large : j < tally_l T (b+d*j) :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l)
    obtain ⟨i,_,v,u⟩ := rank_l T large
    exact ⟨i,u ▸ Gamma.Trace.rank_le_l T i,v⟩
  obtain ⟨a,record⟩ := Classical.axiomOfChoice (cofinal_rank_l inf)
  refine ⟨fun Y => r ∘ swap_l (Open_l K S) Y,read_l r a,switch_l law early,?_⟩
  intro y Y fit m j
  obtain ⟨n,l,_,e⟩ := fit (d*m) (b+d*j)
  have small := read_error_l record law.1.1 y Y n
  have v := high n (by omega)
  change d*m*mismatches_l y (r ∘ swap_l (Open_l K S) Y) n ≤ n at e
  refine ⟨tally_l T n,Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) l) v)),?_⟩
  rw [Nat.mul_assoc] at e
  exact Nat.le_trans (Nat.mul_le_mul_left m small)
    (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt e v)))

end YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
