import YesMetaZFC.Model.SetTheory.Supertasks.EditUrn

/-! # 保留原终态时还能新增几只永久球

先把所有例外轮原定取走的球称为候选。到第 n 步时，已经到达的候选数
减去已经使用的例外轮数，正是未来尚可借用的余量。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Pool_l (r : Plan) (E : Nat → Prop) (x : Nat) : Prop := ∃ i, E i ∧ r i = x

noncomputable def slack_l (K : Nat) (r : Plan) (E : Nat → Prop) (n : Nat) :=
  tally_l (Pool_l r E) (K*n) - tally_l E n

/-- 完整保留所有原永久球，并且只增加 D 指定的已取过的球。 -/
defₛ CanAdd_l (K : Nat) (r : Plan) (E D : Nat → Prop) : Prop :=
  (∀ x, D x → ¬ Left_l r x) ∧
    ∃ s, Edit_l r E s ∧ Legal_l K s ∧ ∀ x, Left_l s x ↔ Left_l r x ∨ D x

variable {r : Plan} {E D S : Nat → Prop} {K n x : Nat}

theoremₛ Legal_l.capacity_pool_l (h : Legal_l K r) (E : Nat → Prop) (n : Nat) :
    tally_l E n ≤ tally_l (Pool_l r E) (K*n) := by
  refine Nat.le_trans (Nat.le_of_eq (h.selected_l E n).symm) ?_
  exact tally_mono_l fun _ _ ⟨i,_,v,g⟩ => ⟨i,v,g⟩

theoremₛ free_iff_l (h : Function.Injective r) (E : Nat → Prop) (x : Nat) :
    Free_l r E x ↔ Left_l r x ∨ Pool_l r E x := by
  constructor
  · intro a
    by_cases hit : ∃ i, r i = x
    · obtain ⟨i,e⟩ := hit
      exact Or.inr ⟨i,Classical.byContradiction fun no => a i no e,e⟩
    · exact Or.inl (fun i e => hit ⟨i,e⟩)
  · rintro (v|⟨i,t,rfl⟩) j q
    · exact v j
    · exact fun e => q (h e ▸ t)

theoremₛ Pool_l.excludes_l (h : Pool_l r E x) : ¬ Left_l r x := by
  obtain ⟨i,_,e⟩ := h
  exact fun v => v i e

theoremₛ split_count_l {P Q : Nat → Prop} (sub : ∀ t, Q t → P t) (n : Nat) :
    tally_l (fun x => P x ∧ ¬ Q x) n + tally_l Q n = tally_l P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally_l]
    by_cases q : Q n
    · simp only [q,sub n q,not_true_eq_false,true_and,ite_false,ite_true]; omega
    · simp only [q,not_false_eq_true,and_true,ite_false]; omega

theoremₛ residual_count_l (h : Legal_l K r) (sub : ∀ x, D x → Pool_l r E x) (n : Nat) :
    tally_l (Residual_l r E (fun x => Left_l r x ∨ D x)) n + tally_l D n =
      tally_l (Pool_l r E) n := by
  have eq : Residual_l r E (fun x => Left_l r x ∨ D x) = fun x => Pool_l r E x ∧ ¬ D x := by
    funext x
    apply propext
    unfold Residual_l
    rw [free_iff_l h.1]
    exact ⟨fun ⟨p,v⟩ => ⟨p.resolve_left (fun a => v (Or.inl a)),fun t => v (Or.inr t)⟩,
      fun ⟨p,v⟩ => ⟨Or.inr p,fun t => t.elim p.excludes_l v⟩⟩
  rw [eq]
  exact split_count_l sub n

/-- 第 n 步的余量是已经入罐、原定以后才在例外轮取出的球数。 -/
theoremₛ slack_count_l (h : Legal_l K r) (E : Nat → Prop) (n : Nat) :
    slack_l K r E n =
    tally_l (fun x => ∃ i, n ≤ i ∧ E i ∧ r i = x) (K*n) := by
  have eq : (fun x => ∃ i, n ≤ i ∧ E i ∧ r i = x) =
      fun x => Pool_l r E x ∧ ¬ Selected_l r E n x := by
    refine funext fun x => propext ⟨?_,?_⟩
    · rintro ⟨i,a,b,rfl⟩
      exact ⟨⟨i,b,rfl⟩,fun ⟨j,l,_,e⟩ => Nat.not_lt_of_ge a (h.1 e ▸ l)⟩
    · rintro ⟨⟨i,b,e⟩,miss⟩
      exact ⟨i,Nat.le_of_not_lt (fun l => miss ⟨i,l,b,e⟩),b,e⟩
  have sub : ∀ x, Selected_l r E n x → Pool_l r E x := fun _ ⟨i,_,v,e⟩ => ⟨i,v,e⟩
  have total := split_count_l sub (K*n)
  rw [h.selected_l] at total
  rw [slack_l,eq]
  omega

theoremₛ CanAdd_l.bound_l (legal : Legal_l K r) (p : CanAdd_l K r E D) :
    (∀ x, D x → Pool_l r E x) ∧ ∀ n, tally_l D (K*n) ≤ slack_l K r E n := by
  obtain ⟨fresh,s,edit,law,ans⟩ := p
  have eq : Left_l s = fun x => Left_l r x ∨ D x := funext fun x => propext (ans x)
  have cap := edit.necessary_l law
  rw [eq] at cap
  have sub : ∀ x, D x → Pool_l r E x := fun x v =>
    ((free_iff_l legal.1 _ _).mp (cap.1 _ (Or.inr v))).resolve_left (fresh _ v)
  refine ⟨sub,fun n => ?_⟩
  have t := residual_count_l legal sub (K*n)
  have a := cap.2 n
  unfold slack_l
  omega

theoremₛ can_add_iff_l (legal : Legal_l K r) (many : Infinitely_l E) (D : Nat → Prop) :
    CanAdd_l K r E D ↔
      (∀ x, D x → Pool_l r E x) ∧ ∀ n, tally_l D (K*n) ≤ slack_l K r E n := by
  constructor
  · exact CanAdd_l.bound_l legal
  · rintro ⟨sub,room⟩
    have cap : EditCapacity_l K r E (fun x => Left_l r x ∨ D x) := by
      refine ⟨fun x v => (free_iff_l legal.1 _ _).mpr (v.imp_right (sub x)),fun n => ?_⟩
      have t := residual_count_l legal sub (K*n)
      have a := legal.capacity_pool_l E n
      have b := room n
      unfold slack_l at b
      omega
    obtain ⟨s,e,h,v⟩ := cap.realize_l legal many
    exact ⟨fun x t => (sub x t).excludes_l,s,e,h,fun x => iff_of_eq (congrFun v x)⟩

theoremₛ pool_unbounded_l (legal : Legal_l K r) (many : Infinitely_l E) :
    Infinitely_l (Pool_l r E) := by
  intro m
  obtain ⟨i,ei,rank⟩ := cofinal_rank_l many (m+1)
  have full := legal.capacity_pool_l E i
  obtain ⟨x,_,hit,t⟩ := rank_l (Pool_l r E) (k := m) (n := K*i) (by omega)
  have a := tally_compl_l (Pool_l r E) x
  exact ⟨x,by omega,hit⟩

theoremₛ legal_positive_l (legal : Legal_l K r) : 0 < K := by
  have t := legal.2 0
  rw [Nat.mul_one] at t
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) t

private theorem cut_count_l (Q : Nat → Prop) (k n : Nat) :
    tally_l (fun i => i < k ∧ Q i) n = tally_l Q (min n k) := by
  induction n with
  | zero => simp [tally_l]
  | succ n ih =>
    by_cases v : n < k
    · rw [Nat.min_eq_left v,tally_l,tally_l,ih,Nat.min_eq_left (Nat.le_of_lt v),and_iff_right v]
    · rw [Nat.min_eq_right (by omega),tally_l,ih,Nat.min_eq_right (by omega)]
      simp [v]

defₛ AtLeast_l (m : Nat) (K : Nat) (r : Plan) (E : Nat → Prop) : Prop :=
  ∃ D, CanAdd_l K r E D ∧ ∃ y, m ≤ tally_l D y

/-- 精确容量。保留原永久球并新增 m 只可行，恰好当余量最终不低于 m。 -/
theoremₛ at_least_iff_l (legal : Legal_l K r) (many : Infinitely_l E) (m : Nat) :
    AtLeast_l m K r E ↔ ∃ b, ∀ n, b ≤ n → m ≤ slack_l K r E n := by
  constructor
  · rintro ⟨D,ok,y,ge⟩
    have bd := ((can_add_iff_l legal many D).mp ok).2
    refine ⟨y,fun n yn => Nat.le_trans ge (Nat.le_trans (tally_bound_l D ?_) (bd n))⟩
    exact Nat.le_trans yn (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (legal_positive_l legal))
  · rintro ⟨b,h⟩
    let Q i := K*b ≤ i ∧ Pool_l r E i
    have plenty : Infinitely_l Q := by
      intro i
      obtain ⟨y,l,p⟩ := pool_unbounded_l legal many (i+K*b)
      exact ⟨y,by omega,by omega,p⟩
    obtain ⟨y,_,count⟩ := cofinal_rank_l plenty m
    let D i := i < y ∧ Q i
    refine ⟨D,(can_add_iff_l legal many D).mpr ⟨fun _ p => p.2.2,?_⟩,y,?_⟩
    · intro n
      by_cases l : b ≤ n
      · unfold D
        rw [cut_count_l]
        exact Nat.le_trans (tally_bound_l Q (Nat.min_le_right _ _)) (count ▸ h n l)
      · have bound := Nat.mul_le_mul_left K (Nat.le_of_not_ge l)
        have none : ∀ i, i < K*n → D i → False :=
          fun i v p => Nat.not_le_of_lt (Nat.lt_of_lt_of_le v bound) p.2.1
        have no := tally_mono_l (P := D) (Q := fun _ => False) none
        have empty j : tally_l (fun _ => False) j = 0 := by
          induction j with
          | zero => rfl
          | succ i ih => simp [tally_l,ih]
        rw [empty] at no
        exact Nat.le_trans no (Nat.zero_le _)
    · unfold D
      rw [cut_count_l,Nat.min_self,count]
      exact Nat.le_refl _

/-- 逐个有限新增数可达，已经能同时新增无限集合。得到的同一份
无限候选名单的任意子集也可精确指定为新增部分。 -/
theoremₛ infinite_add_l (legal : Legal_l K r) (many : Infinitely_l E) :
    (∀ m, AtLeast_l m K r E) ↔
      ∃ D, Infinitely_l D ∧ ∀ S, (∀ x, S x → D x) → CanAdd_l K r E S := by
  constructor
  · intro all
    obtain ⟨b,t⟩ := Classical.axiomOfChoice fun m => (at_least_iff_l legal many m).mp (all m)
    obtain ⟨next,good⟩ := Classical.axiomOfChoice (pool_unbounded_l legal many)
    let f : Nat → Nat := Nat.rec (next (K*b 1))
      fun i v => next (v+1+K*b (i+2))
    have ok i : K*b (i+1) ≤ f i ∧ Pool_l r E (f i) := by
      cases i with
      | zero => exact good _
      | succ i =>
        exact ⟨Nat.le_trans (Nat.le_add_left _ _) (good _).1,(good _).2⟩
    have step i : f i < f (i+1) :=
      Nat.le_trans (Nat.le_add_right (f i+1) _) (good _).1
    have rise i j (l : i < j) : f i < f j := by
      induction j with
      | zero => exact (Nat.not_lt_zero _ l).elim
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
        · exact step _
        · exact Nat.lt_trans (ih a) (step _)
    have inj : Function.Injective f := by
      intro i j eq
      rcases Nat.lt_trichotomy i j with l | a | l
      · exact (Nat.ne_of_lt (rise _ _ l) eq).elim
      · exact a
      · exact (Nat.ne_of_lt (rise _ _ l) eq.symm).elim
    let D x := ∃ i, f i = x
    refine ⟨D,?_,?_⟩
    · intro n
      refine ⟨f n,?_,n,rfl⟩
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.lt_of_le_of_lt ih (step n)
    · intro S sub
      apply (can_add_iff_l legal many S).mpr
      constructor
      · intro x v
        obtain ⟨i,rfl⟩ := sub _ v
        exact (ok i).2
      · intro n
        let m := slack_l K r E n
        have limit i (l : f i < K*n) : i < m := by
          have a : b (i+1) ≤ n := Nat.le_of_not_lt fun s =>
            Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left K (Nat.le_of_lt s)) (ok i).1) l
          exact t (i+1) n a
        have small : tally_l S (K*n) ≤ tally_l (Gone_l f m) (K*n) := by
          apply tally_mono_l
          intro x l v
          obtain ⟨i,rfl⟩ := sub _ v
          exact ⟨i,limit i l,rfl⟩
        have size := gone_count_l (n := m) (b := K*n + f m+1) inj
          (fun i v => Nat.lt_of_lt_of_le (rise i m v) (by omega))
        exact Nat.le_trans small (Nat.le_trans (tally_bound_l _ (by omega : K*n ≤ K*n+f m+1))
          (Nat.le_of_eq size))
  · rintro ⟨D,unbounded,free⟩ m
    obtain ⟨x,_,eq⟩ := cofinal_rank_l unbounded m
    exact ⟨D,free D (fun _ v => v),x,Nat.le_of_eq eq.symm⟩

end YesMetaZFC.SetTheory.Supertasks.Urn
