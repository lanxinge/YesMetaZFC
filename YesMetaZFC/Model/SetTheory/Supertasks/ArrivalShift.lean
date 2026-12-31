import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalRelease

/-! # 一份可保留的同号发散子列足以实现任意单侧偏移

把每层的新增项按任意次序放出。层内同号，所以中途的所有和
都夹在两个层边界的和之间。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Attains_l (b : Plan) (a : Nat → M) (T : M) :=
  ∃ f, Permitted_l b f ∧ Limit_l (total_l (a ∘ f)) T

defₛ Available_l (b : Plan) (a : Nat → M) :=
  ∃ D, Reserve_l b D ∧ Positive_l a D ∧ Unlimited_l a D

defₛ UniformSign_l (a : Nat → M) (A : Mask) :=
  ∀ n, (∀ i, New_l A n i → 0 ≤ a i) ∨ (∀ i, New_l A n i → a i ≤ 0)

variable {a : Nat → M} {D : Bits} {A : Mask} {c L : M} {n i m : Nat} {b : Plan}

omit [LT M] [Std.LawfulOrderLT M] [OrderedAdd M] in
theoremₛ sign_l (pos : Positive_l a D) (c : M) :
    UniformSign_l a (Release_l a D c) := by
  intro n
  by_cases d : D n
  · left
    intro i u
    have le := u.1.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with rfl|g
    · exact pos _ d
    exact pos i (Classical.byContradiction fun no => u.2 ⟨g,Or.inl no⟩)
  have same : mass_l a D (n+1) = mass_l a D n := by
    rw [mass_next_l,ite_eq_right d,AddCommMonoid.add_zero]
  have eq i (u : New_l (Release_l a D c) n i) : i = n := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u.1.1) with e|l
    · exact e
    exact (u.2 ⟨l,by rw [← same]; exact u.1.2⟩).elim
  rcases (Std.le_total : 0 ≤ a n ∨ a n ≤ 0) with p|p
  · exact Or.inl (fun i r => (eq i r).symm ▸ p)
  exact Or.inr (fun i r => (eq i r).symm ▸ p)

private theorem bound_pos_l (l : m ≤ n) (h : ∀ j, m ≤ j → j < n → 0 ≤ a j) :
    total_l a m ≤ total_l a n := by
  induction l with
  | refl => exact Std.le_refl _
  | @step j p ih =>
    have e := ih (fun i s v => h i s (Nat.lt_succ_of_lt v))
    have v := h j p (Nat.lt_succ_self _)
    rw [total_l]
    grind

private theorem bound_neg_l (l : m ≤ n) (h : ∀ j, m ≤ j → j < n → a j ≤ 0) :
    total_l a n ≤ total_l a m := by
  have e : total_l (fun j => -a j) m ≤ total_l (fun j => -a j) n :=
    bound_pos_l l (fun j u v => by have := h _ u v; grind)
  rw [total_neg_l,total_neg_l] at e
  grind

theoremₛ Layers_l.attains_l (ready : Layers_l b A) (sign : UniformSign_l a A)
    (lim : Limit_l (fun n => mass_l a (A n) n) L) : Attains_l b a L := by
  obtain ⟨f,u,g⟩ := ready.enumerate_l
  have ends n : total_l (a ∘ f) (count_l A n) = mass_l a (A n) n := by
    have v i (l : i < count_l A n) : f i < n := by
      apply ready.before n
      rw [← g]
      exact ⟨i,l,rfl⟩
    rw [prefix_sum_l a u.1.1 v,g]
  have between n j (l : count_l A n ≤ j) (v : j < count_l A (n+1)) :
      New_l A n (f j) := by
    unfold New_l
    rw [← g,← g]
    exact ⟨⟨j,v,rfl⟩,fun ⟨s,t,e⟩ => Nat.not_lt_of_ge l (u.1.1 e ▸ t)⟩
  refine ⟨f,u,fun ε p => ?_⟩
  obtain ⟨b,h⟩ := lim ε p
  refine ⟨count_l A b,fun m l => ?_⟩
  obtain ⟨n,s,t⟩ := ready.level_l m
  have high : b ≤ n := Nat.le_of_not_lt fun g => Nat.not_lt_of_ge (Nat.le_trans (ready.le_l g) l) t
  have x := h n high
  have y := h (n+1) (Nat.le_succ_of_le high)
  dsimp only at x y
  rw [← ends] at x y
  rcases sign n with pos|neg
  · have u₁ := bound_pos_l (a := a ∘ f) s (fun i r v => pos _ (between _ i r (Nat.lt_trans v t)))
    have u₂ := bound_pos_l (a := a ∘ f) (Nat.le_of_lt t)
      (fun i r v => pos _ (between _ i (Nat.le_trans s r) v))
    grind
  · have u₁ := bound_neg_l (a := a ∘ f) s (fun i r v => neg _ (between _ i r (Nat.lt_trans v t)))
    have u₂ := bound_neg_l (a := a ∘ f) (Nat.le_of_lt t)
      (fun i r v => neg _ (between _ i (Nat.le_trans s r) v))
    grind

theoremₛ Available_l.shift_l (free : Available_l b a)
    (shrink : Shrink_l M) (conv : Limit_l (total_l a) L) (pc : 0 < c) :
    Attains_l b a (L-c) := by
  obtain ⟨D,r,p,u⟩ := free
  exact (layers_l r p u c).attains_l (sign_l p c) (release_limit_l shrink conv p u pc)

theoremₛ Attains_l.neg_l (h : Attains_l b a L) : Attains_l b (fun i => -a i) (-L) := by
  obtain ⟨f,p,g⟩ := h
  exact ⟨f,p,g.neg_l⟩

theoremₛ Available_l.down_l {T : M} (free : Available_l b a)
    (shrink : Shrink_l M) (conv : Limit_l (total_l a) L) (l : T < L) :
    Attains_l b a T := by
  have e : L-(L-T) = T := by grind
  exact e ▸ free.shift_l shrink conv (by grind : 0 < L-T)

theoremₛ up_l {T : M} (free : Available_l b (fun i => -a i))
    (shrink : Shrink_l M) (conv : Limit_l (total_l a) L) (l : L < T) :
    Attains_l b a T := by
  have h := (free.down_l shrink conv.neg_l (by grind : -T < -L)).neg_l
  rwa [show (fun i => - -a i) = a from funext fun i => by grind,
    show - -T = T by grind] at h

end YesMetaZFC.SetTheory.Supertasks.Arrival
