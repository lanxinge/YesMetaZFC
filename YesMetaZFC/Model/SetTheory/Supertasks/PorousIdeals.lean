import YesMetaZFC.Model.SetTheory.Supertasks.PorousFusion

/-! # P 理想、稠密理想与统一大小上界

ω-hitting 恰好对应每张表中所有行共用一个有限上界时的命中性质。
若 H 是 P 理想，稠密性已经足以处理不统一的各行上界。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

defₛ UnionClosed_l (H : Family) := ∀ X Y, H X → H Y → H (Plus_l X Y)
defₛ Tall_l (H : Family) := ∀ D, Often_l D → ∃ X, H X ∧ Often_l (fun n => D n ∧ X n)
defₛ OmegaHit_l (H : Family) :=
  ∀ D : Mask, ∃ X, H X ∧ ∀ i, Often_l (D i) → Often_l (fun n => D i n ∧ X n)
defₛ P_l (H : Family) :=
  ∀ A : Mask, (∀ i, H (A i)) → ∃ X, H X ∧ ∀ i, ∃ b, ∀ n, b ≤ n → A i n → X n
defₛ UpTo_l (H : Family) (k : Nat) :=
  ∀ R : Nat → Mask, (∀ i, Moving_l (R i)) →
    ∃ X, H X ∧ ∀ i, Often_l (fun n => Head_l (R i n) X k)

variable {H : Family} {R : Mask} {X Y : Bits}

defₛ frontier_l (R : Mask) (X : Bits) (k : Nat) : Bits := fun i =>
  ∃ n, Head_l (R n) X k ∧ R n i ∧ tally_l (R n) i = k

theoremₛ next_rank_l (h : Moving_l R) {k : Nat}
    (p : Often_l (fun n => Head_l (R n) X k))
    (u : Often_l (frontier_l R X k) → Often_l (fun i => frontier_l R X k i ∧ Y i)) :
    Often_l (fun n => Head_l (R n) (Plus_l X Y) (k+1)) := by
  obtain ⟨_,g⟩ := h
  intro b
  by_cases many : Often_l (frontier_l R X k)
  · obtain ⟨e,v⟩ := Classical.axiomOfChoice fun i => (g i).1.finite_l
    obtain ⟨m,high⟩ := finite_bound_l e b
    obtain ⟨i,l,⟨n,a,t,s⟩,yes⟩ := u many m
    have big : b ≤ n := Nat.le_of_not_lt fun bad =>
      Nat.not_lt_of_ge l (Nat.lt_trans (v n i t) (high n bad))
    refine ⟨n,big,fun j r z => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with eq|sm
    · exact Or.inr ((same_rank_l t r (s.trans eq.symm)) ▸ yes)
    · exact Or.inl (a j r sm)
  obtain ⟨m,l⟩ := not_often_l many
  obtain ⟨n,s,x⟩ := p (b+m)
  refine ⟨n,by omega,fun j r z => Or.inl (x j r ?_)⟩
  have q := (g n).2 j r
  exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) (fun e =>
    l j (by omega) ⟨n,x,r,e⟩)

theoremₛ OmegaHit_l.up_to_l (h : OmegaHit_l H) (plus : UnionClosed_l H) (k : Nat) :
    UpTo_l H k := by
  induction k with
  | zero =>
    intro _ _
    obtain ⟨X,u,_⟩ := h (fun _ _ => False)
    exact ⟨X,u,fun _ n => ⟨n,Nat.le_refl _,fun _ _ t => (Nat.not_lt_zero _ t).elim⟩⟩
  | succ k ih =>
    intro A a
    obtain ⟨X,x,p⟩ := ih A a
    obtain ⟨Y,y,v⟩ := h (fun i => frontier_l (A i) X k)
    exact ⟨_,plus X Y x y,fun i => next_rank_l (a i) (p i) (v i)⟩

theoremₛ singleton_row_l (f : Plan) (l : ∀ n, n ≤ f n) :
    Moving_l (fun n i => i = f n) := by
  refine ⟨1,fun n => ⟨fun m => ?_,fun i e => e.symm ▸ l n⟩⟩
  have v := Energy.sum_single_l (f n) m
  rw [Energy.sum_bit_l] at v
  change tally_l (fun i => i = f n) m ≤ 1
  omega

theoremₛ UpTo_l.omega_hit_l (h : UpTo_l H 1) : OmegaHit_l H := by
  intro D
  have pick i n : ∃ m, n ≤ m ∧ (Often_l (D i) → D i m) := by
    by_cases y : Often_l (D i)
    · exact (y n).imp fun _ q => ⟨q.1,fun _ => q.2⟩
    exact ⟨n,Nat.le_refl _,fun v => (y v).elim⟩
  obtain ⟨f,g⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (pick i)
  obtain ⟨X,x,r⟩ := h _ (fun i => singleton_row_l (f i) (fun n => (g i n).1))
  refine ⟨X,x,fun i v b => ?_⟩
  obtain ⟨n,l,t⟩ := r i b
  refine ⟨_,Nat.le_trans l (g i n).1,(g i n).2 v,t _ rfl ?_⟩
  have q := Gamma.short_l (P := fun j => j = f i n) (m := 0) (n := f i n)
    (fun _ _ a => Nat.ne_of_lt a)
  exact Nat.lt_succ_of_le q

theoremₛ Hits_l.up_to_l (h : Hits_l H) (k : Nat) : UpTo_l H k := by
  intro R u
  obtain ⟨X,x,v⟩ := h R u
  exact ⟨X,x,fun i => (v i).mono_l (fun _ e j a _ => e j a)⟩

theoremₛ OmegaHit_l.tall_l (h : OmegaHit_l H) : Tall_l H := by
  intro D often
  obtain ⟨X,v,g⟩ := h (fun _ => D)
  exact ⟨X,v,g 0 often⟩

theoremₛ uniform_iff_l (plus : UnionClosed_l H) :
    (∀ k, UpTo_l H k) ↔ OmegaHit_l H :=
  ⟨fun h => (h 1).omega_hit_l,fun h => h.up_to_l plus⟩

theoremₛ Tall_l.omega_hit_l (h : Tall_l H) (p : P_l H) : OmegaHit_l H := by
  intro D
  have pick i : ∃ X, H X ∧ (Often_l (D i) → Often_l (fun n => D i n ∧ X n)) := by
    by_cases u : Often_l (D i)
    · exact (h _ u).imp fun _ v => ⟨v.1,fun _ => v.2⟩
    obtain ⟨Z,z,_⟩ := h (fun _ => True) (fun m => ⟨m,Nat.le_refl _,trivial⟩)
    exact ⟨Z,z,fun v => (u v).elim⟩
  obtain ⟨A,a⟩ := Classical.axiomOfChoice pick
  obtain ⟨X,x,late⟩ := p A (fun i => (a i).1)
  refine ⟨X,x,fun i u b => ?_⟩
  obtain ⟨m,v⟩ := late i
  obtain ⟨n,g,s,t⟩ := (a i).2 u (b+m)
  exact ⟨n,by omega,s,v n (by omega) t⟩

theoremₛ Tall_l.hits_l (h : Tall_l H) (plus : UnionClosed_l H) (p : P_l H) :
    Hits_l H := by
  intro R r
  obtain ⟨m,v⟩ := Classical.axiomOfChoice r
  have one i : ∃ X, H X ∧ Often_l (fun n => Fits_l (R i n) X) := by
    obtain ⟨X,x,q⟩ := (h.omega_hit_l p).up_to_l plus (m i) R r
    refine ⟨X,x,(q i).mono_l (fun n t j u => t j u ?_)⟩
    exact Nat.lt_of_lt_of_le (tally_lt_l u (Nat.lt_succ_self j)) ((v i n).1 _)
  obtain ⟨A,w⟩ := Classical.axiomOfChoice one
  obtain ⟨X,x,late⟩ := p A (fun i => (w i).1)
  refine ⟨X,x,fun i b => ?_⟩
  obtain ⟨a,g⟩ := late i
  obtain ⟨n,l,t⟩ := (w i).2 (b+a)
  exact ⟨n,by omega,fun j y => g j (Nat.le_trans (by omega : a ≤ n)
    ((v i n).2 j y)) (t j y)⟩

theoremₛ p_ideal_l (down : Hereditary_l H) (plus : UnionClosed_l H) (p : P_l H) :
    Sigma_l Upper_l H ↔ ¬ Tall_l H := by
  constructor
  · intro sigma t
    exact (dual_l down).mpr (t.hits_l plus p) sigma
  · intro no
    exact Classical.byContradiction fun neg =>
      no ((((dual_l down).mp neg).up_to_l 1).omega_hit_l.tall_l)

end YesMetaZFC.SetTheory.Supertasks.Porosity
