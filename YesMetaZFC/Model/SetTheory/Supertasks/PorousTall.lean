import YesMetaZFC.Model.SetTheory.Supertasks.PorousLower

/-! # 重排以后能否让所有覆盖片共用一种孔长

在理想情形，即使允许先选排列，只要孔长对所有覆盖片一致，
就恰好要求理想不稠密。此时孔长 2 总够用。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

variable {H : Family} {f : Plan}

theoremₛ Tall_l.blocks_l (t : Tall_l H) (plus : UnionClosed_l H) (inj : Function.Injective f)
    (k : Nat) : ∃ X, H X ∧ Often_l (Block_l (X ∘ f) k) := by
  induction k with
  | zero =>
    obtain ⟨X,h,_⟩ := t (fun _ => True) (fun n => ⟨n,Nat.le_refl _,trivial⟩)
    exact ⟨X,h,fun n => ⟨n,Nat.le_refl _,fun _ l r => (by omega : False).elim⟩⟩
  | succ k ih =>
    obtain ⟨X,x,v⟩ := ih
    let D m := ∃ n, Block_l (X ∘ f) k n ∧ f (n+k) = m
    have often : Often_l D := by
      intro b
      have once i : ∃ a, ∀ j, f j = i → j < a := by
        by_cases yes : ∃ j, f j = i
        · obtain ⟨j,e⟩ := yes
          exact ⟨j+1,fun l q => Nat.lt_succ_of_le (Nat.le_of_eq (inj (q.trans e.symm)))⟩
        exact ⟨0,fun j e => (yes ⟨j,e⟩).elim⟩
      obtain ⟨p,s⟩ := Classical.axiomOfChoice once
      obtain ⟨a,g⟩ := finite_bound_l p b
      obtain ⟨n,l,u⟩ := v a
      refine ⟨f (n+k),Nat.le_of_not_lt (fun q => ?_),n,u,rfl⟩
      have h := Nat.lt_trans (s _ _ rfl) (g _ q)
      omega
    obtain ⟨Y,y,r⟩ := t D often
    refine ⟨_,plus X Y x y,fun b => ?_⟩
    obtain ⟨a,g⟩ := finite_bound_l f (b+k)
    obtain ⟨_,l,⟨n,u,rfl⟩,p⟩ := r a
    have late : b ≤ n := Nat.le_of_not_lt (fun s => Nat.not_lt_of_ge l (g _ (by omega)))
    refine ⟨n,late,fun i h e => ?_⟩
    rcases Nat.eq_or_lt_of_le (show i ≤ n+k by omega) with eq|le
    · subst i
      exact Or.inr p
    · exact Or.inl (u i h le)

theoremₛ place_even_l {D : Bits} (v : Often_l D) :
    ∃ g, Hotel.Full_l g ∧ ∀ n, n%2 = 0 → D (g n) := by
  let R n x := n%2 = 0 ∧ D x ∧ tally_l D x = n
  have left : Often_l (FreeLeft_l R) :=
    fun b => ⟨2*b+1,by omega,fun _ p => (by have := p.1; omega)⟩
  have right : Often_l (FreeRight_l R) := by
    intro b
    obtain ⟨i,p,e⟩ := cofinal_rank_l v (2*b+1)
    have le := tally_compl_l D i
    refine ⟨i,by omega,?_⟩
    rintro j ⟨h,_,u⟩
    omega
  obtain ⟨g,full,matchRow⟩ := matching_l R
    (fun _ _ _ a b => same_rank_l a.2.1 b.2.1 (a.2.2.trans b.2.2.symm))
    (fun _ _ _ a b => a.2.2.symm.trans b.2.2) left right
  refine ⟨g,full,fun n e => ?_⟩
  obtain ⟨i,h,v⟩ := cofinal_rank_l v n
  rwa [matchRow n i ⟨e,h,v⟩]

theoremₛ non_tall_l (h : ¬ Tall_l H) :
    ∃ D, Often_l D ∧ ∀ X, H X → ¬ Often_l (fun n => D n ∧ X n) := by
  apply Classical.byContradiction
  intro no
  exact h (fun D g => Classical.byContradiction fun bad =>
    no ⟨D,g,fun X x q => bad ⟨X,x,q⟩⟩)

theoremₛ non_tall_two_l (down : Hereditary_l H) (h : ¬ Tall_l H) :
    ∃ f, Hotel.Full_l f ∧ Sigma_l (Strong_l 2) (InOrder_l H f) := by
  obtain ⟨D,inf,fin⟩ := non_tall_l h
  obtain ⟨g,v,a⟩ := place_even_l inf
  refine ⟨g,v,(strong_l (down.in_order_l v) (by decide : 0 < 2)).mpr ?_⟩
  rintro _ ⟨X,x,rfl⟩ all
  apply fin X x
  intro b
  obtain ⟨m,high⟩ := finite_fibers_l v b
  obtain ⟨j,l,t⟩ := all m
  let u := j+j%2
  exact ⟨g u,high _ (by unfold u; omega),a _ (by unfold u; omega),
    t u (by unfold u; omega) (by unfold u; omega)⟩

theoremₛ common_length_l (down : Hereditary_l H) (plus : UnionClosed_l H) :
    (∃ f k, Hotel.Full_l f ∧ 0 < k ∧ Sigma_l (Strong_l k) (InOrder_l H f)) ↔ ¬ Tall_l H := by
  constructor
  · rintro ⟨f,k,v,p,g⟩ t
    obtain ⟨X,x,all⟩ := t.blocks_l plus v.1 k
    exact (strong_l (down.in_order_l v) p).mp g _ ⟨X,x,rfl⟩ all
  · intro h
    obtain ⟨g,v,a⟩ := non_tall_two_l down h
    exact ⟨g,2,v,by decide,a⟩

end YesMetaZFC.SetTheory.Supertasks.Porosity
