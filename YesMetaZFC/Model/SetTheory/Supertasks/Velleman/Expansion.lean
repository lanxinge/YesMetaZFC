import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Compression

/-! # 把目标排列提升为逐个读取完整有限块的排列 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel

defₛ At_l (g : Plan) (k i : Nat) := g k ≤ i ∧ i < g (k+1)
defₛ Owner_l (g r : Plan) := ∀ i, At_l g (r i) i

structure Expand_l (g p h f : Plan) : Prop where
  raw : Starts_l g
  new : Starts_l h
  perm : Full_l p
  size : ∀ k, h (k+1) + g (p k) = h k + g (p k+1)
  point : ∀ k i, At_l h k i → f i = g (p k) + (i-h k)

variable {g r p h f : Plan} {i j k m n t : Nat}

theoremₛ At_l.order_l (u : Starts_l g) (a : At_l g k i) (b : At_l g m j)
    (l : i ≤ j) : k ≤ m := by
  apply Nat.le_of_not_gt
  intro s
  have y := u.le_l s
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans y a.1) l) b.2

theoremₛ At_l.unique_l (u : Starts_l g) (a : At_l g k i) (b : At_l g m i) : k = m :=
  Nat.le_antisymm (a.order_l u b (Nat.le_refl _)) (b.order_l u a (Nat.le_refl _))

theoremₛ expand_l (u : Starts_l g) (π : Full_l p) : ∃ h f, Expand_l g p h f := by
  let h : Plan := Nat.rec 0 fun k b => b + (g (p k+1)-g (p k))
  have step k : h (k+1) = h k + (g (p k+1)-g (p k)) := rfl
  have v : Starts_l h := ⟨rfl,fun k => by rw [step]; have := u.2 (p k); omega⟩
  obtain ⟨r,w⟩ := Classical.axiomOfChoice v.index_l
  let f i := g (p (r i)) + (i-h (r i))
  refine ⟨h,f,u,v,π,fun k => ?_,fun k i a => ?_⟩
  · rw [step]
    have := u.2 (p k)
    omega
  have e : r i = k := At_l.unique_l v (w i) a
  rw [← e]

theoremₛ Expand_l.raw_at_l (v : Expand_l g p h f) (a : At_l h k i) :
    At_l g (p k) (f i) := by
  have s := v.size k
  rw [v.point _ _ a]
  unfold At_l at *
  omega

theoremₛ Expand_l.find_l (v : Expand_l g p h f) (a : At_l g (p k) i) :
    ∃ t, At_l h k t ∧ f t = i := by
  have s := v.size k
  let t := h k+(i-g (p k))
  have u : At_l h k t := by unfold At_l t at *; omega
  refine ⟨t,u,?_⟩
  rw [v.point _ _ u]
  unfold At_l t at *
  omega

theoremₛ Expand_l.full_l (v : Expand_l g p h f) : Full_l f := by
  constructor
  · intro i j e
    obtain ⟨k,a⟩ := v.new.index_l i
    obtain ⟨m,b⟩ := v.new.index_l j
    have s : At_l g (p k) (f j) := e ▸ v.raw_at_l a
    have l := v.perm.1 (s.unique_l v.raw (v.raw_at_l b))
    subst m
    rw [v.point _ _ a,v.point _ _ b] at e
    omega
  intro i
  obtain ⟨j,w⟩ := v.raw.index_l i
  obtain ⟨k,rfl⟩ := v.perm.2 j
  obtain ⟨t,_,e⟩ := v.find_l (k := k) w
  exact ⟨t,e⟩

theoremₛ Expand_l.head_l (v : Expand_l g p h f) (k : Nat) :
    f (h k) = g (p k) := by
  rw [v.point k _ ⟨Nat.le_refl _,v.new.2 k⟩]
  omega

theoremₛ Expand_l.seen_l (v : Expand_l g p h f) (k : Nat) :
    Velleman.seen_l g f (h k) = k := by
  have mem t (l : t < h k) : Mark_l g f t ↔ Gone_l h k t := by
    constructor
    · rintro ⟨i,e⟩
      obtain ⟨j,rfl⟩ := v.perm.2 i
      have eq := v.full_l.1 ((v.head_l j).trans e)
      exact ⟨j,Nat.lt_of_not_ge fun a => by have := v.new.le_l a; omega,eq⟩
    rintro ⟨j,_,rfl⟩
    exact ⟨p j,(v.head_l j).symm⟩
  have eq : tally_l (Mark_l g f) (h k) = tally_l (Gone_l h k) (h k) :=
    Nat.le_antisymm (tally_mono_l fun _ a => (mem _ a).mp)
      (tally_mono_l fun _ a => (mem _ a).mpr)
  exact eq.trans (gone_count_l v.new.strict_l.injective_l (fun i l => v.new.strict_l _ _ l))

theoremₛ Expand_l.compress_l (v : Expand_l g p h f) : Compress_l g f p := by
  constructor
  · intro t i e
    obtain ⟨k,rfl⟩ := v.perm.2 i
    rw [← v.full_l.1 ((v.head_l k).trans e),v.seen_l]
  exact fun k => ⟨h k,v.seen_l k,(v.head_l k).symm⟩

theoremₛ Compress_l.escapes_l (v : Compress_l g f p) : Escapes_l (seen_l g f) := by
  intro k
  obtain ⟨s,e,_⟩ := v.hits k
  exact ⟨s,fun t l => Nat.le_trans (Nat.le_of_eq e.symm) (tally_bound_l _ l)⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
