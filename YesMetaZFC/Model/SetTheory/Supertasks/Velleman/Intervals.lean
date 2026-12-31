import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Scale

/-! # 多层区间见证的拼接与延长 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Through_l (U V : Path) (t : Nat) := ∀ i, i ≤ t → V i = U i

defₛ Between_l (x y z : Rat) := (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)

structure Region_l (U : Path) (x y : Rat) (s t d r : Nat) : Prop where
  length : s ≤ t
  bound : ∀ i, s ≤ i → i ≤ t → Between_l x y (U i)
  tiles : ∀ j, d ≤ j → j < d+r → ∀ i, s ≤ i → i < t → Tile_l U j i t

defₛ Build_l (d r : Nat) :=
  ∀ U : Path, ∀ s, ∀ x y, U s = x → Jump_l d x y →
    ∃ V t, Through_l U V s ∧ s < t ∧ V t = y ∧ Region_l V x y s t d r

variable {U V W : Path} {s t a b m d r i j n : Nat} {L R : Plan} {x y z p q : Rat}

theoremₛ Through_l.le_l (h : Through_l U V t) (l : s ≤ t) : Through_l U V s :=
  fun _ v => h _ (Nat.le_trans v l)

theoremₛ Through_l.then_l (h : Through_l U V s) (q : Through_l V W t)
    (l : s ≤ t) : Through_l U W s :=
  fun _ v => (q _ (Nat.le_trans v l)).trans (h _ v)

theoremₛ Many_l.extend_l (h : Many_l U z a b n L R) (p : Through_l U V t)
    (l : b ≤ t) (w : b ≤ m) : Many_l V z a m n L R := by
  refine ⟨fun i v => ?_,h.apart,fun i v => ?_⟩
  · obtain ⟨x,y,c⟩ := h.fit i v
    exact ⟨x,y,Nat.le_trans c w⟩
  · obtain ⟨x,y,c⟩ := h.fit i v
    rw [p _ (by omega : R i ≤ t),p _ (by omega : L i ≤ t)]
    exact h.jump _ v

theoremₛ Tile_l.extend_l (h : Tile_l U j i t) (w : Through_l U V t) (l : t ≤ m) :
    Tile_l V j i m := by
  obtain ⟨a,b,p,q,v,span,L,R,z⟩ := h
  refine ⟨a,b,p,q,Nat.le_trans v l,?_,L,R,z.extend_l w v (Nat.le_refl _)⟩
  intro x y u s e g
  rw [w x (Nat.le_trans s v),w y (Nat.le_trans g v)]
  exact span x y u s e g

theoremₛ Region_l.extend_l (h : Region_l U x y s t d r) (u : Through_l U V t) :
    Region_l V x y s t d r :=
  ⟨h.length,fun i v e => by rw [u _ e]; exact h.bound i v e,
    fun j l g i p q => (h.tiles j l g i p q).extend_l u (Nat.le_refl _)⟩

theoremₛ Region_l.inside_l (h : Region_l U x y s t d r)
    (l : Between_l p q x) (v : Between_l p q y) : Region_l U p q s t d r := by
  refine ⟨h.length,fun i g e => ?_,h.tiles⟩
  have w := h.bound i g e
  unfold Between_l at *
  grind

theoremₛ Region_l.append_l (h : Region_l U x y s t d r) (g : Region_l U x y t m d r) :
    Region_l U x y s m d r := by
  have l := h.length
  have v := g.length
  refine ⟨Nat.le_trans l v,fun i u e => ?_,fun j z w i u e => ?_⟩
  · rcases Nat.le_total i t with b|b
    · exact h.bound i u b
    exact g.bound i b e
  by_cases k : i < t
  · exact (h.tiles j z w i u k).extend_l (fun _ _ => rfl) v
  exact g.tiles j z w i (by omega) e

theoremₛ Region_l.promote_l (h : Region_l U x y s t (d+1) r) (step : Jump_l d x y)
    (many : Many_l U (height_l (d+2)) s t (many_l s s) L R) :
    Region_l U x y s t d (r+1) := by
  refine ⟨h.length,h.bound,fun j u w i v e => ?_⟩
  by_cases eq : j = d
  · subst j
    refine ⟨s,t,v,e,Nat.le_refl _,?_,L,R,many⟩
    intro a b p q g c
    have positive := pos_l d
    have d1 := h.bound a p q
    have d2 := h.bound b g c
    unfold Between_l Jump_l Near_l at *
    grind
  exact h.tiles j (by omega) (by omega) i v e

end YesMetaZFC.SetTheory.Supertasks.Velleman
