import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Expansion

/-! # 压缩时区间数不增，展开时至多多一个 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel

variable {g r p h f : Plan} {i j k m n t : Nat} {P : Bits}

theoremₛ Pieces_l.pull_l (v : Pieces_l P k) (mono : ∀ i j, i ≤ j → r i ≤ r j) :
    Pieces_l (P ∘ r) k := by
  let a i := tally_l (Tip_l P) (r i)
  have step i (z : Tip_l (P ∘ r) i) : a i < a (i+1) :=
    Nat.lt_of_not_ge fun q => z.2 (connected_l (P := P) z.1 (mono _ _ (Nat.le_succ _)) q)
  have apart i j (z : Tip_l (P ∘ r) i) (l : i < j) : a i < a j :=
    Nat.lt_of_lt_of_le (step i z) (tally_bound_l _ (mono _ _ l))
  intro m
  apply inject_count_l a (fun i _ z => Nat.lt_of_lt_of_le (step i z) (v _))
  intro i j _ _ x y e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (Nat.ne_of_lt (apart _ _ x l) e).elim
  · exact l
  exact (Nat.ne_of_lt (apart _ _ y l) e.symm).elim

theoremₛ Compress_l.pieces_l (c : Compress_l g f p) (h : Starts_l g)
    (v : Within_l (fun _ => k) f) : Within_l (fun _ => k) p := by
  intro n
  obtain ⟨t,w,_⟩ := c.hits n
  rw [← w,c.set_l]
  exact (v t).pull_l (fun _ _ l => h.le_l l)

theoremₛ Expand_l.cut_l (v : Expand_l g p h f) (o : Owner_l g r) (u : At_l h k t) :
    Gone_l f t = fun x => (Gone_l p k ∘ r) x ∨ Block_l (g (p k)) (t-h k) x := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,l,rfl⟩
    obtain ⟨j,w⟩ := v.new.index_l i
    have a : At_l h j i := w
    have jk := a.order_l v.new u (Nat.le_of_lt l)
    rcases Nat.eq_or_lt_of_le jk with rfl|s
    · right
      rw [v.point _ _ a]
      unfold Block_l At_l at *
      omega
    exact Or.inl ⟨j,s,At_l.unique_l v.raw (v.raw_at_l a) (o _)⟩
  rintro (old|part)
  · change Gone_l p k (r x) at old
    obtain ⟨j,l,e⟩ := old
    have q : At_l g (p j) x := e.symm ▸ o x
    obtain ⟨i,a,b⟩ := v.find_l q
    exact ⟨i,Nat.lt_of_lt_of_le a.2 (Nat.le_trans (v.new.le_l l) u.1),b⟩
  let i := h k+(x-g (p k))
  have lt : i < t := by unfold Block_l at part; unfold i; omega
  refine ⟨i,lt,?_⟩
  rw [v.point k _ ⟨Nat.le_add_right _ _,Nat.lt_trans lt u.2⟩]
  unfold Block_l at part
  omega

theoremₛ Expand_l.pieces_l (v : Expand_l g p h f) (w : Within_l (fun _ => k) p) :
    Within_l (fun _ => k+1) f := by
  obtain ⟨r,u⟩ := Classical.axiomOfChoice v.raw.index_l
  have o : Owner_l g r := u
  have mono i j (l : i ≤ j) : r i ≤ r j := At_l.order_l v.raw (o i) (o j) l
  intro t
  obtain ⟨j,q⟩ := v.new.index_l t
  rw [v.cut_l o (k := j) q]
  exact ((w j).pull_l mono).join_l (one_block_l _ _)

theoremₛ Expand_l.bounded_l (v : Expand_l g p h f) (w : Bounded_l p) :
    Bounded_l f := by
  obtain ⟨_,q⟩ := w.runs_l
  exact (v.pieces_l q).bounded_l

end YesMetaZFC.SetTheory.Supertasks.Velleman
