import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Front

/-! # 相邻两个正负块中的精确区间数 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {g p q : Plan} {P : Bits} {i j k A B D : Nat}

theoremₛ initial_count_l (A : Nat) : Pieces_l (fun i => i < A) 1 :=
  Initial_l.one_l (fun _ _ u v => Nat.lt_of_le_of_lt u v)

theoremₛ tail_count_l (B D : Nat) : Pieces_l (fun x => B ≤ x ∧ x < D) 1 := by
  have eq : (fun x => B ≤ x ∧ x < D) = Block_l B (D-B) := by
    funext x
    apply propext
    unfold Block_l
    omega
  rw [eq]
  exact one_block_l _ _

theoremₛ two_count_l (A B D : Nat) : Pieces_l (TwoPieces_l A B D) 2 :=
  (initial_count_l _).join_l (tail_count_l _ _)

defₛ Chosen_l (P : Bits) (p q : Plan) (i j : Nat) :=
  (∀ n, P (p n) ↔ n < i) ∧ ∀ n, P (q n) ↔ n < j

theoremₛ Chosen_l.identify_l {Q : Bits} (v : Chosen_l P p q i j) (r : Pairing_l p q)
    (e : ∀ n, (n < i ↔ Q (p n)) ∧ (n < j ↔ Q (q n))) : P = Q := by
  funext t
  obtain ⟨n,l|l⟩ := r.covers t
  · subst t
    exact propext ((v.1 n).trans (e n).1)
  subst t
  exact propext ((v.2 n).trans (e n).2)

theoremₛ Layout_l.same_l (u : Layout_l g p q) (v : Chosen_l P p q i j)
    (a : g k ≤ i) (d : i ≤ g (k+1)) (x : g k ≤ j) (y : j ≤ g (k+1)) :
    Pieces_l P 2 := by
  have eq : P = TwoPieces_l (g k+i) (g k+g (k+1)) (g (k+1)+j) := by
    apply v.identify_l u.pair_l
    intro n
    unfold TwoPieces_l
    by_cases b : n < g k
    · have w := u.before_l _ _ b; omega
    by_cases e : n < g (k+1)
    · have w := u.2 k n (by omega) e; omega
    have w := u.after_l (k+1) n (by omega)
    omega
  rw [eq]
  exact two_count_l _ _ _

theoremₛ Layout_l.positive_l (u : Layout_l g p q) (v : Chosen_l P p q i j)
    (a : g k ≤ j) (d : j ≤ g (k+1)) (x : g (k+1) ≤ i) (y : i ≤ g (k+1+1)) :
    Pieces_l P 2 := by
  have eq : P = TwoPieces_l (g (k+1)+j) (2*g (k+1)) (g (k+1)+i) := by
    apply v.identify_l u.pair_l
    intro n
    unfold TwoPieces_l
    by_cases b : n < g k
    · have w := u.before_l _ _ b; omega
    by_cases e : n < g (k+1)
    · have w := u.2 k n (by omega) e; omega
    by_cases z : n < g (k+1+1)
    · have w := u.2 (k+1) n (by omega) z; omega
    have w := u.after_l (k+1+1) n (by omega)
    omega
  rw [eq]
  exact two_count_l _ _ _

theoremₛ Layout_l.negative_l (u : Layout_l g p q) (v : Chosen_l P p q i j)
    (a : g k ≤ i) (d : i ≤ g (k+1)) (x : g (k+1) ≤ j) (y : j ≤ g (k+1+1)) :
    Pieces_l P 3 := by
  let Q := TwoPieces_l (g k+i) (g k+g (k+1)) (2*g (k+1))
  let R n := g (k+1)+g (k+1+1) ≤ n ∧ n < g (k+1+1)+j
  have eq : P = (fun n => Q n ∨ R n) := by
    apply v.identify_l u.pair_l
    intro n
    unfold Q R TwoPieces_l
    by_cases b : n < g k
    · have w := u.before_l _ _ b; omega
    by_cases e : n < g (k+1)
    · have w := u.2 k n (by omega) e; omega
    by_cases z : n < g (k+1+1)
    · have w := u.2 (k+1) n (by omega) z; omega
    have w := u.after_l (k+1+1) n (by omega)
    omega
  rw [eq]
  exact (two_count_l _ _ _).join_l (tail_count_l _ _)

theoremₛ Layout_l.near_l (u : Layout_l g p q) (v : Chosen_l P p q i j)
    (lo : g k ≤ min i j) (hi : min i j < g (k+1)) (cap : max i j < g (k+1+1)) :
    Pieces_l P (if j ≤ i then 2 else 3) := by
  split
  · rcases Nat.le_total i (g (k+1)) with a|a
    · exact u.same_l v (by omega : g k ≤ i) a (by omega) (by omega)
    exact u.positive_l v (by omega : g k ≤ j) (by omega) a (by omega)
  rcases Nat.le_total j (g (k+1)) with a|a
  · exact (u.same_l v (by omega : g k ≤ i) (by omega) (by omega) a).weaken_l (by decide)
  exact u.negative_l v (by omega : g k ≤ i) (by omega) a (by omega)

theorem initial_once_l {f : Plan} {t : Nat} (p : Hotel.Full_l f)
    (zero : Gone_l f t 0) (w : Pieces_l (Gone_l f t) 1) :
    Gone_l f t = fun i => i < t := by
  have first : Initial_l (Gone_l f t) := by
    intro i j l a
    have b := tip_rank_lt_l w a
    have c := tally_bound_l (Tip_l (Gone_l f t)) l
    exact connected_l zero (Nat.zero_le _) (by omega)
  have small i (v : Gone_l f t i) : i < t := by
    obtain ⟨m,s⟩ := finite_bound_l f t
    have bounds := gone_count_l p.1 s
    have le := tally_run_l (P := Gone_l f t) (Nat.zero_le i) (fun j _ l => first j _ l v)
    obtain ⟨k,u,rfl⟩ := v
    have x : f k < m := s k u
    have y := tally_bound_l (Gone_l f t) (show f k + 1 ≤ m from x)
    omega
  have size : tally_l (fun i => i < t) t = t := by
    have eq : (fun i => i < t) = Gone_l id t := funext fun _ =>
      propext ⟨fun l => ⟨_,l,rfl⟩,fun ⟨_,l,e⟩ => e ▸ l⟩
    rw [eq]
    exact gone_count_l (fun _ _ e => e) (fun _ x => x)
  exact full_at_size_l p.1 (Q := fun i => i < t) (fun _ e => e) size small

end YesMetaZFC.SetTheory.Supertasks.Velleman
