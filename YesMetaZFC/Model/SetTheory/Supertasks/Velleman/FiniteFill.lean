import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Epochs
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Merge

/-! # 有限置换前段的延伸和末端区间 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel

defₛ Agrees_l (f g : Plan) (n : Nat) := ∀ i, i < n → g i = f i
defₛ Sound_l (b f : Plan) (n : Nat) := ∀ t, t ≤ n → Pieces_l (Gone_l f t) (b t)
defₛ Block_l (a k : Nat) (x : Nat) := a ≤ x ∧ x < a+k

variable {b f g h : Plan} {s t l n m k u a x : Nat} {P Q : Bits}

theoremₛ Agrees_l.set_l (e : Agrees_l f g n) (l : t ≤ n) :
    Gone_l g t = Gone_l f t := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,v,d⟩
    exact ⟨i,v,(e i (Nat.lt_of_lt_of_le v l)).symm.trans d⟩
  rintro ⟨i,v,d⟩
  exact ⟨i,v,(e i (Nat.lt_of_lt_of_le v l)).trans d⟩

theoremₛ Agrees_l.trans_l (e : Agrees_l f g n) (d : Agrees_l g h m)
    (l : n ≤ m) : Agrees_l f h n :=
  fun i q => (d i (Nat.lt_of_lt_of_le q l)).trans (e i q)

theoremₛ append_one_l (p : Full_l f) (no : ¬ Gone_l f n x) :
    ∃ g, Full_l g ∧ Agrees_l f g n ∧
      Gone_l g (n+1) = fun j => Gone_l f n j ∨ j = x := by
  obtain ⟨i,d⟩ := p.2 x
  have l : n ≤ i := Nat.le_of_not_gt fun u => no ⟨i,u,d⟩
  let g j := f (exchange_l n i j)
  have e : Agrees_l f g n := by
    intro j v
    simp only [g,exchange_l,Nat.ne_of_lt v,show j ≠ i by omega,ite_false]
  have last : g n = x := by simpa only [g,exchange_l,ite_true] using d
  refine ⟨g,p.exchange_l _ _,e,?_⟩
  funext j
  apply propext
  rw [gone_succ_l,e.set_l (Nat.le_refl _),last]

theoremₛ card_pieces_l (p : Function.Injective f) (n : Nat) :
    Pieces_l (Gone_l f n) n := by
  intro m
  obtain ⟨r,v⟩ := finite_bound_l f n
  have c := gone_count_l p (n := n) (b := m+r) (fun i l =>
    Nat.lt_of_lt_of_le (v i l) (Nat.le_add_left _ _))
  exact Nat.le_trans (tally_mono_l (fun i _ d => d.1))
    (Nat.le_trans (tally_bound_l (Gone_l f n) (Nat.le_add_right m r)) (Nat.le_of_eq c))

theoremₛ one_block_l (a k : Nat) : Pieces_l (Block_l a k) 1 := by
  intro m
  apply inject_count_l (fun _ => 0) (fun _ _ _ => Nat.lt_succ_self _)
  rintro i j _ _ ⟨⟨l,v⟩,x⟩ ⟨⟨r,t⟩,y⟩ _
  have n : ¬ (i+1 < a+k) := fun e => x ⟨by omega,e⟩
  have w : ¬ (j+1 < a+k) := fun e => y ⟨by omega,e⟩
  omega

theoremₛ Pieces_l.join_l (p : Pieces_l P k) (q : Pieces_l Q n) :
    Pieces_l (fun i => P i ∨ Q i) (k+n) := by
  have sub i (h : Tip_l (fun x => P x ∨ Q x) i) : Tip_l P i ∨ Tip_l Q i := by
    rcases h.1 with a|a
    · exact Or.inl ⟨a,fun e => h.2 (Or.inl e)⟩
    exact Or.inr ⟨a,fun e => h.2 (Or.inr e)⟩
  exact fun m => Nat.le_trans (tally_cover_l sub m) (Nat.add_le_add (p _) (q _))

theoremₛ tally_block_l (v : a+k ≤ u) : tally_l (Block_l a k) u = k := by
  have eq : Block_l a k = Gone_l (fun i => a+i) k := by
    funext x
    exact propext ⟨fun ⟨_,_⟩ => ⟨x-a,by omega,by change a+(x-a) = x; omega⟩,
      fun ⟨i,l,e⟩ => by change a+i = x at e; unfold Block_l; omega⟩
  rw [eq]
  exact gone_count_l (fun _ _ e => Nat.add_left_cancel e) (fun _ l => by omega)

theoremₛ full_at_size_l (p : Function.Injective f) (endQ : ∀ x, Q x → x < u)
    (size : tally_l Q u = n) (sub : ∀ x, Gone_l f n x → Q x) : Gone_l f n = Q := by
  have c := gone_count_l p (n := n) (b := u) (fun i l => endQ _ (sub _ ⟨i,l,rfl⟩))
  funext x
  refine propext ⟨sub x,fun v => Classical.byContradiction fun no => ?_⟩
  have bigger : tally_l (fun i => Gone_l f n i ∨ i = x) u ≤ tally_l Q u :=
    tally_mono_l fun _ _ z => z.elim (sub _) (fun e => e.symm ▸ v)
  rw [tally_add_l no,ite_eq_left (endQ x v),c,size] at bigger
  omega

theoremₛ append_block_l (p : Full_l f) (low : ∀ x, Gone_l f n x → x < a)
    (len : Nat) : ∃ g, Full_l g ∧ Agrees_l f g n ∧
      ∀ j, j ≤ len → Gone_l g (n+j) = fun i => Gone_l f n i ∨ Block_l a j i := by
  induction len with
  | zero =>
    refine ⟨f,p,fun _ _ => rfl,fun j l => ?_⟩
    have e : j = 0 := by omega
    subst j
    funext i
    exact propext (or_iff_left (show ¬ Block_l a 0 i from fun ⟨v,w⟩ => by omega)).symm
  | succ len ih =>
    obtain ⟨g,q,h,u⟩ := ih
    have no : ¬ Gone_l g (n+len) (a+len) := by
      rw [u len (Nat.le_refl _)]
      rintro (e|⟨_,l⟩)
      · have := low _ e; omega
      omega
    obtain ⟨s,r,d,v⟩ := append_one_l q no
    refine ⟨s,r,h.trans_l d (Nat.le_add_right _ _),fun j l => ?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl|w
    · rw [Nat.add_succ,v,u len (Nat.le_refl _)]
      funext i
      unfold Block_l
      grind
    rw [d.set_l (Nat.add_le_add_left (Nat.le_of_lt_succ w) n)]
    exact u _ (Nat.le_of_lt_succ w)

theoremₛ fill_part_l (p : Full_l f) (endQ : ∀ x, Q x → x < u)
    (size : tally_l Q u = m) (sub : ∀ x, Gone_l f n x → Q x) (l : n ≤ m) :
    ∃ g, Full_l g ∧ Agrees_l f g n ∧ Gone_l g m = Q := by
  have step (t : Nat) (low : n ≤ t) (hi : t ≤ m) :
      ∃ g, Full_l g ∧ Agrees_l f g n ∧ ∀ x, Gone_l g t x → Q x := by
    induction low with
    | refl => exact ⟨f,p,fun _ _ => rfl,sub⟩
    | @step t low ih =>
      change n ≤ t at low
      obtain ⟨g,w,h,q⟩ := ih (by omega)
      have more : ∃ x, Q x ∧ ¬ Gone_l g t x := by
        apply Classical.byContradiction
        intro no
        have le : tally_l Q u ≤ tally_l (Gone_l g t) u :=
          tally_mono_l fun i _ v => Classical.byContradiction fun bad => no ⟨i,v,bad⟩
        have all := gone_count_l w.1 (n := t) (b := u) (fun i d => endQ _ (q _ ⟨i,d,rfl⟩))
        omega
      obtain ⟨x,a,b⟩ := more
      obtain ⟨v,full,e,set⟩ := append_one_l w b
      refine ⟨v,full,h.trans_l e low,fun j y => ?_⟩
      rw [set] at y
      exact y.elim (q _) fun d => d.symm ▸ a
  obtain ⟨g,r,e,q⟩ := step m l (Nat.le_refl _)
  exact ⟨g,r,e,full_at_size_l r.1 endQ size q⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
