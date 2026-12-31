import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Weave

/-! # 只从某时刻起限制段数，与从一开始限制等价 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel

variable {b f g : Plan} {s n m k : Nat}

theoremₛ Pieces_l.truncate_l {P : Bits} (h : Pieces_l P k) (m : Nat)
    (no : ∃ j, m ≤ j ∧ ¬ P j) :
    Pieces_l (fun i => P i ∧ i < m) k := by
  obtain ⟨j,v,w⟩ := no
  let g i := if i < m then i else j
  have mono i t (l : i ≤ t) : g i ≤ g t := by unfold g; split <;> split <;> omega
  have eq : (fun i => P i ∧ i < m) = P ∘ g := by
    funext i
    by_cases a : i < m <;> simp [g,a,w]
  rw [eq]
  exact h.pull_l mono

/-- 选第 s 步的集合按原序读出。之后恢复给定排列。
早期每个已读集都是第 s 步集合的一个初段。 -/
theoremₛ sort_first_l (p : Full_l f) (h : ∀ t, s ≤ t → Pieces_l (Gone_l f t) k) :
    ∃ g, Full_l g ∧ Within_l (fun _ => k) g ∧ ∀ t, s ≤ t → Gone_l g t = Gone_l f t := by
  let P := Gone_l f s
  obtain ⟨m,v⟩ := finite_bound_l f s
  have cap x (w : P x) : x < m := by
    obtain ⟨i,l,rfl⟩ := w
    exact v i l
  have count : tally_l P m = s := gone_count_l p.1 v
  have each i : ∃ x, i < s → P x ∧ tally_l P x = i := by
    by_cases l : i < s
    · obtain ⟨x,_,a,e⟩ := rank_l P (show i < tally_l P m by omega)
      exact ⟨x,fun _ => ⟨a,e⟩⟩
    exact ⟨0,fun u => (l u).elim⟩
  obtain ⟨r,a⟩ := Classical.axiomOfChoice each
  let g i := if i < s then r i else f i
  have early i (l : i < s) : P (g i) ∧ tally_l P (g i) = i := by
    rw [show g i = r i from ite_eq_left l]
    exact a i l
  have back x (t : P x) : g (tally_l P x) = x := by
    have y : tally_l P x < s := by rw [← count]; exact tally_lt_l t (cap _ t)
    exact same_rank_l (early _ y).1 t (early _ y).2
  have later i (l : s ≤ i) : g i = f i := ite_eq_right (Nat.not_lt_of_ge l)
  have before i j (l : i < s) (w : s ≤ j) : g i ≠ g j := by
    obtain ⟨r,u,e⟩ := (early i l).1
    exact fun d => Nat.ne_of_lt (Nat.lt_of_lt_of_le u w) (p.1 (e.trans (d.trans (later _ w))))
  have full : Full_l g := by
    constructor
    · intro i j e
      rcases Nat.lt_or_ge i s with l|l <;> rcases Nat.lt_or_ge j s with y|y
      · exact (early _ l).2.symm.trans ((congrArg (tally_l P) e).trans (early _ y).2)
      · exact (before _ _ l y e).elim
      · exact (before _ _ y l e.symm).elim
      exact p.1 ((later _ l).symm.trans (e.trans (later _ y)))
    intro x
    obtain ⟨i,rfl⟩ := p.2 x
    rcases Nat.lt_or_ge i s with l|l
    · exact ⟨_,back _ ⟨i,l,rfl⟩⟩
    exact ⟨i,later _ l⟩
  have tail t (l : s ≤ t) : Gone_l g t = Gone_l f t := aligned_sets_l full p later l
  refine ⟨g,full,fun n => ?_,tail⟩
  rcases Nat.lt_or_ge n s with l|l
  · have eq : Gone_l g n = fun x => P x ∧ x < g n := by
      funext x
      apply propext
      constructor
      · rintro ⟨i,u,rfl⟩
        obtain ⟨z,c⟩ := early i (Nat.lt_trans u l)
        have e := (early n l).2
        exact ⟨z,Nat.lt_of_not_ge fun d => by have := tally_bound_l P d; omega⟩
      rintro ⟨z,b⟩
      have r := tally_lt_l z b
      rw [(early n l).2] at r
      exact ⟨_,r,back x z⟩
    rw [eq]
    exact (h s (Nat.le_refl _)).truncate_l _ ⟨m,Nat.le_of_lt (cap _ (early _ l).1),
      fun e => Nat.lt_irrefl _ (cap _ e)⟩
  rw [tail _ l]
  exact h _ l

end YesMetaZFC.SetTheory.Supertasks.Velleman
