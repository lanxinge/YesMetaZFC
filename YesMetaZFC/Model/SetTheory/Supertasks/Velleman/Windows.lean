import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Span

/-! # 一次前段操作最多阻断有限多个互不相交的读取窗 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {C : Clock} {x y a b i j s t p q m K : Nat}

private theorem collide_l (f : Plan) {N : Nat} (small : ∀ i, i < N+1 → f i < N) :
    ∃ i j, i < j ∧ j < N+1 ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  let g n := if n < N+1 then f n else N+n
  have inj : Function.Injective g := by
    intro i j e
    unfold g at e
    split at e <;> split at e
    · rcases Nat.lt_trichotomy i j with l|l|l
      · exact (no ⟨i,j,l,by omega,e⟩).elim
      · exact l
      exact (no ⟨j,i,l,by omega,e.symm⟩).elim
    · have := small i (by omega); omega
    · have := small j (by omega); omega
    omega
  have e := gone_count_l (n := N+1) (b := N) inj
    (fun i l => by simpa only [g,ite_eq_left l] using small i l)
  have u := tally_compl_l (Gone_l g (N+1)) N
  omega

def moment_l (C : Clock) (w : Nat) := if w%2 = 0 then C.u (w/2) else C.v (w/2)

theoremₛ Event_l.code_l (e : Event_l C t i) (l : i < m) :
    ∃ w, w < 2*m ∧ moment_l C w = t := by
  rcases e with u|u
  · exact ⟨2*i,by omega,by simp [moment_l,show 2*i/2=i by omega,u]⟩
  exact ⟨2*i+1,by omega,by simp [moment_l,show (2*i+1)/2=i by omega,u]⟩

theoremₛ rank_strict_l {u : Nat} (l : m ≤ x) (h : y ≤ u)
    (p : 0 < width_l C t x y) :
    width_l C t m x < width_l C t m u := by
  have z := cuts_le_l C t (show y-1 ≤ u-1 by omega)
  have r := cuts_le_l C t l
  have s := cuts_le_l C t (Nat.sub_le x 1)
  unfold width_l at *
  omega

def many_l (m K : Nat) := 2*m*(K+1)+1

defₛ Windows_l (C : Clock) (m b s t K : Nat) (L R : Plan) :=
  (∀ i, i < many_l m K → m ≤ L i ∧ L i < R i ∧ R i ≤ b ∧ Alone_l C (L i) (R i) s t) ∧
    (∀ i j, i < j → j < many_l m K → R i ≤ L j)

theoremₛ Windows_l.free_l {L R : Plan} (w : Windows_l C m b s t K L R)
    (budget : Budget_l C m b s t K) (a : Nat) :
    ∃ i p q, i < many_l m K ∧ s ≤ p ∧ p < q ∧ q ≤ t ∧
      Alone_l C (L i) (R i) p q ∧ Still_l C a m p q := by
  apply Classical.byContradiction
  intro no
  have each i : ∃ z, i < many_l m K →
      z < 2*m ∧ s ≤ moment_l C z ∧ moment_l C z ≤ t ∧
        0 < width_l C (moment_l C z) (L i) (R i) := by
    by_cases u : i < many_l m K
    · obtain ⟨v,d,_,h⟩ := w.1 i u
      obtain ⟨p,q,l,e,g,solo,meet⟩ := h.span_l d
      apply Classical.byContradiction
      intro fail
      refine no ⟨i,p,q,u,l,e,g,solo,fun n r y j _ sm event => ?_⟩
      obtain ⟨z,small,eq⟩ := event.code_l sm
      exact fail ⟨z,fun _ => by rw [eq]; exact ⟨small,by omega,by omega,meet m v n r y j sm event⟩⟩
    exact ⟨0,fun bad => (u bad).elim⟩
  obtain ⟨z,h⟩ := Classical.axiomOfChoice each
  let r i := width_l C (moment_l C (z i)) m (L i)
  have rank i (l : i < many_l m K) : r i < K+1 := by
    obtain ⟨_,u,v,_⟩ := h i l
    obtain ⟨_,a,d,_⟩ := w.1 i l
    exact Nat.lt_succ_of_le (Nat.le_trans
      (width_mono_l C _ (Nat.le_refl m) (Nat.le_trans (Nat.le_of_lt a) d)) (budget _ u v))
  let f i := z i*(K+1)+r i
  have cap i (l : i < many_l m K) : f i < 2*m*(K+1) := by
    have p := Nat.mul_le_mul_right (K+1) (h i l).1
    rw [Nat.succ_mul] at p
    have d := rank i l
    unfold f
    omega
  obtain ⟨i,j,ij,l,e⟩ := collide_l f cap
  have u := Nat.lt_trans ij l
  have ri := rank i u
  have rj := rank j l
  unfold f at e
  have wr := congrArg (· % (K+1)) e
  simp only [Nat.mul_comm _ (K+1),Nat.mul_add_mod,Nat.mod_eq_of_lt ri,Nat.mod_eq_of_lt rj] at wr
  rw [wr] at e
  have eq := Nat.mul_right_cancel (Nat.zero_lt_succ K) (Nat.add_right_cancel e)
  have le := rank_strict_l ((w.1 i u).1) (w.2 i j ij l) (h i u).2.2.2
  unfold r at wr
  rw [← eq] at wr
  exact Nat.ne_of_lt le wr

end YesMetaZFC.SetTheory.Supertasks.Velleman
