import YesMetaZFC.Model.SetTheory.Supertasks.GammaSpectrum
import YesMetaZFC.Model.SetTheory.Supertasks.UrnUniversal

/-! # 在指定位置集修改时，所有可能的参照编号集恰成区间

只看不能改的位给出可能上界，再把可改的位全算作一致给出必然下界。
先用有限延长一次实现上界，再在同一位置集中仅用任意小的正比例筛选。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Energy Classical YesMetaZFC.Logic.Arithmetic.NatPairing

defₛ write_l (E X : Bits) (z : Plan) : Bits := fun i => if E i then z i = 0 else X i

theoremₛ max_l (E X : Bits) :
    ∃ Z, Edits_l E X Z ∧ support_l Z = Possible_l E X := by
  let P (a : Nat) (z : Plan) :=
    let j := (unpair_l a).1
    Possible_l E X j → ∃ n, a ≤ n ∧ a*agree_l (write_l E X z) (positive_l j) n ≤ n
  have dense a : DenseTest_l (fun _ => True) (P a) := by
    intro x _ m
    let j := (unpair_l a).1
    by_cases ok : Possible_l E X j
    · obtain ⟨n,l,d⟩ := ok (2*a) (a+2*a*m)
      let y : Plan := fun i => if i < m then x i else if positive_l j i then 1 else 0
      refine ⟨y,trivial,fun _ h => ite_eq_left h,n,fun z h _ => ⟨n,by omega,?_⟩⟩
      let R i := i < m
      let Q i := fixed_l E X j i ∨ R i
      have cut : tally_l R n ≤ m := short_l fun _ e _ => Nat.not_lt_of_ge e
      have bound : agree_l (write_l E X z) (positive_l j) n ≤ tally_l Q n := by
        apply tally_mono_l
        intro i s v
        by_cases u : i < m
        · exact Or.inr u
        left
        by_cases t : E i
        · by_cases g : positive_l j i <;> simp [write_l,t,h i s,y,u,g] at v
        · exact ⟨t,by simpa [write_l,t] using v⟩
      have total := Nat.le_trans bound (tally_cover_l (P := Q) (Q := fixed_l E X j)
        (R := R) (fun _ v => v) n)
      apply Nat.le_trans (Nat.mul_le_mul_left a (Nat.le_trans total (Nat.add_le_add_left cut _)))
      rw [Nat.mul_add]
      rw [Nat.mul_assoc] at l d
      omega
    exact ⟨x,trivial,fun _ _ => rfl,0,fun _ _ v => (ok v).elim⟩
  obtain ⟨z,_,_,all⟩ := dense_meet_l dense (x := fun _ => 0) trivial 0
  have same : Edits_l E X (write_l E X z) := fun _ no => by simp [write_l,no]
  refine ⟨_,same,funext fun j => propext ⟨(same.bounds_l j).2,fun v r b => ?_⟩⟩
  let a := pair_l j (r+b)
  have large : r+b ≤ a := (pair_le _ _).2
  have e : (unpair_l a).1 = j := by simp [a,unpair_pair_l]
  obtain ⟨n,l,d⟩ := all a (by rwa [e])
  rw [e] at d
  exact ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_right _ (by omega : r ≤ a)) d⟩

variable {E X Z : Bits}

theoremₛ Edits_l.locked_l (h : Edits_l E X Z) : Locked_l E Z = Locked_l E X := by
  have e : fixed_l E Z = fixed_l E X := by
    funext i n
    by_cases a : E n
    · simp [fixed_l,a]
    · simp [fixed_l,a,h n a]
  unfold Locked_l
  rw [e]

theoremₛ Edits_l.trans_l {Y : Bits} (h : Edits_l E X Z) (g : Edits_l E Z Y) :
    Edits_l E X Y := fun i a => (g i a).trans (h i a)

theoremₛ budget_l (E X B : Bits) {p : Nat} (pos : 0 < p) (n : Nat) :
    p*tally_l (fun i => ¬ (edit_l E X B p i ↔ X i)) n ≤ tally_l E n := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (tally_mono_l ?_)) (rank_marks_l E X B pos n)
  intro i _ no
  exact Classical.byContradiction fun u => no (intact_l u)

/-- 先实现所有可能方向，再使用相对于 E 任意小的固定正比例，
同时实现区间中全部子集。第一次延长与最终想保留的方向集无关。 -/
theoremₛ simultaneous_l (E X : Bits) :
    ∃ Z, Edits_l E X Z ∧ support_l Z = Possible_l E X ∧
      ∀ (B : Bits) p, 16 ≤ p →
        Edits_l E X (edit_l E Z B p) ∧
        (∀ n, p*tally_l (fun i => ¬ (edit_l E Z B p i ↔ Z i)) n ≤ tally_l E n) ∧
        ∀ i, support_l (edit_l E Z B p) i ↔
          Locked_l E X i ∨ (B i ∧ Possible_l E X i) := by
  obtain ⟨Z,h,all⟩ := max_l E X
  refine ⟨Z,h,all,fun B p l => ⟨h.trans_l (edits_l _ _ _ _),
    budget_l _ _ _ (by omega),fun i => ?_⟩⟩
  have t := filter_l E Z B l i
  rw [h.locked_l] at t
  rw [← all]
  exact t

theoremₛ interval_l (E X B : Bits) :
    (∃ Y, Edits_l E X Y ∧ support_l Y = B) ↔
      (∀ i, Locked_l E X i → B i) ∧ (∀ i, B i → Possible_l E X i) := by
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact ⟨fun i => (h.bounds_l i).1,fun i => (h.bounds_l i).2⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨Z,_,_,v⟩ := simultaneous_l E X
    obtain ⟨ed,_,e⟩ := v B 16 (Nat.le_refl _)
    exact ⟨_,ed,funext fun i => propext ((e i).trans
      ⟨fun t => t.elim (lo i) And.left,fun b => Or.inr ⟨b,hi i b⟩⟩)⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
