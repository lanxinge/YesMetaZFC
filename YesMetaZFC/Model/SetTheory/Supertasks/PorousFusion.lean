import YesMetaZFC.Model.SetTheory.Supertasks.PorousStep

/-! # 把有限避让拼成同一条无限分支

每个被移除的编号终身只会移除一次。故任意固定 i 最终都严格小于
每一步使用的编号。若极限点仍在第 i 个目标内，它就从某步起再也没有
任何指定长度的空洞，违反上多孔性。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

structure Run_l (A : Bits) (C : Nat → Family) where
  state : Nat → State_l A
  cut : Plan
  idx : Plan
  step : ∀ k, Step_l C k (state k) (state (k+1)) (cut k) (idx k)

variable {A : Bits} {C : Nat → Family}

theoremₛ Responds_l.run_l (ready : Responds_l A C) : Nonempty (Run_l A C) := by
  obtain ⟨f,u⟩ := Classical.axiomOfChoice fun k => Classical.axiomOfChoice
    (fun s => ready.step_l s k)
  let start : State_l A := ⟨fun _ => False,0,fun _ h => h.elim,fun _ h => h.elim⟩
  let S := Nat.rec (motive := fun _ => State_l A) start f
  obtain ⟨b,v⟩ := Classical.axiomOfChoice fun i => u i (S i)
  obtain ⟨j,t⟩ := Classical.axiomOfChoice v
  exact ⟨⟨S,b,j,t⟩⟩

namespace Run_l
variable (R : Run_l A C)

theoremₛ stop_lt_l (k : Nat) : (R.state k).stop < (R.state (k+1)).stop :=
  Nat.lt_of_lt_of_le (R.step k).later (R.step k).tall

theoremₛ cut_lt_l (k : Nat) : R.cut k < R.cut (k+1) :=
  Nat.lt_of_le_of_lt (R.step k).tall (R.step (k+1)).later

theoremₛ cut_le_l {k m : Nat} (l : k ≤ m) : R.cut k ≤ R.cut m := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (R.cut_lt_l _))

theoremₛ cut_high_l (k : Nat) : k < R.cut k := by
  induction k with
  | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (R.step _).later
  | succ k ih => exact Nat.lt_of_le_of_lt ih (R.cut_lt_l k)

theoremₛ cover_l {b n} (l : R.cut b ≤ n) :
    ∃ k, b ≤ k ∧ R.cut k ≤ n ∧ n < R.cut (k+1) := by
  induction l with
  | refl => exact ⟨b,Nat.le_refl _,Nat.le_refl _,R.cut_lt_l b⟩
  | step _ ih =>
    obtain ⟨k,v,a,y⟩ := ih
    rcases Nat.eq_or_lt_of_le y with e|g
    · exact ⟨k+1,Nat.le_succ_of_le v,Nat.le_of_eq e.symm,e ▸ R.cut_lt_l _⟩
    · exact ⟨k,v,Nat.le_succ_of_le a,g⟩

theoremₛ linked_l {k m : Nat} (l : k ≤ m) :
    Prefix_l (R.cut k) (R.state m).x (R.state k).x := by
  induction l with
  | refl => exact fun _ _ => Iff.rfl
  | @step i v ih => exact ((R.step i).keep.le_l (R.cut_le_l v)).trans_l ih

defₛ branch_l : Bits := fun i => (R.state i).x i

theoremₛ branch_eq_l (k : Nat) : Prefix_l (R.cut k) R.branch_l (R.state k).x := by
  intro i e
  rcases Nat.le_total k i with l|l
  · exact R.linked_l l i e
  · exact (R.linked_l l i (R.cut_high_l _)).symm

theoremₛ within_l : Fits_l R.branch_l A := fun i => (R.state i).within i

theoremₛ earlier_l {i k m} (l : k ≤ m)
    (v : Live_l (C i) (R.state m).x (R.state m).stop) :
    Live_l (C i) (R.state k).x (R.state k).stop := by
  induction l with
  | refl => exact v
  | @step j _ ih =>
    exact ih ((v.le_l (Nat.le_of_lt (R.stop_lt_l j))).prefix_l
      ((R.step j).keep.le_l (Nat.le_of_lt (R.step j).later)))

theoremₛ priority_l (i : Nat) : ∃ b, ∀ k, b ≤ k → i < R.idx k := by
  by_cases often : Often_l (fun k => R.idx k ≤ i)
  · let Q j k := R.idx k = j
    have a : Often_l (fun k => ∃ j, j < i+1 ∧ Q j k) :=
      often.mono_l (fun k l => ⟨_,Nat.lt_succ_of_le l,rfl⟩)
    obtain ⟨j,s,inf⟩ := Often_l.finite_l (p := Q) a
    obtain ⟨k,b,e⟩ := inf i
    obtain ⟨m,l,z⟩ := inf (k+1)
    unfold Q at e z
    have left := ((R.step k).remove (by omega)).2
    have right := ((R.step m).remove (by omega)).1
    rw [e] at left
    rw [z] at right
    exact (left (R.earlier_l l right)).elim
  obtain ⟨b,m⟩ := not_often_l often
  exact ⟨b,fun k l => Nat.lt_of_not_ge (m k l)⟩

theoremₛ avoids_l (upper : ∀ i, Upper_l (C i)) (i : Nat) : ¬ C i R.branch_l := by
  intro yes
  obtain ⟨d,holes⟩ := upper i _ yes
  obtain ⟨b,p⟩ := R.priority_l i
  obtain ⟨n,l,h⟩ := holes (R.cut (b+d))
  obtain ⟨k,s,a,u⟩ := R.cover_l l
  have now : Live_l (C i) (R.state k).x (R.state k).stop :=
    ⟨R.branch_l,yes,(R.branch_eq_l k).le_l (Nat.le_of_lt (R.step k).later)⟩
  exact (R.step k).guards i (p k (by omega)) now n a
    ((h.enlarge_l (by omega : d ≤ k)).prefix_l
      ((R.branch_eq_l (k+1)).le_l (Nat.le_of_lt u)))

end Run_l

variable {H : Family}

theoremₛ Hits_l.avoid_l (h : Hits_l H) (C : Nat → Family) (upper : ∀ i, Upper_l (C i)) :
    ∃ A X, H A ∧ Fits_l X A ∧ ∀ i, ¬ C i X := by
  obtain ⟨a,t,v⟩ := h.responses_l C
  obtain ⟨R⟩ := v.run_l
  exact ⟨a,R.branch_l,t,R.within_l,R.avoids_l upper⟩

/-- Klinga–Nowik–Wąsik 问题 4.5 的有限集合判据。只需向下闭。 -/
theoremₛ criterion_l (down : Hereditary_l H) :
    Sigma_l Upper_l H ↔ Obstruction_l H := by
  constructor
  · rintro ⟨C,p,g⟩
    apply (obstruction_iff_l H).mpr
    intro h
    obtain ⟨a,x,v,l,out⟩ := h.avoid_l C p
    obtain ⟨i,t⟩ := g x (down a x v l)
    exact out i t
  · exact fun h => h.one_l.upper_l

/-- 任意孔长的可数覆盖都能化成只需一位的可数覆盖。 -/
theoremₛ one_bit_l (down : Hereditary_l H) :
    Sigma_l Upper_l H ↔ Sigma_l One_l H :=
  ⟨fun h => ((criterion_l down).mp h).one_l,Sigma_l.upper_l⟩

theoremₛ dual_l (down : Hereditary_l H) :
    ¬ Sigma_l Upper_l H ↔ Hits_l H := by
  rw [criterion_l down,obstruction_iff_l]
  exact Classical.not_not

end YesMetaZFC.SetTheory.Supertasks.Porosity
