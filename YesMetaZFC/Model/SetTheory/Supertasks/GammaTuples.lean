import YesMetaZFC.Model.SetTheory.Supertasks.GammaPartition

/-! # 用有限元组把固定宽度的候选表化为单值命中

若每个可能的候选序号都漏掉某个目标，取这些反例的元组。
元组在某个序号上被无穷多次命中，和这个序号对应的反例矛盾。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Masks Urn Classical
universe u

def pack_l (m : Nat) (f : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => m * pack_l m f n + f n

variable {m n : Nat} {f g : Plan} {I : Type u}

theoremₛ pack_lt_l (fit : ∀ j, f j < m) (n : Nat) : pack_l m f n < m^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    have h := Nat.mul_le_mul_left m ih
    rw [Nat.mul_succ] at h
    rw [pack_l,Nat.pow_succ,Nat.mul_comm (m^n)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fit n) _) h

theoremₛ packed_eq_l (a : ∀ j, f j < m) (b : ∀ j, g j < m)
    (e : pack_l m f n = pack_l m g n) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pack_l,pack_l] at e
    have same := congrArg (· % m) e
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (a n),Nat.mod_eq_of_lt (b n)] at same
    rw [same] at e
    intro i u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|l
    · exact same
    · exact ih (Nat.mul_left_cancel (Nat.zero_lt_of_lt (a n)) (Nat.add_right_cancel e)) i l

defₛ Tuples_l (I : Type u) (d : Nat) : Prop :=
  ∃ a : I → Nat → I, ∀ g : Nat → I, ∃ i, ∀ l, l < d → a i l = g l

theoremₛ tuples_l (q : I → I × I) (onto : Function.Surjective q) (d : Nat) :
    Tuples_l I d := by
  induction d with
  | zero => exact ⟨fun i _ => i,fun g => ⟨g 0,fun l h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ d ih =>
    obtain ⟨a,p⟩ := ih
    refine ⟨fun i l => if l = d then (q i).1 else a (q i).2 l,fun g => ?_⟩
    obtain ⟨j,w⟩ := p g
    obtain ⟨i,e⟩ := onto (g d,j)
    refine ⟨i,fun l h => ?_⟩
    simp only [e]
    split
    · exact congrArg g (by omega)
    · exact w l (by omega)

defₛ ListHit_l (I : Type u) (h : Plan) (d : Nat) : Prop :=
  ∀ Y : I → Plan, (∀ i n, Y i n < (h n)^d) →
    ∃ U : Nat → Plan, ∀ i, Often_l (fun n => ∃ l, l < d ∧ U l n = Y i n)

theoremₛ ListHit_l.single_l {d : Nat} {h : Plan} (hit : ListHit_l I h d)
    (tup : Tuples_l I d) : Hit_l I h := by
  intro Y fit
  obtain ⟨a,p⟩ := tup
  let series (i : I) n l := Y (a i l) n
  let code (i : I) n := pack_l (h n) (series i n) d
  obtain ⟨U,u⟩ := hit code (fun i n => pack_lt_l (fun _ => fit _ _) _)
  have decode l n : ∃ z, ∀ i, l < d → U l n = code i n → z = Y (a i l) n := by
    by_cases y : ∃ i, U l n = code i n
    · obtain ⟨i,e⟩ := y
      exact ⟨Y (a i l) n,fun j b r =>
        packed_eq_l (f := series i n) (g := series j n)
          (fun _ => fit _ _) (fun _ => fit _ _) (e.symm.trans r) l b⟩
    · exact ⟨0,fun i _ v => (y ⟨i,v⟩).elim⟩
  obtain ⟨f,fv⟩ := Classical.axiomOfChoice fun l => Classical.axiomOfChoice (decode l)
  apply Classical.byContradiction
  intro no
  have misses l : ∃ i, ¬ Often_l (fun n => f l n = Y i n) :=
    Classical.byContradiction fun v => no ⟨f l,fun i => Classical.byContradiction fun r =>
      v ⟨i,r⟩⟩
  obtain ⟨g,skip⟩ := Classical.axiomOfChoice misses
  obtain ⟨i,e⟩ := p g
  obtain ⟨l,s,hits⟩ := Often_l.finite_l (p := fun l n => U l n = code i n) (u i)
  apply skip l
  intro b
  obtain ⟨n,r,hv⟩ := hits b
  exact ⟨n,r,(fv l n i s hv).trans (congrArg (fun z => Y z n) (e _ s))⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma
