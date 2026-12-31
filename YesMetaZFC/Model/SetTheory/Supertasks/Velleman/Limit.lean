import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Path

/-! # 柯西的配对读数只能趋于零 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Reads_l (C : Clock) (U Y : Path) :=
  ∀ t, ∃ n, ∀ m, n ≤ m → value_l C U t m = Y t

defₛ Limited_l (C : Clock) := ∃ K, ∀ t a b, width_l C t a b ≤ K

variable {C : Clock} {U Y : Path} {t n : Nat}

theoremₛ Clock.finished_l (C : Clock) (U : Path) (n : Nat) :
    ∃ s, ∀ i, s ≤ i → value_l C U i n = 0 := by
  obtain ⟨b,u⟩ := finite_bound_l C.u n
  obtain ⟨c,v⟩ := finite_bound_l C.v n
  refine ⟨b+c,fun i l => ?_⟩
  have eq : ∀ j, j < n → part_l C U i j = 0 := by
    intro j h
    have a := u j h
    have d := v j h
    rw [part_l,ite_eq_left (by omega : C.u j < i),ite_eq_left (by omega : C.v j < i)]
    grind
  exact (Arrival.total_eq_l (c := fun _ => (0 : Rat)) eq).trans (Arrival.total_zero_l _)

theoremₛ Reads_l.common_l (reads : Reads_l C U Y) (t : Nat) :
    ∃ b, ∀ i, i ≤ t → ∀ m, b ≤ m → value_l C U i m = Y i := by
  obtain ⟨n,p⟩ := Classical.axiomOfChoice reads
  obtain ⟨b,w⟩ := finite_bound_l n (t+1)
  exact ⟨b,fun i l m a => p i m (Nat.le_trans (Nat.le_of_lt (w _ (Nat.lt_succ_of_le l))) a)⟩

/-- 先固定左端 a 并等它取完。给定任意晚的时刻 s，选 m 足够大来
包含 s 已动过的全部项，再等到 m 全部取完。最后才取控制整个时窗的右端。 -/
theoremₛ zero_l (rough : Rough_l U) (limit : Limited_l C) (reads : Reads_l C U Y)
    (cauchy : Cauchy_l Y) : Vanish_l Y := by
  obtain ⟨K,w⟩ := limit
  intro e pos
  obtain ⟨δ,pd,a,control⟩ := rough.controls_l K e pos
  obtain ⟨i,u⟩ := cauchy δ pd
  obtain ⟨j,left⟩ := C.finished_l U a
  refine ⟨i+j,fun s late => ?_⟩
  obtain ⟨c,all⟩ := reads s
  let m := a+c
  obtain ⟨d,middle⟩ := C.finished_l U m
  let t := s+d
  obtain ⟨b,right⟩ := reads.common_l t
  have le : a ≤ m := Nat.le_add_right _ _
  have r : m ≤ m+b := Nat.le_add_right _ _
  have st : s ≤ t := Nat.le_add_right _ _
  have same n (h : s ≤ n) (v : n ≤ t) : segment_l C U a (m+b) n = Y n := by
    rw [segment_l,right _ v _ (by omega),left n (by omega)]
    grind
  have osc : Osc_l (segment_l C U a (m+b)) s t δ := by
    intro x y p q z
    rw [same x p (by omega),same y (by omega) z]
    exact u x y (by omega) q
  have close := control C a (m+b) s t (Nat.le_refl _) (by omega)
    (fun _ _ _ => w _ _ _) osc m le r s t (Nat.le_refl _) st (Nat.le_refl _)
  have high : d ≤ t := Nat.le_add_left _ _
  rw [segment_l,segment_l,middle _ high,all m (Nat.le_add_left _ _),left t (by omega),
    left s (by omega)] at close
  unfold Near_l at *
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
