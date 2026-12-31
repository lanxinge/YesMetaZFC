import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Pulses

/-! # 用全部有理项级数检验收敛保持性 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival
variable {f : Plan}

theoremₛ bad_test_l (perm : Hotel.Full_l f) (unbounded : ¬ Bounded_l f) :
    ∃ Y, Vanish_l Y ∧ Y 0 = 0 ∧ ¬ Cauchy_l (total_l (step_l Y ∘ f)) := by
  obtain ⟨next,z⟩ := Classical.axiomOfChoice fun k =>
    Classical.axiomOfChoice (build_pulse_l unbounded perm k)
  let g : Plan := Nat.rec 0 next
  obtain ⟨Z,h⟩ := Classical.axiomOfChoice fun k => z k (g k)
  have good i : Pulse_l f i (g i) (g (i+1)) (Z i) := h i
  have start : Starts_l g := ⟨rfl,fun i => (good i).1⟩
  obtain ⟨idx,atIdx⟩ := Classical.axiomOfChoice start.index_l
  let Y : Path := fun i => if 0 < i then Z (idx (i-1)) (i-1) else 0
  have init : Y 0 = 0 := ite_eq_right (Nat.not_lt_zero _)
  have eq k i (l : g k ≤ i) (r : i < g (k+1)) : Y (i+1) = Z k i := by
    obtain ⟨a,b⟩ := atIdx i
    have v : idx i = k := by
      rcases Nat.lt_trichotomy (idx i) k with s|s|s
      · exact (Nat.not_lt_of_ge (Nat.le_trans (start.le_l s) l) b).elim
      · exact s
      exact (Nat.not_lt_of_ge (Nat.le_trans (start.le_l s) a) r).elim
    simp [Y,v]
  refine ⟨Y,?_,init,fun conv => ?_⟩
  · intro e pos
    obtain ⟨k,u⟩ := small_height_l pos
    refine ⟨g k + 1,fun i l => ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨a,p,q,r⟩ := start.here_l (m := k) (n := i) (by omega)
      rw [eq a i q r]
      have size : height_l a ≤ height_l k := scale_anti_l (by decide) p
      exact ((good a).2.1 i q r).weaken_l (Rat.le_trans size (Rat.le_of_lt u))
  obtain ⟨k,steady⟩ := conv (1/2) (by grind)
  obtain ⟨t,u,l,v,a,b⟩ := (good k).2.2 Y init (eq k)
  have bound := steady t u (Nat.le_trans (start.high_l k) l) (Nat.le_of_lt v)
  unfold Near_l at bound
  grind

theoremₛ preservation_l (perm : Hotel.Full_l f) : Preserves_l f ↔ Bounded_l f := by
  refine ⟨fun p => Classical.byContradiction fun no => ?_,fun h => h.preserves_l perm⟩
  obtain ⟨Y,v,e,t⟩ := bad_test_l perm no
  have eq : total_l (step_l Y) = Y := by
    funext i
    rw [sum_step_l,e]
    grind
  exact t (p _ (eq.symm ▸ v.cauchy_l))

defₛ Fixes_l (f : Plan) (a : Path) :=
  Hotel.Full_l f ∧ Preserves_l f ∧ ¬ Cauchy_l (total_l a) ∧ Cauchy_l (total_l (a ∘ f))

/-- 不用区间数作为假设或定义。保持性逐条量化所有有理项级数的柯西条件。
有理项级数在实数中收敛恰好满足该条件。 -/
theoremₛ velleman_l :
    ∃ a : Nat → Rat, (∃ f, Fixes_l f a) ∧
      ∀ f, Fixes_l f a → Vanish_l (total_l (a ∘ f)) := by
  obtain ⟨a,bad,⟨f,full,lim,z⟩,only⟩ := singleton_l
  exact ⟨a,⟨f,full,(preservation_l full).mpr lim,bad,z.cauchy_l⟩,
    fun g h => only g h.1 ((preservation_l h.1).mp h.2.1) h.2.2.2⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
