import YesMetaZFC.Model.SetTheory.Supertasks.Lamp
import YesMetaZFC.Model.SetTheory.Supertasks.UrnAnalytic

/-! # 同一组事件既是罐子的换球，也是灯的开关 -/
namespace YesMetaZFC.SetTheory.Supertasks
namespace Lamp
open Urn Classical

defₛ flip_l (x : Plan) (i : Nat) : Prop := x i ≠ x (i+1)
noncomputable def light_l (c : Nat → Prop) (n : Nat) : Nat := tally_l c n % 2

theoremₛ events_l (c : Nat → Prop) : flip_l (light_l c) = c := by
  funext i
  apply propext
  unfold flip_l light_l
  rw [tally_l]
  by_cases v : c i
  · rw [ite_eq_left v]
    exact iff_of_true (by omega) v
  · rw [ite_eq_right v,Nat.add_zero]
    exact iff_of_false (fun ne => ne rfl) v

theoremₛ unstable_l (x : Plan) : ¬ Stable_l x ↔ Infinitely_l (flip_l x) := by
  constructor
  · intro ns m
    apply Classical.byContradiction
    intro no
    apply ns
    refine ⟨m,fun n l => ?_⟩
    induction l with
    | refl => rfl
    | @step i l ih =>
      have e : x i = x (i+1) := Classical.byContradiction fun ne => no ⟨i,l,ne⟩
      exact e.symm.trans ih
  · rintro h ⟨m,still⟩
    obtain ⟨i,l,ne⟩ := h m
    exact ne ((still _ l).trans (still _ (Nat.le_succ_of_le l)).symm)

theoremₛ same_events_l (c : Nat → Prop) :
    (¬ Stable_l (light_l c)) ↔ (∀ x, ¬ Left_l (take_l c) x) := by
  rw [unstable_l,events_l,hold_empty_l]

defₛ Show_l (F : Plan → Tree) (x y : Plan) : Prop :=
  Yablo.Bit_l y ∧ y 0 = 0 ∧ Permit_l (F x) (flip_l y)

theoremₛ show_display_l {F} (rule : LocalTree_l F) : Display_l (Show_l F) := by
  refine ⟨?_,fun _ _ h => h.1,?_⟩
  · intro x y h
    refine ⟨?_,?_,(permit_iff_l _ _).mpr ?_⟩
    · intro i
      obtain ⟨_,v,p,_,b⟩ := h (i+1)
      exact b _ (Nat.lt_succ_self _) ▸ p.1 i
    · obtain ⟨_,_,p,_,b⟩ := h 1
      exact (b 0 (Nat.lt_succ_self _)).symm.trans p.2.1
    · intro k
      obtain ⟨u,v,p,a,b⟩ := h (k+1)
      have moves : ∀ i, i < k → (flip_l v i ↔ flip_l y i) := by
        intro i l
        unfold flip_l
        rw [b _ (by omega : i < k+1),b _ (by omega : i+1 < k+1)]
      exact prefix_agree_l moves
        (rule.prefix_l (a.weaken_l (Nat.le_succ _)) ((permit_iff_l _ _).mp p.2.2 k))
  · intro x
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_succ _,rfl,?_⟩
    exact fun k _ e => ((e 0 (Nat.zero_lt_succ k)).1 rfl).elim

theoremₛ oscillation_tree_l (F : Plan → Tree) (x : Plan) :
    Oscillates_l (Show_l F) x ↔ ∃ p, Branch_l (F x) p := by
  rw [← infinite_iff_branch_l]
  constructor
  · rintro ⟨y,⟨_,_,p⟩,no⟩
    exact ⟨_,p,(unstable_l _).mp no⟩
  · rintro ⟨c,p,v⟩
    refine ⟨light_l c,⟨fun _ => Nat.mod_lt _ (by decide),rfl,?_⟩,?_⟩
    · rwa [events_l]
    · rwa [unstable_l,events_l]

theoremₛ oscillation_analytic_l {A} (s : Display_l A) : Analytic_l (Oscillates_l A) := by
  let K (i j : Nat) (y : Plan) := i ≤ j ∧ flip_l y j
  have e : Oscillates_l A = (fun x => ∃ y, A x y ∧ ∀ i, ∃ j, K i j y) := by
    exact funext fun _ => propext (exists_congr fun y => and_congr_right fun _ => unstable_l y)
  rw [e]
  apply witness_analytic_l s.closed K
  intro i j y all
  obtain ⟨z,⟨l,ne⟩,a⟩ := all (j+2)
  exact ⟨l,fun eq => ne ((a _ (by omega)).trans (eq.trans (a _ (by omega)).symm))⟩

theoremₛ oscillation_iff_analytic_l (P : Plan → Prop) :
    (∃ A, Display_l A ∧ ∀ x, Oscillates_l A x ↔ P x) ↔ Analytic_l P := by
  constructor
  · rintro ⟨A,s,e⟩
    exact (show Oscillates_l A = P from funext fun i => propext (e i)) ▸ oscillation_analytic_l s
  · rintro ⟨R,h,law⟩
    refine ⟨_,show_display_l (section_local_l R),fun x => (oscillation_tree_l _ _).trans ?_⟩
    exact (exists_congr (section_branch_l h x)).trans (law x).symm

theoremₛ all_settle_not_borel_l :
    ¬ Borel_l (fun x => ∀ y, Show_l DiagTree_l x y → Stable_l y) := by
  intro h
  apply diagonal_not_borel_l
  have e : (fun x => ¬ ∀ y, Show_l DiagTree_l x y → Stable_l y) = Diagonal_l := by
    funext x
    apply propext
    refine Iff.trans ?_ ((oscillation_tree_l DiagTree_l x).trans (exists_congr (diag_branch_l x)))
    constructor
    · intro n
      exact Classical.byContradiction fun no => n fun y p =>
        Classical.byContradiction fun a => no ⟨y,p,a⟩
    · exact fun ⟨_,h,p⟩ n => p (n _ h)
  exact e ▸ Borel_l.complement h

end Lamp
end YesMetaZFC.SetTheory.Supertasks
