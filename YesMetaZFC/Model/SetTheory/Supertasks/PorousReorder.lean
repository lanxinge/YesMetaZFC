import YesMetaZFC.Model.SetTheory.Supertasks.PorousPlacement

/-! # 上多孔性的统一重排判据

对任意向下闭族，能用可数个上多孔集覆盖，恰好可以只重排自然数一次，
使每个成员的连续段长度分别有界。即使最初允许有限纤维映射，
结论也可以改成一个双射。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

defₛ FiniteToOne_l (f : Plan) := ∀ b, ∃ a, ∀ n, a ≤ n → b ≤ f n

theoremₛ finite_fibers_l {f : Plan} (h : Hotel.Full_l f) : FiniteToOne_l f := by
  obtain ⟨g,u⟩ := Classical.axiomOfChoice h.2
  intro b
  obtain ⟨m,v⟩ := finite_bound_l g b
  refine ⟨m,fun n s => Nat.le_of_not_lt fun t => ?_⟩
  exact Nat.not_lt_of_ge s ((h.1 (u (f n))) ▸ v (f n) t)

theoremₛ image_size_l (f : Plan) (m : Nat) : Size_l (Gone_l f m) m := by
  intro n
  induction m with
  | zero =>
    have e : Gone_l f 0 = fun _ => False := funext fun _ => propext
      ⟨fun ⟨_,v,_⟩ => Nat.not_lt_zero _ v,fun t => t.elim⟩
    rw [e,tally_empty_l]; exact Nat.le_refl _
  | succ m ih =>
    have u := tally_cover_l (P := Gone_l f (m+1)) (Q := Gone_l f m)
      (R := fun j => j = f m) (fun j => (gone_succ_l f m j).mp) n
    have v := Energy.sum_single_l (f m) n
    rw [Energy.sum_bit_l] at v
    omega

variable {H G : Family} {f : Plan}

theoremₛ obstruction_of_map_l (fin : FiniteToOne_l f)
    (small : ∀ X, H X → NotThick_l (X ∘ f)) : Obstruction_l H := by
  obtain ⟨u,p⟩ := Classical.axiomOfChoice fin
  let R m n := Gone_l (fun i => f (u n+i)) m
  refine ⟨R,fun m => ⟨m,fun n => ⟨image_size_l _ _,?_⟩⟩,fun X h => ?_⟩
  · rintro _ ⟨j,_,rfl⟩
    exact p n _ (Nat.le_add_right _ _)
  obtain ⟨m,g⟩ := small X h
  refine ⟨m,0,fun n _ contains => ?_⟩
  obtain ⟨a,l,r,no⟩ := g (u n)
  exact no (contains _ ⟨a-u n,by omega,congrArg f (Nat.add_sub_of_le l)⟩)

theoremₛ reorder_iff_l (H : Family) : Reorder_l H ↔ Obstruction_l H := by
  constructor
  · rintro ⟨_,p,q⟩
    exact obstruction_of_map_l (finite_fibers_l p) q
  · exact Obstruction_l.reorder_l

/-- 问题 4.5 的重排形式。 -/
theoremₛ permutation_l (h : Hereditary_l H) :
    Sigma_l Upper_l H ↔ ∃ f, Hotel.Full_l f ∧ ∀ X, H X → NotThick_l (X ∘ f) :=
  (criterion_l h).trans (reorder_iff_l _).symm

theoremₛ finite_to_one_iff_l (h : Hereditary_l H) :
    Sigma_l Upper_l H ↔ ∃ f, FiniteToOne_l f ∧ ∀ X, H X → NotThick_l (X ∘ f) := by
  constructor
  · intro u
    obtain ⟨g,v,p⟩ := (permutation_l h).mp u
    exact ⟨g,finite_fibers_l v,p⟩
  · rintro ⟨_,v,p⟩
    exact (obstruction_of_map_l v p).one_l.upper_l

theoremₛ FiniteToOne_l.comp_l {g : Plan} (u : FiniteToOne_l f) (v : FiniteToOne_l g) :
    FiniteToOne_l (f ∘ g) := by
  intro b
  obtain ⟨i,s⟩ := u b
  obtain ⟨a,t⟩ := v i
  exact ⟨a,fun _ l => s _ (t _ l)⟩

/-- 此性质沿 Katětov–Blass 归约向下保持。 -/
theoremₛ pullback_l (g : Hereditary_l G) (h : Sigma_l Upper_l G)
    (fin : FiniteToOne_l f) (map : ∀ X, H X → G (X ∘ f)) : Sigma_l Upper_l H := by
  obtain ⟨z,v,u⟩ := (finite_to_one_iff_l g).mp h
  exact (obstruction_of_map_l (H := H) (fin.comp_l v) (fun _ t => u _ (map _ t))).one_l.upper_l

end YesMetaZFC.SetTheory.Supertasks.Porosity
