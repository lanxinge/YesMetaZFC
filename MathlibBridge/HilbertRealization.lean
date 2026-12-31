import HilbertSmallGroups

/-! # 沿相容选择精确实现目标，所有副本的每一项恰好使用一次 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

theorem origin {v : Bank} (b : Bounded v) :
    ∃ π : ℕ → Entry, Settles v π 0 := by
  have eq : packetSum (finite_dest noneOn) (entries v) = fun _ => 0 := by
    funext k
    rcases k with ⟨q,_|⟨d,i⟩⟩
    · rw [sum_initial]; rfl
    exact sum_rest _ _ _ _ _
  have zero : HasSum (packetSum (finite_dest noneOn) (entries v)) 0 := by
    rw [eq]; exact hasSum_zero
  obtain ⟨π,a,c⟩ := by_packets (finite_dest noneOn) (groups_shrink sparse_none b) zero
  exact ⟨π,a,c⟩

theorem realize_row {v : Bank} (b : Bounded v) (p : Baire) {y : Room}
    (h : HasSum (fun d => showPublic (v (d,p d))) y) :
    ∃ π : ℕ → Entry, Settles v π y := by
  let k : ℕ → Key := fun d => ((d,p d),none)
  let g := packetSum (finite_dest (oneOn p)) (entries v)
  have inj : Function.Injective k := fun _ _ e => congrArg (fun j => j.1.1) e
  have sub (j : Key) (z : j ∉ Set.range k) : g j = 0 := by
    rcases j with ⟨⟨d,i⟩,_|⟨m,r⟩⟩
    · have ne : i ≠ p d := fun e => z ⟨d,by rw [e]⟩
      simp [g,sum_initial,oneOn,ne]
    exact sum_rest _ _ _ _ _
  have total : HasSum g y := by
    rw [← inj.hasSum_iff sub]
    simpa only [Function.comp_def,g,k,sum_initial,oneOn,decide_true,ite_true] using h
  obtain ⟨π,a,c⟩ := by_packets (finite_dest (oneOn p)) (groups_shrink (sparse_one p) b) total
  exact ⟨π,a,c⟩

theorem matched_sum {v : Table} {p x : Baire} (h : Coherent v p)
    (e : ∀ d, v.payload d (p d) = rho (x d)) :
    HasSum (fun d => showPublic (v.wire (d,p d))) (target x) := by
  let g (d : ℕ) := showPublic (link d (v.label d (p d)))
  let f (d : ℕ) := showPublic (v.prev d (p d))
  have t : HasSum g (∑' d, g d) := by
    apply Summable.hasSum
    exact Summable.of_norm_bounded weight_summable fun d => by
      unfold g
      rw [norm_show]
      exact norm_link _ (v.tags _ _)
  have offset : HasSum f (∑' d, g d) := by
    have matchUp : (fun d => f (d+1)) = g := by
      funext d
      simp only [f,g,Table.prev,h d]
    have s : HasSum (fun d => f (d+1)) (∑' d, g d) := matchUp.symm ▸ t
    simpa [f,Table.prev] using (hasSum_nat_add_iff 1).mp s
  have terms : (fun d => showPublic (v.wire (d,p d))) =
      (fun d => emit x d + g d - f d) := by
    funext d
    simp only [Table.wire,map_sub,map_add,e,g,f,emit]
  rw [terms]
  have y : HasSum (emit x) (target x) := (emits x).hasSum
  simpa only [add_sub_cancel_right] using (y.add t).sub offset

theorem realizes {F : Baire → Baire} (h : Continuous F) (x : Baire) :
    ∃ π : ℕ → Entry, Settles (book F).wire π (target (F x)) :=
  let ⟨p,v,w⟩ := choose_codes h x
  realize_row (book F).bound p (matched_sum v w)

theorem affine_read {F : Baire → Baire} (h : Continuous F) :
    {y | ∃ π, Settles (book F).wire π y} ∩ {y | Slice y} =
      target '' Set.range F := by
  ext y
  constructor
  · rintro ⟨⟨π,k⟩,m⟩
    exact necessary h k m
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨realizes h x,target_slice _⟩

end
end YesMetaZFC.HilbertRange
