import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Crossing

/-! # 两条共尾枝之间的交替取点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω j f g i x y n z t h D u α B B' T : M.Domain}

variable {m : M.Domain}

set_predicate Itp_lone_d / itp_lone_m (B B' i) in M :=
  ⟪(i ∈ B ∧ i ∉ B') ∨ (i ∈ B' ∧ i ∉ B)⟫

set_predicate Itp_turn_d / itp_turn_m (B B' i j) in M :=
  ⟪(i ∈ B ∧ Itp_next_d(B',i,j)) ∨ (i ∈ B' ∧ Itp_next_d(B,i,j))⟫

structure Itp_alternating_d (ω α B B' f : M.Domain) : Prop where
  graph : Fn0_d ω α f
  lone : ∀ ⦃n i⦄, Rd_entry_d n i f → Itp_lone_d B B' i
  step : ∀ ⦃m n i j⦄, M.SuccessorOf n m → Rd_entry_d m i f → Rd_entry_d n j f →
    Itp_turn_d B B' i j

theoremₛ Itp_turn_d.lt_l (step : Itp_turn_d B B' i j) : M.mem i j :=
  step.elim (fun h => h.2.2.1) (fun h => h.2.2.1)

section
variable (k : M.Models KP)
variable (order : It_order_d α T) (branch : It_branch_d α T B) (other : It_branch_d α T B')
include order branch other
include k

omit branch other in
theoremₛ Itp_next_d.unique_l (sub : M.MemberSubset B α)
    (first : Itp_next_d B i j) (second : Itp_next_d B i u) : j = u := by
  rcases order.ordinal.compare_eq_l k.1 (sub _ first.1) (sub _ second.1) with eq | lt | gt
  · exact eq
  · exact (second.2.2 j lt first.1 first.2.1).elim
  · exact (first.2.2 u gt second.1 second.2.1).elim

theoremₛ It_branch_d.next_outside_l (ib : M.mem i B) (out : ¬ M.mem i B') :
    ∃ j, Itp_next_d B' i j ∧ ¬ M.mem j B := by
  haveₛ⟨t,tb,le⟩ := other.cofinal i (branch.subset _ ib)
  haveₛ⟨j,next⟩ := itp_next_l k ⟨t,tb,le.resolve_left fun eq => out (eq.symm ▸ tb)⟩
  exact ⟨j,next,fun jb => out (other.down _ _ (branch.forward_l order ib jb (.inr next.2.1)) next.1)⟩

theoremₛ Itp_lone_d.turn_l (one : Itp_lone_d B B' i) :
    ∃ j, Itp_lone_d B B' j ∧ Itp_turn_d B B' i j ∧ ∀ u, Itp_turn_d B B' i u → j = u := by
  rcases one with ⟨ib,out⟩ | ⟨ib,out⟩
  · haveₛ⟨j,next,no⟩ := branch.next_outside_l k order other ib out
    refine ⟨j,.inr ⟨next.1,no⟩,.inl ⟨ib,next⟩,?_⟩
    rintro u (⟨_,second⟩ | ⟨h,_⟩)
    · exact next.unique_l k order other.subset second
    · exact (out h).elim
  · haveₛ⟨j,next,no⟩ := other.next_outside_l k order branch ib out
    refine ⟨j,.inl ⟨next.1,no⟩,.inr ⟨ib,next⟩,?_⟩
    rintro u (⟨h,_⟩ | ⟨_,second⟩)
    · exact (out h).elim
    · exact next.unique_l k order branch.subset second
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (order : It_order_d α T) (branch : It_branch_d α T B) (other : It_branch_d α T B')
include order branch other
variable (hw : M.IsOmega ω)
include Z hw

/-- 在对称差上交替取另一条枝的最小严格上界。内部自然数可以非标准。 -/
theoremₛ Itp_lone_d.iterate_l (initial : Itp_lone_d B B' i) :
    ∃ f, Itp_alternating_d ω α B B' f ∧ ∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z i f := by
  letₛ D := ⟪x ∈ α | Itp_lone_d(B,B',x)⟫ with cut
  have low x (one : Itp_lone_d B B' x) := one.elim (fun h => branch.subset _ h.1)
    (fun h => other.subset _ h.1)
  obtainₛ (point) g,fn,read := ⟪x ∈ D ↦ y ∈ D | Itp_turn_d(B,B',x,y)⟫ using I
  case value =>
    intro x xd
    haveₛ⟨y,one,hit,unique⟩ := ((cut x).mp xd).2.turn_l k order branch other
    exact ⟨y,(cut y).mpr ⟨low _ one,one⟩,hit,unique⟩
  haveₛ⟨f,graph,start,next⟩ := ZFC.iterate_l I Z hw fn ((cut i).mpr ⟨low _ initial,initial⟩)
  exact ⟨f,⟨(fn0_of_function_l k graph).mono_target_l (fun _ h => ((cut _).mp h).1),
    fun {_ _} h => ((cut _).mp (graph.output_mem_of_pairMember h)).2,
    fun {_ _ _ _} su mx ny => ((read _ _).mp (next _ _ _ _ su mx ny)).2⟩,start⟩

end YesMetaZFC.SetTheory.LargeCardinal
