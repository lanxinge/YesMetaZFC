import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AlternatingCofinal
import YesMetaZFC.SetTheory.Card.Cofinality.StepSequence

/-! # 两条不同共尾枝迫使树长的共尾度为 ω
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e j f i x y r n z h D p α B B' T ξ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (order : It_order_d α T) (branch : It_branch_d α T B) (other : It_branch_d α T B')
include order branch other
variable (hw : M.IsOmega ω)
include Z hw

/-- 可将交错序列的第一项安排在指定分支，并超过任意预先给定的界。 -/
theoremₛ It_branch_d.alternate_l (ne : B ≠ B') (ra : M.mem r α) :
    ∃ f i ξ, Itp_alternating_d ω α B B' f ∧ M.IsCofinalOrdinalSequence I f ω α ∧
      M.mem i B ∧ M.mem r i ∧ M.SuccessorOf i ξ ∧
      (∃ y, Itp_lone_d B B' y ∧ Itp_turn_d B B' y i) ∧ ∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z i f := by
  haveₛ⟨p,j,_,fork⟩ := branch.fork_l k order other ne
  have jb := fork.first.1
  haveₛ⟨x,⟨_,xb,jx⟩,_,_,rx⟩ := branch.front_directed_l Z order j r (branch.subset _ jb) ra
  have out : ¬ M.mem x B' := by
    intro above
    have jp := fork.last j jb (other.down _ _ (branch.forward_l order jb xb jx) above)
    have pj := fork.first.2.1
    rcases order.forward _ _ jp with eq | lt
    · exact KP.mem_irrefl_d k _ (eq ▸ pj)
    · exact KP.mem_irrefl_d k _ ((order.ordinal.mem (branch.subset _ jb)).transitive _ pj _ lt)
  haveₛ⟨y,next,no⟩ := branch.next_outside_l k order other xb out
  haveₛ⟨i,last,miss⟩ := other.next_outside_l k order branch next.1 no
  haveₛ⟨ξ,_,succ,_⟩ := last.crossing_l k order branch
  have lone : Itp_lone_d B B' i := .inl ⟨last.1,miss⟩
  haveₛ⟨f,seq,start⟩ := lone.iterate_l Z order branch other hw
  have cf := ZF.cofinal_steps_l I Z hw order.ordinal (fn0_function_l k seq.graph)
    (fun {_ _ _ _} sr a b => (seq.step sr a b).lt_l)
    (fun {_} h => seq.cofinal_l Z hw order branch other h)
  have oi := order.ordinal.mem (branch.subset _ last.1)
  have xi := oi.transitive _ last.2.1 _ next.2.1
  exact ⟨f,i,ξ,seq,cf,last.1,
    rx.elim (fun e => e.symm ▸ xi) (oi.transitive _ xi _),succ,⟨y,.inr ⟨next.1,no⟩,.inr ⟨next.1,last⟩⟩,start⟩

theoremₛ It_branch_d.two_cf_l (ne : B ≠ B') : M.IsCofinality I ω α := by
  haveₛ⟨i,_,_,fork⟩ := branch.fork_l k order other ne
  haveₛ⟨f,_,_,_,co,_⟩ := branch.alternate_l Z order other hw ne (branch.subset _ fork.left)
  exact (ZF.cf_omega_iff_l I Z hw).mpr ⟨f,co⟩

end YesMetaZFC.SetTheory.LargeCardinal
