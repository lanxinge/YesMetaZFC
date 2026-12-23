import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 共尾枝上越过任意给定序数的第一条边
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {j i x a b r t h D p u v α B B' T ξ : M.Domain}

set_predicate Itp_next_d / itp_next_m (B i j) in M :=
  ⟪j ∈ B ∧ i ∈ j ∧ ∀ x ∈ j, x ∈ B → i ∉ x⟫

variable (k : M.Models KP) (order : It_order_d α T) (branch : It_branch_d α T B)
include k order branch

omit order branch in
theoremₛ itp_next_l (later : ∃ j, M.mem j B ∧ M.mem i j) : ∃ j, Itp_next_d B i j := by
  letₛ D := ⟪j ∈ B | i ∈ j⟫ via₀ k with read
  haveₛ⟨x,hx⟩ := later
  haveₛ⟨j,jd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨x,(read _).mpr hx⟩
  obtain ⟨jb,ij⟩ := (read _).mp jd
  exact ⟨j,jb,ij,fun u uj ub iu => min _ ((read _).mpr ⟨ub,iu⟩) uj⟩

/-- 从树枝外跨过 i 时，前驱严格小于 i。从树枝上的 i 出发时，前驱恰为 i。 -/
theoremₛ Itp_next_d.crossing_l (next : Itp_next_d B i j) :
    ∃ ξ p, M.SuccessorOf j ξ ∧ It_pred_d T p j ∧ M.mem p B ∧
      (p = i ∨ M.mem p i) ∧ (M.mem i B → p = i) := by
  obtain ⟨jb,ij,min⟩ := next
  have ja := branch.subset _ jb
  have oj := order.ordinal.mem ja
  rcases oj.classify k.1 with empty | ⟨ξ,_,succ⟩ | lim
  · exact (empty _ ij).elim
  · haveₛ⟨p,pred⟩ := order.predecessor _ _ ja succ
    have pa := order.ordinal.transitive _ ja _ pred.1
    have pb := branch.down _ _ ((pred.2 p).mpr (.inr (order.refl _ pa))) jb
    have small := (KP.ordinal_trichotomy_l k (oj.mem pred.1) (oj.mem ij)).imp_right
      fun h => h.resolve_right (min _ pred.1 pb)
    refine ⟨ξ,p,succ,pred,pb,small,?_⟩
    intro ib
    have ip := ((pred.2 _).mp (branch.forward_l order ib jb (.inr ij))).resolve_left
      fun eq => KP.mem_irrefl_d k j (eq ▸ ij)
    rcases order.forward _ _ ip with eq | lt
    · exact eq.symm
    · exact (min p pred.1 pb lt).elim
  · haveₛ⟨v,vj,iv⟩ := lim.2.2 i ij
    haveₛ⟨u,uj,prev,le⟩ := order.cofinal j ja lim v vj
    apply (min u uj (branch.down _ _ prev jb) _).elim
    rcases le with rfl | vu
    · exact iv
    · exact (oj.mem uj).transitive _ vu _ iv

theoremₛ Itp_next_d.child_l (next : Itp_next_d B i j) (ib : M.mem i B) :
    It_pred_d T i j ∧ ∃ ξ, M.SuccessorOf j ξ := by
  haveₛ⟨ξ,p,succ,pred,_,_,eq⟩ := next.crossing_l k order branch
  exact ⟨eq ib ▸ pred,ξ,succ⟩

/-- 最后共同节点及其两侧紧接的后继。 -/
structure Itp_fork_d (T B B' i j u : M.Domain) : Prop where
  left : M.mem i B
  right : M.mem i B'
  first : Itp_next_d B i j
  second : Itp_next_d B' i u
  different : j ≠ u
  last : ∀ r, M.mem r B → M.mem r B' → Rd_entry_d r i T

variable (other : It_branch_d α T B')
include other

private theoremₛ It_branch_d.missing_l (xb : M.mem x B) (out : ¬ M.mem x B')
    (low : ∀ v, M.mem v x → M.mem v B' → M.mem v B) : ∃ i j u, Itp_fork_d T B B' i j u := by
  haveₛ⟨t,tb,le⟩ := other.cofinal x (branch.subset _ xb)
  haveₛ⟨u,next⟩ := itp_next_l k ⟨t,tb,le.resolve_left fun eq => out (eq.symm ▸ tb)⟩
  haveₛ⟨_,i,_,pred,ib',small,_⟩ := next.crossing_l k order other
  have ix := small.resolve_left fun eq => out (eq ▸ ib')
  have ib := low i ix ib'
  haveₛ⟨j,first⟩ := itp_next_l k ⟨x,xb,ix⟩
  have second : Itp_next_d B' i u := by
    refine ⟨next.1,pred.1,?_⟩
    intro v vu vb iv
    have vi := ((pred.2 _).mp (other.forward_l order vb next.1 (.inr vu))).resolve_left
      fun eq => KP.mem_irrefl_d k u (eq ▸ vu)
    rcases order.forward _ _ vi with rfl | lt
    · exact KP.mem_irrefl_d k _ iv
    · exact KP.mem_irrefl_d k v ((order.ordinal.mem (other.subset _ vb)).transitive _ iv _ lt)
  refine ⟨i,j,u,ib,ib',first,second,fun eq => first.2.2 x (eq.symm ▸ next.2.1) xb ix,?_⟩
  intro r rb rb'
  have rx := (branch.chain _ _ rb xb).resolve_right fun xr => out (other.down _ _ xr rb')
  have lt := (order.forward _ _ rx).resolve_left fun eq => out (eq ▸ rb')
  have ru := (order.ordinal.mem (other.subset _ next.1)).transitive _ next.2.1 _ lt
  exact ((pred.2 _).mp (other.forward_l order rb' next.1 (.inr ru))).resolve_left
    fun eq => KP.mem_irrefl_d k u (eq ▸ ru)

/-- 只用 KP 取两枝对称差的最小元。跨越它的另一枝给出最后共同节点。 -/
theoremₛ It_branch_d.fork_l (ne : B ≠ B') : ∃ i j u, Itp_fork_d T B B' i j u := by
  letₛ D := ⟪x ∈ α | ¬ (x ∈ B ↔ x ∈ B')⟫ via₀ k with cut
  have nonempty : ∃ x, M.mem x D := by
    apply Classical.byContradiction
    intro empty
    apply ne
    apply k.1.eq_of_same_members
    intro x
    by_cases xa : M.mem x α
    · exact Classical.byContradiction fun diff => empty ⟨x,(cut _).mpr ⟨xa,diff⟩⟩
    exact iff_of_false (mt (branch.subset _) xa) (mt (other.subset _) xa)
  haveₛ⟨x,xd,min⟩ := KP.mem_minimal_exists_d k nonempty
  obtain ⟨xa,diff⟩ := (cut x).mp xd
  have low v (vx : M.mem v x) : M.mem v B ↔ M.mem v B' :=
    Classical.byContradiction fun miss => min v ((cut _).mpr
      ⟨order.ordinal.transitive _ xa _ vx,miss⟩) vx
  by_cases xb : M.mem x B
  · exact branch.missing_l k order other xb (fun h => diff (iff_of_true xb h)) fun v vx => (low v vx).mpr
  have xb' : M.mem x B' := Classical.byContradiction fun h => diff (iff_of_false xb h)
  haveₛ⟨i,j,u,h⟩ := other.missing_l k order branch xb' xb fun v vx => (low v vx).mp
  exact ⟨i,u,j,h.right,h.left,h.second,h.first,Ne.symm h.different,fun r a b => h.last r b a⟩

end YesMetaZFC.SetTheory.LargeCardinal
