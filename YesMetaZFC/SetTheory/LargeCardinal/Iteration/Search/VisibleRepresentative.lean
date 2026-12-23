import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleFixed

/-! # 任给良基部分的值，充分晚的边都能从前驱读到一份代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c R S j f g i x a b r A V q u α B s T W G : M.Domain}
variable {O : M.Domain}

/-- 空参数的截面总能直接计算。对非空参数，r 以上的每条枝边均能从起点读取 A。 -/
def Itv_ready_d (B T q f A r : M.Domain) : Prop :=
  ∀ ⦃j i⦄, M.mem j B → M.mem r j → It_pred_d T i j →
    (∀ x, ¬ M.mem x A) ∨ ∃ a, Itv_value_d q f i a A

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (graph : It_diagram_d I ω α T O G) (view : Itv_branch_d T O G B Y q f)
include graph view

theoremₛ Itv_branch_d.ready_l (branch : It_branch_d α T B) (ay : M.mem A Y) :
    ∃ r, M.mem r α ∧ Itv_ready_d B T q f A r := by
  have rep : ∃ r x, Itv_value_d q f r x A := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,sys,lim,seg⟩ := view
    haveₛ⟨u,uv,ua⟩ := seg.iso.onto _ ay
    haveₛ⟨s,su⟩ := (lim.range _).mp (seg.sub _ uv)
    haveₛ⟨r,x,_,key,_⟩ := (sys.tags.nodes _).mp (lim.projection.bound_l su).1
    exact ⟨r,x,s,u,key,su,ua⟩
  haveₛ⟨r,x,value⟩ := rep
  obtain ⟨rb,⟨c,V,R,rc,key,xv⟩,_⟩ := view.at_l value
  have ra := branch.subset r rb
  refine ⟨r,ra,?_⟩
  intro j i jb rj pred
  have order := graph.order
  have ia := order.ordinal.transitive _ (branch.subset _ jb) _ pred.1
  have ib := branch.down _ _ ((pred.2 i).mpr (.inr (order.refl _ ia))) jb
  have ri := ((pred.2 r).mp (branch.forward_l order rb jb (.inr rj))).resolve_left
    fun eq => KP.mem_irrefl_d k _ (eq ▸ rj)
  haveₛ⟨g,rg⟩ := graph.map_l Z ri
  haveₛ⟨_,_,mv⟩ := graph.models _ _ rc
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mv.1
  haveₛ⟨b,W,S,ib',mw⟩ := graph.model_l Z ia
  haveₛ⟨a,_,xa⟩ := (graph.elementary _ _ _ _ _ _ _ _ _ rg rc ib' mv mw).1.1.2.2 _ xv
  exact .inr ⟨a,(view.along_l Z graph rb ib rg xa).mp value⟩

omit graph view in
theoremₛ Itv_ready_d.later_l (order : It_order_d α T) (branch : It_branch_d α T B)
    (ready : Itv_ready_d B T q f A r) (le : r = u ∨ M.mem r u) : Itv_ready_d B T q f A u := by
  intro j i jb uj pred
  have rj := le.elim (fun eq => eq.symm ▸ uj)
    ((order.ordinal.mem (branch.subset _ jb)).transitive u uj _)
  exact ready jb rj pred

end YesMetaZFC.SetTheory.LargeCardinal
