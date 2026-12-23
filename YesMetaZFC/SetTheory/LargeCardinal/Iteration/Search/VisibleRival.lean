import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleTarget
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Return
import YesMetaZFC.SetTheory.TransitiveClosureImage

/-! # 未回收枝的逐参数竞争枝
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω Y c R f x A V z h q α B B' J T W G N O K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : It_tree_d Z ω c α T O G R)
include tree
variable (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (an : M.mem α N) (tn : M.mem T N) (on : M.mem O N) (gn : M.mem G N)
include tr l solve an tn on gn

/-- 若给定枝未被收回，对壳和末模型的任一公共参数，另有一条不同的枝
也看见这个参数。每次只匹配一个传递闭包，允许竞争枝依赖所取的参数。 -/
theoremₛ Itv_branch_d.rival_l (branch : It_branch_d α T B)
    (view : Itv_branch_d T O G B Y q f) (miss : ¬ M.mem B N) (xn : M.mem x N) (xy : M.mem x Y) :
    ∃ W A z B', Tc_d x W ∧ M.mem W N ∧ B ≠ B' ∧
      Itb_match_d α T α O G A W z z z z B ∧ Itb_match_d α T α O G A W z z z z B' := by
  have graph := tree.diagram
  have ty : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,seg⟩ := view
    exact seg.iso.transitive
  let V := rt_model_l N ne
  have native := rt_model_kpi_l Z tr ne l
  haveₛ⟨W,tc⟩ := KPi.tc_exists_l native ⟨x,xn⟩
  have tw : Tc_d x W.val := tc.image_l native K (Subtype.val : V.Domain → M.Domain)
    (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne)
  haveₛ⟨z,zero,_⟩ := tree.omega.1.1
  have zn := tr _ an _ ((graph.model_domain _).mpr ⟨c,tree.root _ zero⟩)
  haveₛ⟨A,_,_,_,rows⟩ := it_rows_l k α O G
  have ans := view.target_l Z graph branch tw.1 (tw.2.2 _ ty xy) zero A
  have diag := (graph.atomic_l Z tree.omega).tail_l k (J := α) (fun _ h => h)
  have no : ¬ ∀ B', Itb_match_d α T α O G A W.val z z z z B' → B' = B := fun only =>
    miss (ans.return_l k tr ne l solve diag an tn an on gn rows.tags tw.1 W.property zn zn zn zn only)
  obtain ⟨B',fail⟩ := Classical.not_forall.mp no
  obtain ⟨other,diff⟩ := Classical.not_imp.mp fail
  exact ⟨W.val,A,z,B',tw,W.property,Ne.symm diff,ans,other⟩

end YesMetaZFC.SetTheory.LargeCardinal
