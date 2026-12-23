import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.OriginalLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.Representative

/-! # 将共尾尾段识别出的良基部分放回整条枝
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y e R S j f P i x y a b r A V z t h H D F q : M.Domain}
variable {p u v α B C J L Q T U W G π q' O K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 把尾段的商投影延伸到整条枝。先取整枝的规范商，再由两个尾段投影
在同一名字上取值的规则构造同构。无需对商关系假定良基性。 -/
theoremₛ It_system_d.extend_limit_l (full : It_system_d B L O G A p h t)
    (tail : It_system_d U K O G X π F r) (sub : M.MemberSubset U B)
    (co : ∀ i, M.mem i B → ∃ j, M.mem j U ∧ Rd_entry_d i j L) (lim : Di_limit_d X π F r q C S) :
    ∃ q', Di_limit_d A p h t q' C S ∧ ∀ x y, Rd_entry_d x y q → Rd_entry_d x y q' := by
  haveₛ⟨b,D,R,whole,_⟩ := di_canonical_limit_l k full.system
  haveₛ⟨u,part,cut⟩ := full.cofinal_limit_l tail sub k whole co
  haveₛ⟨e,bij,match',atom⟩ := part.iso_l Z tail.system lim
  haveₛ⟨q',comp⟩ := cp0_exists_l k whole.projection (fn0_of_function_l k bij.1.1)
  have read x y := comp.entry_l whole.projection (fn0_of_function_l k bij.1.1) (x := x) (z := y)
  refine ⟨q',di_limit_iso_l k whole bij comp.1 (fun x y => (read x y).trans ?_)
    ⟨lim.graph,lim.bounded⟩ atom,?_⟩
  · exact (and_iff_right_of_imp fun h => h.elim fun _ e => (whole.projection.bound_l e.1).1).symm
  intro x y xy
  haveₛ⟨a,_,xa⟩ := part.projection.2.1 _ (lim.projection.bound_l xy).1
  exact (read x y).mpr ⟨a,((cut _ _).mp xa).2,match' _ _ _ xa xy⟩

/-- 只读商中向下封闭的部分。其余部分允许非良基。 -/
structure Itv_segment_d (C S V Y f : M.Domain) : Prop where
  sub : M.MemberSubset V C
  down : ∀ ⦃u v⦄, Rd_entry_d u v S → M.mem v V → M.mem u V
  iso : Wc_iso_d V S Y f

def Itv_branch_d (T O G B Y q f : M.Domain) : Prop :=
  ∃ K X π F r C S V, (∀ u v, Rd_entry_d u v K ↔ M.mem u B ∧ M.mem v B ∧ Rd_entry_d u v T) ∧
    It_system_d B K O G X π F r ∧ Di_limit_d X π F r q C S ∧ Itv_segment_d C S V Y f

theoremₛ Itb_match_d.visible_l (diag : It_rel_diagram_d I α T O G)
    (ans : Itb_match_d α T J O G A Y P Q L H B) :
    ∃ q f, Itv_branch_d T O G B Y q f := by
  haveₛ⟨branch,U,K,X,π,F,r,q,C,S,V,f,cut,sys,cf,lim,seg⟩ := ans
  haveₛ⟨W,order,ord⟩ := branch.order_l k diag.order
  haveₛ⟨D,p,h,t,full⟩ := diag.links_l.system_l k order branch.subset
    (fun i j => (ord _ _).trans (and_congr_right fun _ =>
      and_congr_right fun _ => (diag.edge_l k _ _).symm))
  have sub : M.MemberSubset U B := fun _ h => ((cut.nodes _).mp h).2
  have co i (ib : M.mem i B) : ∃ j, M.mem j U ∧ Rd_entry_d i j W := by
    haveₛ⟨x,j,xj,le⟩ := cf i (branch.subset _ ib)
    have ju := (sys.tags.projection.bound_l xj).2
    have jb := sub _ ju
    exact ⟨j,ju,(ord _ _).mpr ⟨ib,jb,branch.forward_l diag.order ib jb le⟩⟩
  haveₛ⟨q',all,_⟩ := full.extend_limit_l Z sys sub co lim
  exact ⟨q',f,W,D,p,h,t,C,S,V,ord,full,all,seg.sub,seg.down,seg.iso⟩

end YesMetaZFC.SetTheory.LargeCardinal
