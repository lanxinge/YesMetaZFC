import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HistoryPresence

/-! # 固定坐标传到任意良基分支极限
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d g i x y a b r V z h H D u α B : M.Domain}
variable {Q T c' W G R' O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (branch : It_branch_d α T B) (cone : It_cone_d I ω B O G e Y S H)
    (my : Smem_d I e Y S) (ty : M.TransitiveSet Y)
include branch cone my ty

/-- 命中行之后，每张极限腿固定整段 d+1。把任一代表送到两个站
的共同后继，后继图中固定点的全部前驱也由原站的固定点给出。 -/
theoremₛ Itp_reach_d.cone_l (hit : Itp_reach_d ω T O G R r d) (od : M.IsOrdinal d)
    (ri : M.mem r i) (ib : M.mem i B) (ig : Rd_entry_d i g H) :
    Rd_entry_d d d g ∧ ∀ x, M.mem x d → Rd_entry_d x x g := by
  have graph := tree.diagram
  haveₛ⟨b,bi⟩ := (graph.model_domain i).mp (branch.subset _ ib)
  haveₛ⟨V,Q,mv,tv⟩ := models _ _ bi
  haveₛ⟨D,oD,succ⟩ := KP.ordinal_successor_l k od
  have low x (xd : M.mem x D) : Itp_reach_d ω T O G R r x :=
    ((succ x).mp xd).elim (fun h => hit.lower_l CM tree models h)
      (fun h => (Z.1.eq_of_same_members _ _ h).symm ▸ hit)
  suffices fixed : ∀ x, M.mem x D → Rd_entry_d x x g from
    ⟨fixed _ succ.predecessor_mem,fun _ h => fixed _ ((succ _).mpr (.inl h))⟩
  refine cone.fixed_l Z tree.omega graph branch bi mv.1 my ty ?_ _ ig
  intro j jb
  haveₛ⟨u,⟨_,ub,ju⟩,_,_,iu⟩ := branch.front_directed_l Z graph.order j i
    (branch.subset _ jb) (branch.subset _ ib)
  haveₛ⟨h,edge⟩ := graph.map_l Z (branch.forward_l graph.order ib ub iu)
  haveₛ⟨c',uc⟩ := (graph.model_domain _).mp (branch.subset _ ub)
  haveₛ⟨W,R',mw,tw⟩ := models _ _ uc
  have fix x xd := (low x xd).fixed_l CM tree models sel (ordered.strict_l Z tree) ri edge
  have fn := (graph.elementary _ _ _ _ _ _ _ _ _ edge bi uc mv.1 mw.1).1.1
  refine ⟨u,h,c',W,R',ub,branch.forward_l graph.order jb ub ju,edge,uc,mw.1,oD.transitive,
    fun x xd => ⟨x,fix x xd⟩,?_⟩
  intro x y xd xy z
  have eq : y = x := fn.1.2 _ _ _ xy (fix _ xd)
  subst y
  refine (mw.2 z x).trans ?_
  have xw := fn.output_mem_of_pairMember (fix _ xd)
  constructor
  · rintro ⟨_,_,zx⟩
    exact ⟨z,zx,fix _ (oD.transitive _ xd _ zx)⟩
  rintro ⟨a,ax,az⟩
  obtain rfl := fn.1.2 _ _ _ az (fix _ (oD.transitive _ xd _ ax))
  exact ⟨tw _ xw _ ax,xw,ax⟩

end YesMetaZFC.SetTheory.LargeCardinal
