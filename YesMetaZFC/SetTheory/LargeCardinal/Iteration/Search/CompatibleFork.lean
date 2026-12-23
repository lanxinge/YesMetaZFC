import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Fork
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Overlap
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorSupport

/-! # 在最后共同节点比较两条活动边

先认回分叉前的公共图。若后续各步均未动用旧支撑，
则这两枚扩张子有相同临界点，且在较小支撑上相容。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d d' f f' g g' P i x a b r δ A V n t : M.Domain}
variable {h H D F F' p u w α χ μ w' E E' B B' J L Q s T W G : M.Domain}
variable {W' h' L' O : M.Domain}

section
theoremₛ Itp_last_d.source_l (last : Itp_last_d T J O G A Y P Q H B i V D g) :
    Itp_node_d O P i V D ∧ Fn0_d V Y g := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,leg⟩ := last
  exact ⟨leg.source,leg.graph⟩

theoremₛ Itp_same_d.shared_l (k : M.Models KP)
    (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
    (ii : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B') (src : Itp_node_d O P i V D)
    (same : Itp_same_d i w w') :
    ∃ g, Itp_last_d T J O G A Y P Q H B i V D g ∧ Itp_last_d T J O G A Y P Q H B' i V D g := by
  haveₛ⟨g,one,line⟩ := left.row_l k ii ib src
  haveₛ⟨g',two,line'⟩ := right.row_l k ii ib' src
  suffices eq : g = g' from ⟨g,one,eq.symm ▸ two⟩
  apply one.source_l.2.ext_l k.1 two.source_l.2
  intro x xv
  haveₛ⟨s,tag⟩ := (kp_pair_l k).total i x
  haveₛ⟨a,_,xa⟩ := one.source_l.2.2.1 _ xv
  haveₛ⟨b,_,xb⟩ := two.source_l.2.2.1 _ xv
  obtain rfl := same x s a b tag ((line xv tag _).mp xa) ((line' xv tag _).mp xb)
  exact ⟨a,xa,xb⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
include diag maps ty qy

theoremₛ Itp_edge_d.factor_l (last : Itp_last_d T J O G A Y P Q H B i V D g)
    (jb : M.mem j B) (jj : M.mem j J) (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) :
    Itp_overlap_d k ω T O G R P ∨ ∃ f χ, Eg_factor_d k ω V W Y h d L F f g χ := by
  haveₛ⟨χ,supp,_⟩ := step.action.support_l Z tree.omega
  rcases step.stable_l CM tree models supp with bad | ok
  · exact .inl bad
  haveₛ⟨W',E',f,next,_,comp⟩ := last.later_l k diag maps jb jj step.map
  obtain ⟨rfl,rfl⟩ := step.target.unique_l k next.source_l.1
  have out := (next.elementary_l k diag maps qy).bounded_l k step.action.target ty
  exact .inr ⟨f,χ,step.action,supp,out,comp,
    next.fixed_l k diag maps supp.ordinal.transitive (fun {_ _} _ _ e => ok e)⟩

end

section
/-- 同一前驱的不同出边。两行临界点相同，较小支撑上的所有测试相同，
而且两份超幂都真实地分解了公共图。 -/
defₛ Itp_repeat_d (k : M.Models KP) (ω T O G R P : M.Domain) : Prop :=
  ∃ i j u V D W E h d L F W' E' h' L' F' χ δ Y g f f', M.mem j u ∧
    Itp_edge_d k ω T O G R P i j V D W E h d L F ∧ Itp_edge_d k ω T O G R P i u V D W' E' h' d L' F' ∧
    Eg_factor_d k ω V W Y h d L F f g χ ∧ Eg_factor_d k ω V W' Y h' d L' F' f' g δ ∧
    Eg_compatible_d ω V χ δ F F'

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
include diag maps ty qy
variable (ans : Itb_match_d α T J O G A Y P Q A H B) (other : Itb_match_d α T J O G A Y P Q A H B')
include ans other

/-- 在最后共同节点分别沿两枝取复合图的分解。 -/
theoremₛ Itp_fork_d.compatible_l
    (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
    (fork : Itp_fork_d T B B' r j u) (between : Itp_between_d T J i)
    (ir : Rd_entry_d i r T) (same : Itp_same_d r w w') :
    Itp_overlap_d k ω T O G R P ∨ Itp_pad_fork_d k ω T O G R P ∨ Itp_repeat_d k ω T O G R P := by
  have order := tree.diagram.order
  rcases fork.edges_l CM tree models P ans.1 other.1 with
    pad | ⟨V,D,W,E,h,d,L,F,W',E',h',d',L',F',step,step'⟩
  · exact .inr (.inl pad)
  have rj := ans.above_l order between fork.left ir
  have jj := ans.above_l order between fork.first.1
    (order.trans _ _ _ ir (tree.diagram.map_bound_l Z step.map))
  have uj := other.above_l order between fork.second.1
    (order.trans _ _ _ ir (tree.diagram.map_bound_l Z step'.map))
  haveₛ⟨g,one,two⟩ := same.shared_l k left right rj fork.left fork.right step.source
  rcases step.factor_l CM tree models diag maps ty qy one fork.first.1 jj with bad | ⟨f,χ,a⟩
  · exact .inl bad
  rcases step'.factor_l CM tree models diag maps ty qy two fork.second.1 uj with bad | ⟨f',δ,b⟩
  · exact .inl bad
  obtain ⟨rfl,compatible⟩ := a.compatible_l Z tree.omega b
  right
  right
  rcases order.ordinal.compare_eq_l Z.1 (diag.sub _ jj) (diag.sub _ uj) with eq | ju | uj
  · exact (fork.different eq).elim
  · exact ⟨r,j,u,V,D,W,E,h,d,L,F,W',E',h',L',F',χ,δ,Y,g,f,f',ju,step,step',a,b,compatible⟩
  · haveₛ⟨μ,eq,sub,sub',test⟩ := compatible
    exact ⟨r,u,j,V,D,W',E',h',d,L',F',W,E,h,L,F,δ,χ,Y,g,f',f,uj,step',step,b,a,
      μ,eq.symm,sub',sub,fun n nw t ok x xv => (test n nw t ok x xv).symm⟩

omit ty in
theoremₛ Itb_match_d.collision_l (rows : It_rows_d J O G A p h t)
    (target : Ra_level_d Q Y) (tr : M.TransitiveSet E) (gen : Ra_generated_d k ω D V E a)
    (fix : ∀ ⦃j h⦄, M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
    (between : Itp_between_d T J i) (start : M.mem i J) (src : Itp_node_d O P i V D)
    (av : M.mem a V) (by' : M.mem b Y) (tag : KPair_d M s i a) (mark : Rd_entry_d s b H)
    (ne : B ≠ B') :
    Itp_overlap_d k ω T O G R P ∨ Itp_pad_fork_d k ω T O G R P ∨ Itp_repeat_d k ω T O G R P := by
  have ty := target.elim fun _ w => ja_value_trans_l (ZF.models_kpi_l Z) w.2
  haveₛ⟨w,left⟩ := ans.eval_l k rows
  haveₛ⟨w',right⟩ := other.eval_l k rows
  obtain ⟨ib,ib',initial⟩ := left.root_l right Z tree.omega diag maps target qy tr gen fix
    start src av by' tag mark rows
  rcases tree.common_l CM models diag maps ty qy left right ans.1 other.1 between start ib ib' initial
    with bad | same
  · exact .inl bad
  have order := tree.diagram.order
  haveₛ⟨r,j,u,fork⟩ := ans.1.fork_l k order other.1 ne
  have ir := fork.last i ib ib'
  have rr := ans.above_l order between fork.left ir
  exact fork.compatible_l CM tree models diag maps ty qy ans other left right between ir
    (same rr fork.left fork.right)

end

end YesMetaZFC.SetTheory.LargeCardinal
