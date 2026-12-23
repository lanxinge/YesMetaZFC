import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstMovement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstDisagreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorSupport

/-! # 从末端图分歧读回两枚发生交叠的实际扩张子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R j d d' γ f g P i x y r δ A V t h H : M.Domain}
variable {D F F' u v w α χ w' E B B' J L Q T W G L' O : M.Domain}

/-- 较晚的作用发生在第一条边之后，临界点却不高于第一条边的某个生成元。
两条边都记录其在操作列中的实际位置。 -/
defₛ Itp_overlap_d (k : M.Models KP) (ω T O G R P : M.Domain) : Prop :=
  ∃ i j V D W E h d L F γ u v X A Y B g d' L' F',
    Itp_edge_d k ω T O G R P i j V D W E h d L F ∧ M.mem γ L ∧ Eg_generator_d ω V h d γ ∧
    Rd_entry_d j u T ∧ Itp_edge_d k ω T O G R P u v X A Y B g d' L' F' ∧
    (M.mem d' γ ∨ d' = γ)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
include step

theoremₛ Itp_edge_d.overlap_l (gl : M.mem γ L) (gen : Eg_generator_d ω V h d γ)
    (later : It_map_d G j t f) (le : M.mem x γ ∨ x = γ) (moved : ¬ Rd_entry_d x x f) :
    Itp_overlap_d k ω T O G R P := by
  haveₛ⟨δ,ord,succ⟩ := KP.ordinal_successor_l k (step.action.length.mem gl)
  have src y (yd : M.mem y δ) : Ep_at_d O j y := by
    apply (step.target.domain y).mp
    apply step.action.hull.low
    rcases (succ y).mp yd with yg | eq
    · exact step.action.length.transitive _ gl _ yg
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ gl
  have xd := (succ x).mpr (le.imp_right fun (eq : x = γ) _ => eq ▸ Iff.rfl)
  haveₛ⟨u,v,X,A,Y,B,g,d',L',F',ju,_,edge,dd,_⟩ := tree.first_movement_l CM models P ord src later xd moved
  exact ⟨i,j,V,D,W,E,h,d,L,F,γ,u,v,X,A,Y,B,g,d',L',F',step,gl,gen,ju,edge,
    ((succ _).mp dd).imp_right (Z.1.eq_of_same_members _ _)⟩

theoremₛ Itp_edge_d.stable_l (supp : Eg_support_d ω V h d L χ) :
    Itp_overlap_d k ω T O G R P ∨
      ∀ ⦃t f⦄, It_map_d G j t f → ∀ x, M.mem x χ → Rd_entry_d x x f := by
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro ok t f later x xc
  haveₛ⟨γ,gl,gen,le⟩ := (supp.read x).mp xc
  exact Classical.byContradiction fun moved => ok (step.overlap_l CM tree models gl gen later le moved)

omit step in
/-- 除非某条后继边跳过了一个包含其临界点的旧支撑，两张图在所有共同节点上一致。 -/
theoremₛ It_tree_d.common_l (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
    (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
    (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (between : Itp_between_d T J i) (start : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B')
    (initial : Itp_same_d i w w') :
    Itp_overlap_d k ω T O G R P ∨
      ∀ ⦃j⦄, M.mem j J → M.mem j B → M.mem j B' → Itp_same_d j w w' := by
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro ok r rj rb rb'
  apply Classical.byContradiction
  intro bad
  haveₛ⟨j,u,V,D,W,E,h,d,L,F,γ,_,_,_,_,_,_,_,_,e,gl,gen,_,_,_,_,move⟩ :=
    tree.disagreement_l CM models left right branch other diag maps ty qy between
      start ib ib' initial ⟨r,rj,rb,rb',bad⟩
  rcases move with ⟨t,f,x,_,_,later,le,no⟩ | ⟨t,f,x,_,_,later,le,no⟩ <;>
    exact ok (e.overlap_l CM tree models gl gen later le no)

end YesMetaZFC.SetTheory.LargeCardinal
