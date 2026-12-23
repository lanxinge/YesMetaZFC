import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateMaps

/-! # 带谓词的共尾枝极限由根和实际坍塌唯一确定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f g P i x a b A V z h H D α β E : M.Domain}
variable {B Q T c' U G O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lev : Ra_level_d A X)
    (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include root lev empty pred

/-- 实际末端的谓词与任意节点的谓词形成同一张交换图。
这里不需要参数或截面属于最初的根。 -/
theoremₛ Itp_predicate_d.cone_l (branch : It_branch_d α T B)
    (cone : It_cone_d I ω B O G e Y S H) (my : Smem_d I e Y S) (ty : M.TransitiveSet Y)
    (ey : M.MemberSubset E Y) (zf : Rd_entry_d z f H) (cf : Ra_cofinal_d Y f)
    (direct : Ra_fin_map_d k X A Y E f) :
    ∀ i g, Rd_entry_d i g H → ∃ V D, Itp_node_d O P i V D ∧ Ra_level_d D V ∧
        Ra_cofinal_d Y g ∧ Ra_fin_map_d k V D Y E g ∧ Spred_s1_emb_d I V D Y E g := by
  have graph := tree.diagram
  haveₛ⟨β,ob,lx⟩ := lev
  intro i g ig
  have ib := (cone.domain _).mpr ⟨g,ig⟩
  have ia := branch.subset _ ib
  haveₛ⟨V,D,h,src,lv,zh,_,first⟩ := pred.node_l CM tree models root ⟨β,ob,lx⟩ empty ia
  haveₛ⟨b,U,ic,mv,tv⟩ := src.model_l Z graph models ia
  have co := cone.cofinal_l CM tree models lv branch my ig ic mv
  have next := cone.elementary _ _ _ _ _ ig ic mv.1
  have last : Ra_delta_map_d k V Y g :=
    ⟨next.1,fun {_ φ} hd hc => smap_delta_l I Z tree.omega tv ty mv my next φ hc hd⟩
  have fin := direct.factor_l Z (ja_value_closed_l K₀ ob lx) cf ey ty first last
    (fun {_ _ _} => cone.commute _ _ _ _ _ zh zf ig _ _ _)
  haveₛ⟨a,R,md⟩ := spred_exists_l I Z mv.1.2.1 src.sub
  haveₛ⟨c',S',me⟩ := spred_exists_l I Z my.1.2.1 ey
  exact ⟨V,D,src,lv,co,fin,a,R,c',S',md,me,fin.sigma1_l Z lv (lv.closed_l K₀) ty co md me⟩

end YesMetaZFC.SetTheory.LargeCardinal
