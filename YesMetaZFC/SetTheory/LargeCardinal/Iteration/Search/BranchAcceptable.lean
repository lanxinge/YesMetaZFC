import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchEnd
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CofinalCone
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AcceptableTree

/-! # 可接受根在良基枝极限中的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S γ g P i x A z H α β B Q T G O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (last : It_end_d Z ω α T O G B e Y S H)
include last
local_alias "kp" => ZF.models_kpi_l Z

/-- 从根到实际末模型的共尾图同时给出末端谓词、Jensen 层号和可接受性。 -/
theoremₛ It_end_d.acceptable_l (empty : ∀ x, ¬ M.mem x z) :
    ∃ g P γ, Rd_entry_d z g H ∧ Ra_cofinal_d Y g ∧ Ra_fin_map_d k X A Y P g ∧
      M.MemberSubset P Y ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d P γ Y ∧ Ra_acceptable_d k P γ := by
  have graph := tree.diagram
  have zc := tree.root z empty
  haveₛ⟨i,ib,_⟩ := last.branch.cofinal _ ((graph.model_domain _).mpr ⟨c,zc⟩)
  have zb := last.branch.down _ _ (graph.order.root_l Z empty _ (last.branch.subset _ ib)) ib
  haveₛ⟨g,zg⟩ := (last.cone.domain _).mp zb
  have co := last.cone.cofinal_l CM tree models ⟨β,lim.1,lx⟩ last.branch last.model zg zc root
  have step := last.cone.elementary _ _ _ _ _ zg zc root.1
  have map : Ra_delta_map_d k X Y g := ⟨step.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega (ja_value_trans_l kp lx) last.transitive root last.model step φ hc hd⟩
  haveₛ⟨_,P,_,py,⟨γ,og,ly⟩,_,fin⟩ := map.passive_l Z tree.omega lim.1 lx last.transitive co root.1.2.1
  exact ⟨g,P,γ,zg,co,fin,py,og,ly,map.acceptable_l Z fin co lim lx og ly acc⟩

end YesMetaZFC.SetTheory.LargeCardinal
