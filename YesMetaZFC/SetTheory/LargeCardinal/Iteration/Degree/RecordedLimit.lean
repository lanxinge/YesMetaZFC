import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Branch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Parameters
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTruth
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyHistory

/-! # 实际树延伸的极限次数判据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f P P' i δ A z H D α β m E B Q : M.Domain}
variable {T U G Y' T' S' G' O O' : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (base : Ra_level_d A X)
include CM stage root base

/-- 在新树实际加入的极限节点上同时读取各行。
整枝判据直接使用旧图 G。对任意起点，再在新树内的实际区间上定位失效操作。 -/
theoremₛ Itq_tree_d.degree_limit_l (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T O G B) :
    ∃ δ T' O' G' P' Y E H e S β,
      It_limit_extension_d Z ω c α T O G R B δ T' O' G' ∧
      Itq_tree_d Z ω c z A δ T' O' G' R P' ∧ Itp_node_d O' P' α Y E ∧
      (∀ i f, M.mem i α → (It_map_d G' i α f ↔ Rd_entry_d i f H)) ∧
      Spred_d I e Y E S ∧ Ra_height_d β Y ∧ M.mem ω Y ∧
      Ild_limit_d k G H P Y E ∧
      (∃ D f, Ra_cut_d A X D ∧ Ild_leg_d H P z X D f) ∧
      (∀ m, M.mem m ω → (Ild_tower_d k ω H P m e Y β ↔ Ild_chain_d k ω G H P m)) ∧
      ∃ dest : Ili_view_d k O' P' α Y E e S β,
        ∀ i, M.mem i B → ∀ m, M.mem m ω → Ili_analysis_d k ω T' O' G' R P' i α m Y E e S β dest := by
  have old := stage.stage.tree
  have za := (old.diagram.model_domain _).mpr ⟨_,old.root _ stage.zero⟩
  haveₛ⟨δ,T',O',G',P',ext,fresh⟩ := stage.limit_l Z lim wf
  haveₛ⟨_,_,_,_,_,_,d,Y,U,H,_,_,_,my,ty,cone,read,legs⟩ := ext.limit
  have ad := (read α d).mpr (.inr ⟨rfl,rfl⟩)
  have graph := ext.tree.diagram
  haveₛ⟨E,node⟩ := itp_node_l k graph.model_function ad my P'
  haveₛ⟨_,_,f,other,level,edge,cf,direct⟩ := fresh.labels.node_l CM ext.tree
    fresh.stage.models root base stage.zero ext.successor.predecessor_mem
  obtain ⟨rfl,rfl⟩ := node.unique_l k other
  have zf := (legs _ _ za).mp edge
  haveₛ⟨sys,D,cut,leg⟩ := cone.degree_l CM old stage.stage.models root base stage.zero stage.labels
    wf.1 my ty level node.sub zf cf direct
  haveₛ⟨Y',S',_,md,ready⟩ := (ext.tree.sources _ _ ad).mem_l Z ⟨Y,U,my,ty⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my.1 md.1
  haveₛ⟨e,S,sy⟩ := spred_exists_l I Z my.1.2.1 node.sub
  haveₛ⟨β,_,ht⟩ := KP.ordinal_part_l k ty
  have dest := node.view_l k sy ht
  refine ⟨δ,T',O',G',P',_,_,H,e,S,β,ext,fresh,node,legs,sy,ht,ready.omega_mem,
    sys,⟨D,f,cut,leg⟩,(fun _ mw => sys.criterion_l Z old.omega mw sy ht ready.omega_mem),
    dest,fun i ib m mw => ?_⟩
  have it := (ext.order i α).mpr (.inr ⟨rfl,.inr ib⟩)
  exact fresh.labels.analysis_l CM ext.tree fresh.stage.models root base stage.zero it
    (wf.1.subset _ ib) lim mw dest

end YesMetaZFC.SetTheory.LargeCardinal
