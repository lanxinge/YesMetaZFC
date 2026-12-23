import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedHistory
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SelectionStep

/-! # 在整棵树及其延伸上恢复同一份旧谓词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P P' i x y b r A V z h D p u v α β s T : M.Domain}
variable {G T' G' R' O O' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 直接对带节点标号的载体分离，不要求根谓词本身是根模型的元素。 -/
theoremₛ itq_predicate_l (α z O G A : M.Domain) : ∃ P, Itp_predicate_d α z O G A P := by
  haveₛ⟨X,_,_,tags⟩ := it_tags_l k α O
  obtainₛ P,cut := ⟪s ∈ X | ∃ i x u v, kpair0_sat_l(s,i,x) ∧ Ep_at_d(O,z,u) ∧ Ep_at_d(O,i,v) ∧
    u ⊆ A ∧ It_arrow_d(G,z,i,u,v) ∧ x ∈ v⟫
  refine ⟨P,fun s h => (tags.nodes _).mp ((cut _).mp h).1,?_⟩
  intro i s x ia tag ax
  constructor
  · intro sp
    haveₛ⟨_,_,_,u,v,key,h⟩ := (cut _).mp sp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨u,v,h⟩
  rintro ⟨u,v,h⟩
  exact (cut _).mpr ⟨(tags.nodes _).mpr ⟨i,x,ia,tag,ax⟩,i,x,u,v,tag,h⟩

variable (tree : It_tree_d Z ω c α T O G R) (next : It_tree_d Z ω c β T' O' G' R')
    (keep : Itp_prefix_d α T O G R T' O' G' R')
include tree next keep

/-- 延伸整棵树后，从根重算的旧节点谓词逐点不变。 -/
theoremₛ Itp_prefix_d.node_l (za : M.mem z α)
    (pred : Itp_predicate_d α z O G A P) (target : Itp_predicate_d β z O' G' A P')
    (ia : M.mem i α) (node : Itp_node_d O P i V D) : Itp_node_d O' P' i V D := by
  have at' {r} (ra : M.mem r α) x : Ep_at_d O' r x ↔ Ep_at_d O r x := by
    unfold Ep_at_d
    simp only [keep.model_iff_l Z tree next ra]
  haveₛ⟨b,ib⟩ := (tree.diagram.model_domain _).mp ia
  have ib' := (next.diagram.model_domain _).mpr ⟨b,keep.models _ _ ib⟩
  refine ⟨fun x => (node.domain x).trans (at' ia x).symm,?_,node.sub,?_⟩
  · intro x y xv yv
    rw [← node.relation xv yv]
    unfold Ep_rel_d
    simp only [keep.model_iff_l Z tree next ia]
  intro x p xv tag
  have ax := (node.domain _).mp xv
  rw [node.tag xv tag,pred.read ia tag ax,target.read ib' tag ((at' ia _).mpr ax)]
  unfold It_arrow_d
  simp only [at' ia,at' za,keep.maps _ _ _ ia]

end YesMetaZFC.SetTheory.LargeCardinal
