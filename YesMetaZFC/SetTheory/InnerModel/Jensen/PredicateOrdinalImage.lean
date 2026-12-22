import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighOrder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # 小域像的序型在源层中

在满足 KP 的传递层内，可以收集一份良基关系的所有坍塌值。
对序数子集取隶属关系，得到真正属于源层的序型及秩图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable {d δ f' g' h' β' i' : M.Domain}

theoremₛ rt_collect_l (tr : M.TransitiveSet X) (ne : Nonempty {x // M.mem x X})
    (kp : (rt_model_l X ne).Models KP) (B : M.Domain) : Ra_collect_d X B := by
  intro D dx _ n φ e par total
  let N := rt_model_l X ne
  let d : N.Domain := ⟨D,dx⟩
  let η : Env N n := ⟨fun i => ⟨e.bound i,par i⟩,fun _ => d⟩
  have sat (x y : N.Domain) : φ.toBinarySchema.denote η x y ↔ φ.toBinarySchema.denote e x.val y.val := by
    rw [BinarySchema.denote_iff,BinarySchema.denote_iff]
    apply (rt_model_delta_l tr ne φ.delta0 ((η.push x).push y)).trans
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨T,collect⟩ := KP.collection_exists_d kp φ η d (by
    intro x xd
    obtain_dep ⟨y,yx,h⟩ := total x.val xd
    exact ⟨⟨y,yx⟩,(sat x ⟨y,yx⟩).mpr h⟩)
  refine ⟨T.val,T.property,fun x xd => ?_⟩
  let v : N.Domain := ⟨x,tr D dx x xd⟩
  obtain_dep ⟨y,yt,h⟩ := collect v xd
  exact ⟨y.val,yt,(sat v y).mp h⟩

/-- 初段本身不要求在本层有幂集。 -/
theoremₛ ja_subset_rank_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (collect : Ra_collect_d X D) (dx : M.mem D X) (og : M.IsOrdinal γ) (sub : M.MemberSubset D γ) :
    ∃ δ r, M.mem δ X ∧ M.mem r X ∧ Or_subset_rank_d I D δ r := by
  obtain_dep ⟨δ,r,rank⟩ := or_subset_rank_l I Z og sub
  have bij := rank.2.1
  obtain_dep ⟨R,rx,mem⟩ := (ja_value_closed_l K oa lx).1.exists_l k .mem dx dx dx
  have graph : Wc_graph_d D R r := by
    refine ⟨bij.1.1.1.1,fun x i xi => ?_⟩
    have xd := bij.1.1.input_mem_of_pairMember xi
    refine ⟨xd,fun y yd _ => (bij.1.1.2.1 y).mp yd,fun j => (rank.2.2 x i xi j).trans ?_⟩
    constructor
    · rintro ⟨y,yd,yx,yj⟩
      obtain_dep ⟨p,py⟩ := I.total y x
      exact ⟨y,yd,⟨p,py,(mem p).mpr ⟨y,x,yd,xd,yx,py⟩⟩,yj⟩
    · rintro ⟨y,yd,⟨p,py,pr⟩,yj⟩
      obtain_dep ⟨_,_,_,_,lt,tag⟩ := (mem p).mp pr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M py tag
      exact ⟨y,yd,lt,yj⟩
  have fn := fn0_of_function_l k bij.1.1
  obtain ⟨dt,rt⟩ := collect.collapse_l Z oa lx dx rx (wf_of_collapse_l Z fn graph) fn graph
    (fun i it => (bij.2 i it).imp fun _ h => h.2)
  exact ⟨δ,r,dt,rt,rank⟩

end YesMetaZFC.SetTheory.InnerModel
