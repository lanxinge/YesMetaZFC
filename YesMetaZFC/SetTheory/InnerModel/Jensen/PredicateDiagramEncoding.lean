import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramWitness

/-! # 将完整图和低表标签同时装入正则遗传层

只有可数对象本身和用于初等性及查表的有限批集合进入存在句。
结构的层号及历史也在遗传层中取得，故读回时能恢复真实的 Jensen 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable {δ e q₀ B₁ C₁ h₁ T₀ X₁ Y₁ Z₂ S' D₁ S₀ V₀ N₀ : M.Domain}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Rdg_small_d (l : M.Models KP) (ω N₀ e X A U Q T δ p : M.Domain) : Prop where
  transitive : M.TransitiveSet N₀
  size : M.CardinalLessOrEqual (kp_pair_l l) N₀ ω
  inside : M.mem e N₀
  code : Rdg_code_d N₀ e X A U Q T δ p
  first : M.TransitiveSet X
  second : Ra_level_d Q U
  point : M.mem δ T

theoremₛ Rdg_code_d.members_l (tr : M.TransitiveSet N₀) (code : Rdg_code_d N₀ e X A U Q T δ p) :
    M.mem X N₀ ∧ M.mem A N₀ ∧ M.mem U N₀ ∧ M.mem Q N₀ ∧ M.mem T N₀ ∧ M.mem δ N₀ ∧ M.mem p N₀ := by
  obtain_dep ⟨u,un,v,vn,w,wn,_,xa,uq,_,dp,tag⟩ := code
  obtain ⟨tn,dn⟩ := tag.mem_l M tr wn
  exact ⟨(xa.mem_l M tr un).1,(xa.mem_l M tr un).2,(uq.mem_l M tr vn).1,(uq.mem_l M tr vn).2,
    tn,dp.mem_l M tr dn⟩

theoremₛ Rdg_small_d.witness_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ)
    (wc : M.mem ω χ) (hh : H_d I χ W) (small : Rdg_small_d k ω N₀ e X A U Q T δ p)
    (yw : M.mem Y W) (dw : M.mem D W)
    (first : Spred_emb_d I ω X A Y P j) (mark : Rd_entry_d δ d j)
    (copy : Rdg_copy_d ω U Q E D B R S T V j s) :
    ∃ H, M.mem H W ∧ Rdg_witness_d k ω Y P d D B R S V e H := by
  have tw := ZF.h_transitive_l I Z hh
  have nw := (hh N₀).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal small.transitive
    (fun _ h => h) wc small.size)
  obtain ⟨xn,an,un,qn,tn,dn,pn⟩ := small.code.members_l small.transitive
  have xw := tw N₀ nw X xn
  have uw := tw N₀ nw U un
  have ew := ZF.h_subsets_l I Z reg.isLimitOrdinal hh uw E copy.1.1
  have sw := ZFC.h_relation_l CM hw reg wc hh uw dw copy.2.1.1.1
  obtain_dep ⟨L,lw,jl,sl,chart⟩ := first.h_map_l CM hw reg wc hh xw yw sw
  obtain_dep ⟨a,oa,lu⟩ := small.second
  have aw := ZF.h_subsets_l I Z reg.isLimitOrdinal hh uw a (ja_value_ordinals_l K oa lu)
  obtain_dep ⟨F,fw,hist⟩ := ra_history_local_l Z oa lu uw tw (ra_h_closed_l CM hw reg hh wc Q)
  obtain_dep ⟨i,inj⟩ := small.size
  have ii := (co_inj0_iff_l k).mpr inj
  have iw := ZFC.h_relation_l CM hw reg wc hh nw (ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wc) ii.1.1
  obtain_dep ⟨H,wh,all⟩ := h_list_l CM hw reg wc hh [N₀,i,a,F,L,E] (by
    simp only [List.forall_mem_cons]
    exact ⟨nw,iw,aw,fw,lw,ew,fun _ h => (List.not_mem_nil h).elim⟩)
  exact ⟨H,wh,N₀,all _ (by simp),i,all _ (by simp),small.transitive,ii,small.inside,
    X,xn,A,an,U,un,Q,qn,T,tn,δ,dn,p,pn,small.code,small.first,small.point,
    a,all _ (by simp),F,all _ (by simp),hist,L,all _ (by simp),j,jl,s,sl,E,all _ (by simp),chart,mark,copy⟩

end YesMetaZFC.SetTheory.InnerModel
