import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputWord
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeIndex
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode

/-! # 在低层核验原生查询编号

把公式号、替换槽和 Σ₁ 根标记放在同一有界检查中。
由编号的单射性，读表时选用的语法证书无需与制表时相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (k : M.Models KP) in
set_predicate Sbc_index_d / sbc_index_m (U j i a m F r) in M using k,k.1 :=
  ⟪∃ L ∈ U, ∃ b ∈ U, ∃ X ∈ U, ∃ n ∈ U, ∃ P ∈ U,
    ∃ t ∈ U, ∃ Y ∈ U, ∃ d ∈ U, ∃ Q ∈ U, ∃ H ∈ U,
    ∃ G ∈ U, ∃ c ∈ U, ∃ z ∈ U, ∃ T ∈ U, ∃ W ∈ U,
      Ra_ix_d(L,b,X,n,P,t,Y,d,Q,H,a,m,F,r,G,c,z,i,j) ∧
      Ss1_roots0_d(U,F,m,T,W) ∧ r ∈ W⟫

theoremₛ sbc_index_delta_l {n} (U j i a m F r : Term n) :
    (sbc_index_m U j i a m F r).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_ix_delta_l ..) (.conj (ss1_roots0_delta_l ..) (.mem ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {a' : M.Domain} (hw : M.IsOmega ω)
include hw

theoremₛ Sbc_index_d.read_l (tu : M.TransitiveSet U) (fu : M.mem F U)
    (h : Sbc_index_d k U j i a m F r) :
    Ss1_formula_d I ω a m F r ∧ M.mem i ω ∧ ∃ z, Sc_num_d I ω a z ∧ Oc_pair_d I z i j := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,T,_,W,_,ix,roots,rw⟩ := h
  obtain ⟨form,num,iw,idx⟩ := ix.read_l Z hw
  exact ⟨⟨form,T,W,(ss1_roots0_read_l tu fu).mp roots,rw⟩,iw,_,num,idx⟩

theoremₛ sbc_index_l (ob : M.IsOrdinal β) (lu : Ja_value_d A β U)
    (wu : M.MemberSubset ω U) (ha : Ss1_formula_d I ω a m F r) (iw : M.mem i ω)
    (num : Sc_num_d I ω a z) (idx : Oc_pair_d I z i j) : Sbc_index_d k U j i a m F r := by
  obtain_dep ⟨L,b,X,n,P,t,Y,d,Q,H,G,c,z',j',lU,bU,xU,nU,pU,tU,yU,dU,qU,hU,gU,cU,zU,_,ix⟩ :=
    ja_ix_exists_l Z hw ob lu wu iw ha.1
  obtain ⟨_,num',_,idx'⟩ := ix.read_l Z hw
  have eq := oc_pair_unique_l I Z (sc_num_unique_l I Z num' num ▸ idx') idx
  subst j'
  obtain_dep ⟨form,T,W,roots,rw⟩ := ha
  have cl := (ja_value_closed_l K ob lu).1
  have finite {B} (sub : M.MemberSubset B m) : M.mem B U :=
    rd_finite_mem_l Z hw cl lU (ZF.finite_subset_l I Z
      ⟨m,form.2.1.1,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ sub)
      (fun x h => wu x ((hw.isOrdinal k).transitive m form.2.1.1 x (sub x h)))
  have fu := sbc_program_mem_l Z hw (ja_value_trans_l K lu) cl wu form.2.1 form.2.2
  exact ⟨L,lU,b,bU,X,xU,n,nU,P,pU,t,tU,Y,yU,d,dU,Q,qU,H,hU,G,gU,c,cU,z',zU,T,finite roots.1.1,
    W,finite roots.2.1,ix,(ss1_roots0_read_l (ja_value_trans_l K lu) fu).mpr roots,rw⟩

theoremₛ Sbc_index_d.row_l (tu : M.TransitiveSet U) (fu : M.mem F U)
    (h : Sbc_index_d k U j i a m F r) (tag : Rd_triple_d w x j s)
    (xa : M.mem x α) (lw : M.mem l ω) (sn : M.IsSetFunctionFromTo I s l α) :
    Ra_mc_row_d k ω c X α p w ↔ Ssk_wit_d I ω c X p a i s x := by
  obtain_dep ⟨ha,iw,z,num,idx⟩ := h.read_l Z hw tu fu
  obtain_dep ⟨t,js,xt⟩ := tag
  constructor
  · rintro ⟨_,_,_,_,pair,key,_,_,_,_,_,_,_,_,_,idx',num',_,yes⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair xt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key js
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z idx' idx
    obtain rfl := sc_num_injective_l I Z hw num' num
    exact yes
  · exact fun yes => ⟨x,t,j,s,xt,js,xa,⟨l,lw,sn⟩,z,i,a,m,F,r,iw,idx,num,ha,yes⟩

end YesMetaZFC.SetTheory.InnerModel
