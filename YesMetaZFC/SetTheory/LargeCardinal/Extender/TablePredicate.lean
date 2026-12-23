import YesMetaZFC.SetTheory.LargeCardinal.Extender.PredicateObservation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRecovery

/-! # 反射表超幂对任意谓词的完整初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g i x y a b δ A V H D D' F : M.Domain}
variable {q p u μ E B C J T c' U W G b' Y₀ S₀ X₀ R₀ O K j' : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 对任意外部谓词 A，先拼接所有有界截面的像。用支撑的真实求值
在原关系商上读出这个谓词，再沿原坍塌同构取得同一 j 的完整谓词初等性。 -/
theoremₛ Ek_lift_d.predicate_l (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (rank : V_d I δ X) (hered : H_d I δ X) (lift : Ek_lift_d k ω d μ X E Y j)
    (ax : M.MemberSubset A X) :
    ∃ B, M.MemberSubset B Y ∧ Ra_fin_map_d k X A Y B j ∧ Spred_emb_d I ω X A Y B j := by
  haveₛ⟨F,K,R,b,b',S,src,mx,my,ultra,edge,_,measures,coherent,atoms,norm⟩ := lift.data
  have hw := src.omega
  haveₛ⟨B,by',fin⟩ := edge.map.trace_l Z edge.target A
  haveₛ⟨c₀,R₀,px⟩ := spred_exists_l I Z mx.1.2.1 ax
  haveₛ⟨c₁,R₁,py⟩ := spred_exists_l I Z my.1.2.1 by'
  have obs := edge.observe_l Z hw rank measures px py fin
  haveₛ⟨X₀,R₂,Y₀,S₀,J,O,T,D,p,G,U,q,c,C,W,i,e,
    old,new,sys,lim,model,wc,bij,he,hi,constants,hj,comp⟩ := ultra
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 old.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my.1 new.1
  have fam := measures.source_l k (fun _ D _ _ => ZF.exists_powerSet Z D) X
  have coh := coherent.source_l I X
  haveₛ⟨_,crit,_⟩ := edge.critical
  have fix := (ep_seed_collapse_l Z src crit.ordinal.transitive edge.length.transitive fam coh atoms norm
    sys lim wc (fn0_of_function_l k bij.1.1)).2
  have eval u a H f D' y (uq : Rd_entry_d u D' q) (key : KPair_d M u a H)
      (fh : M.mem f H) (ey : Rd_entry_d D' y e) : Ee_value_d j a f y := by
    have rep : Ep_repr_d q a f D' := ⟨u,H,key,fh,uq⟩
    have fx := (rep.source_l Z fam sys lim).1
    haveₛ⟨g,_,fg⟩ := hj.1.1.2.2 _ fx
    exact ⟨g,fg,ep_value_apply_l CM src fam coh sys lim model edge.target my he fix constants comp
      fg ⟨D',rep,ey⟩⟩
  haveₛ⟨c',V,code,full,rel⟩ := ep_predicate_limit_l CM src reg wd hered px.1 obs measures coherent
    sys lim model bij.1 eval hi.1 constants
  have iso := smap_of_iso_l I Z hw code py.1 bij rel
  haveₛ⟨j',map,read⟩ := smap_comp_kp_l k full iso
  have eq : j' = j := map.1.1.1.1.eq_of_pairMember_iff Z.1 comp.1 fun x y =>
    (read x y).trans (comp.2 x y).symm
  exact ⟨B,by',fin,c₀,R₀,c₁,R₁,px,py,eq ▸ map⟩

end YesMetaZFC.SetTheory.LargeCardinal
