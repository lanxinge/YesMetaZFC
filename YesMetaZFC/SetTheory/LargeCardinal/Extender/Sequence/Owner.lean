import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InternalGraph
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Admissible
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 从行号和供体的大小关系确定共同测试域
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d γ f P i A V n h D F p L N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 供体不能把 L 压到 d 时，取它自己计算的 d⁺ 层。该层同时包含在行号层中，
而且 d 仍是供体内的基数。这里不需要 L 是供体内的基数。 -/
theoremₛ Eg_record_d.owner_l (hw : M.IsOmega ω)
    (row : Eg_record_d k ω P L d F X) (og : M.IsOrdinal γ)
    (ln : InnerModel.Ja_value_d P γ N) (acc : Ra_acceptable_d k P γ)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L) :
    M.mem L γ ∧ M.mem X N ∧ M.mem ω d ∧ Ra_card_d d N ∧
      ∃ θ V, M.IsLimitOrdinal θ ∧ M.MemberSubset θ L ∧ InnerModel.Ja_value_d P θ V ∧
        M.MemberSubset V X ∧ Ra_agree_d d V N ∧ Ea_agree_d ω d X N ∧
        M.mem d θ ∧ Ra_card_d θ N ∧ Ra_local_size_d d θ V := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,idx,_,_,_,_⟩,_⟩ := row
  haveₛ⟨emb,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,_,_,_,crit,dc,cl,_⟩ := idx
  haveₛ⟨lg,xn,θ,V,lt,tl,lv,vx,agree,powers,dt,card,low,_⟩ :=
    eg_test_level_l Z hw (crit.limit_l Z emb) ol (ol.transitive _ cl _ dc) lx ht og ln inside acc large
  have dn := ja_value_trans_l K ln _ xn _ crit.source
  have cn := (ja_value_closed_l K og ln).1
  have cv := (ja_value_closed_l K lt.1 lv).1
  refine ⟨lg,xn,crit.above_omega_l Z hw emb,⟨dn,crit.ordinal,?_⟩,
    θ,V,lt,tl,lv,vx,agree,powers,dt,card,low⟩
  rintro i id' ⟨f,fn,inj⟩
  have iv := ja_value_trans_l K lv _ agree.index _ id'
  haveₛ⟨D,dv,prod⟩ := ja_prod_l k cv agree.index iv
  have fv := agree.subset_l k cv cn dv fn (fun p h => (prod _).mpr (inj.1.1 p h))
  exact (crit.card_l Z emb vx agree.index).2.2 _ id' ⟨f,fv,inj⟩

end YesMetaZFC.SetTheory.LargeCardinal
