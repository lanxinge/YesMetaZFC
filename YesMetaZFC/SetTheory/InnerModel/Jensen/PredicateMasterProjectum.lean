import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjectum

/-! # 缺失主码给出的投射上界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω Y e R f i A V n h u α β B Q ρ σ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若极限界处有一张主码缺失，则第一投射不超过该界。
取实际初段给全部合法条目同时编号，较高的投射会把整张主码分离出来。
构造层的谓词和查询使用的可截取谓词可以不同。 -/
theoremₛ Ra_mc_d.projectum_le_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (ly : Ja_value_d A α Y) (hs : Spred_d I e Y B R) (cl : Ra_closed_d B Y)
    (lim : M.IsLimitOrdinal ρ) (uy : M.mem u Y)
    (code : Ra_mc_d k ω e Y ρ u Q) (missing : ¬ M.mem Q Y)
    (pr : Ra_pr1_d k ω e Y σ) : M.MemberSubset σ ρ := by
  have tr := ja_value_trans_l K ly
  rcases KP.ordinal_trichotomy_l k pr.1 lim.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact lim.1.transitive _ lt
  haveₛ⟨_,other,sub⟩ := ra_pr1_exists_l Z hw hs tr
  have ry := sub ρ (pr.unique_l k other ▸ gt)
  haveₛ⟨β,V,ba,vy,lv,ht⟩ := ja_en_prefix_layer_l Z hw oa ly lim ry
  haveₛ⟨f,fy,inj⟩ := ja_level_number_l Z hw (oa.mem ba) lv lim ht oa ly vy
  haveₛ⟨n,zero,_⟩ := hw.1.1
  have tab : Rth_table_d k ω e Y ρ n ρ u Q := .inl ⟨zero,code⟩
  have low : M.MemberSubset ρ V := fun _ h => ((ht _).mp h).1
  have inside := tab.bounded_l Z hw (ja_value_closed_l K (oa.mem ba) lv).1
    (fun i h => low _ (hw.subset_limitOrdinal k lim _ h)) low
  exact (missing (pr.table_mem_l Z hw oa ly hs cl gt (tr _ ry) fy inj vy ry uy code inside)).elim

end YesMetaZFC.SetTheory.InnerModel
