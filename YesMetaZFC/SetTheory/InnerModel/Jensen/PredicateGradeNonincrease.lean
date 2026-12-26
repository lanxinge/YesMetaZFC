import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnionPullback
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePullback

/-! # 纯理论投射随次数不增
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i y a A V n z t h D p v w α β B Q T : M.Domain}
variable {G ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs

omit oa lx in
/-- 极限处的整表是全部真初段表的并。正向只需为一个实际的条目
取较低的查询界，反向由整表的限制等式给出。 -/
theoremₛ Rth_table_d.union_def_l (tr : M.TransitiveSet X) (ot : M.IsOrdinal θ) (lim : M.IsLimitOrdinal σ) (sx : M.MemberSubset σ X)
    (lev : Rth_level_d k ω c X θ n D σ) (px : M.mem p X)
    (tab : Rth_table_d k ω c X θ n σ p T) :
    Rg_def_d hs D σ (n := 1) (fun v => M.mem (v 0) T) := by
  have tag : Rs_def_d hs (n := 4) (fun v => Rd_triple_d (v 2) (v 1) p (v 0) ∧ M.mem (v 3) (v 0)) :=
    rs_delta_l Z hs tr envₛ[p] (by rowₛ)
      (set! (Q i w z p) ⟪⌜rd_triple0_m⌝ₚ(w,i,p,Q) ∧ z ∈ Q⟫)
      (.conj (rd_triple0_delta_l ..) (.mem ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (rd_triple0_sat_l Z.1 ..) Iff.rfl))
  refine ⟨_,tag.exists_l.exists_l,fun v _ => ⟨?_,?_⟩⟩
  · intro h
    haveₛ⟨i,is',Q,qx,hit,hz⟩ := (tab.union_l Z hw ot lim lev px _).mp h
    haveₛ⟨w,key⟩ := pc_triple_exists_l k i p Q
    exact ⟨w,⟨i,is',p,px,Q,qx,hit,key⟩,i,sx _ is',Q,qx,key,hz⟩
  rintro ⟨w,⟨i,is',y,_,t,tx,hit,key⟩,a,_,Q,_,pair,zq⟩
  have triple : Rd_triple_d w a p Q := pair
  obtain ⟨rfl,rfl,rfl⟩ := triple.unique_l key
  exact (tab.union_l Z hw ot lim lev px _).mpr ⟨_,is',_,tx,hit,zq⟩

/-- 纯理论投射随次数不增。若下一投射更大，在它以下分离前一行
理论的并，便把投射处缺失的那张表取回原层。对解释谓词不要求可截取。 -/
theoremₛ Rg_level_d.next_le_l (ht : Ra_height_d θ X)
    (layer : Rg_level_d k ω c X θ n D σ) (next : Rth_next_d k ω c X θ D σ G)
    (proj : Rth_project_d θ X G ρ) : M.MemberSubset ρ σ := by
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp layer.wide).1
  have sx : M.MemberSubset σ X := fun _ h => ux _ ((hu _).mp h).1
  have ot := (ht.nonempty_limit_l Z oa lx (sx _ layer.wide)).1
  rcases KP.ordinal_trichotomy_l k (proj.ordinal_l ot) lim.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact lim.1.transitive _ lt
  have st := proj.sub_l ot _ gt
  have sX := ((ht _).mp st).1
  haveₛ⟨p,px,T,tab,miss⟩ := layer.theory.missing_l Z hw ot st
  haveₛ⟨β,V,ba,vx,lv,hv⟩ := ja_en_prefix_layer_l Z hw oa lx lim sX
  haveₛ⟨f,fx,inj⟩ := ja_level_number_l Z hw (oa.mem ba) lv lim hv oa lx vx
  have sv : M.MemberSubset σ V := fun _ h => ((hv _).mp h).1
  have sub := tab.bounded_l Z hw (ja_value_closed_l K (oa.mem ba) lv).1
    (fun _ h => sv _ (hw.subset_limitOrdinal k lim _ h)) sv
  exact (miss (tab.pull_union_l Z hw ot lim layer.theory px oa lx hs sx next (proj.2 _ gt) sub fx inj)).elim

end YesMetaZFC.SetTheory.InnerModel
