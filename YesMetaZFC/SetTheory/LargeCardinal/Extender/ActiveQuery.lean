import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveAmenability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedUltrapower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery
import YesMetaZFC.Model.SetTheory.Internal.BoundedUpdate

/-! # 活动行上的肯定回答

把存在一份带标号的四元组证书作为肯定回答。对任意给定的有界记录集，
出现高度引理给出一个低测试池，包含记录中得到肯定回答的全部被测集合。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}

set_predicate Eg_yes_d / eg_yes_m (W H a x) in M using (Extensional M) :=
  ⟪∃ p ∈ H, ∃ t ∈ W, ra_tag_sat_l[1] (W,p,t) ∧ ∃ ξ ∈ W, ∃ γ ∈ W, Se_quad_d(t,ξ,γ,a,x)⟫

theoremₛ eg_yes_delta_l {m} (W H a x : Term m) : (eg_yes_m W H a x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..)))
    (.existsMem _ (.existsMem _ (se_quad_delta_l ..)))))

set_predicate Eg_responses_d / eg_responses_m (W H T) in M using (Extensional M) :=
  ⟪∀ a ∈ W, ∀ x ∈ W, Eg_yes_d(W,H,a,x) → x ∈ T⟫

theoremₛ eg_responses_delta_l {m} (W H T : Term m) : (eg_responses_m W H T).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (eg_yes_delta_l ..) (.mem ..)))

theoremₛ Eg_yes_d.mono_l (wy : M.MemberSubset W Y) (cut : Ra_cut_d H W G)
    (h : Eg_yes_d W G a x) : Eg_yes_d Y H a x := by
  obtain_dep ⟨p,pg,t,tw,⟨i,iw,num,tag⟩,ξ,bw,γ,gw,code⟩ := h
  exact ⟨p,(cut.1 _ pg).2,t,wy _ tw,⟨i,wy _ iw,num,tag⟩,ξ,wy _ bw,γ,wy _ gw,code⟩

theoremₛ Eg_yes_d.restrict_l (tw : M.TransitiveSet W) (cut : Ra_cut_d H W G)
    (code : Rd_quad_d t ξ γ a x) (tag : Ra_tag_d 1 Y p t)
    (pw : M.mem p W) (ph : M.mem p H) : Eg_yes_d W G a x := by
  obtain_dep ⟨i,_,one,pair⟩ := tag
  obtain ⟨iw,tt⟩ := pair.mem_l M tw pw
  obtain ⟨bw,gw,_,_⟩ := code.mem_l tw tt
  exact ⟨p,cut.2 _ pw ph,t,tt,⟨i,iw,one,pair⟩,ξ,bw,γ,gw,se_quad_l.mpr code⟩

variable (act : Eg_active_d ω A X d b χ β F H)
include act

theoremₛ Eg_active_d.positive_l (l : M.Models KP) (tx : M.TransitiveSet X)
    (yes : Eg_yes_d X H a x) : Eg_hit_d F a x := by
  obtain_dep ⟨p,ph,t,tt,tag,ξ,_,γ,_,code⟩ := yes
  balance via [(act.star_l l ((act p).mp ph).1 tt tag tx (se_quad_l.mp code)).mp ph]

include Z in
theoremₛ Eg_active_d.certify_l (tx : M.TransitiveSet X) (wx : M.MemberSubset W X)
    (cw : Rd_closed_d W) (cut : Ra_cut_d H W G) (iw : M.mem ξ W) (gw : M.mem γ W)
    (aw : M.mem a W) (xw : M.mem x W) (star : Eg_star_d ω A A d b χ β F ξ γ a x) :
    Eg_yes_d W G a x := by
  obtain_dep ⟨t,code⟩ := rd_quad_exists_l k ξ γ a x
  have tt := code.closed_l k cw iw gw aw xw
  obtain_dep ⟨p,pw,i,iw',num,tag⟩ := cw.tag_l k 1 tt
  have ph := (act.star_l k (wx _ pw) (wx _ tt) ⟨i,wx _ iw',num,tag⟩ tx code).mpr star
  exact ⟨p,cut.2 _ pw ph,t,tt,⟨i,iw',num,tag⟩,ξ,iw,γ,gw,se_quad_l.mpr code⟩

/-- 每一份有界记录只会回答某个低测试池中的询问。 -/
def Eg_limited_d (X H V : M.Domain) : Prop :=
  ∀ D, M.mem D X → ∃ T, M.mem T V ∧ ∀ Q, Ra_cut_d H D Q → Eg_responses_d D Q T

omit act in
theoremₛ Eg_active_d.response_bound_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
    (ty : M.TransitiveSet Y) (same : Ra_agree_d χ X Y)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (bb : M.mem b β) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (dc : M.MemberSubset d C) (ce : Rd_entry_d C E j) (xe : M.MemberSubset X E)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d')
    (cb : M.mem χ β) (bound : Eg_bound_d ω X j d β χ)
    (span : Eg_hull_d ω X j d β Y) (trace : Eg_trace_d ω d β X j F)
    (act : Eg_active_d ω A X d b χ β F H) : Eg_limited_d X H V := by
  have ob := lim.1
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) ob.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  have cl := ob.transitive χ cb
  intro D dx
  obtain_dep ⟨δ,W,db,wX,⟨s,os,lw,hW⟩,dw,_⟩ := ja_layer_pair_l Z lim lx ht dx same.index
  obtain_dep ⟨i,U,ib,lu,out⟩ := span.occurrence_l Z hw lim lx lb lv (ja_value_mem_l K bb lv lx)
    agree cv dc ce xe wx same.index same.small emb crit ty cd cl ob bound trace wX
  refine ⟨U,ja_value_mem_l K ib lu lv,fun Q cut a _ x _ yes => ?_⟩
  obtain_dep ⟨p,pq,t,td,⟨r,rd,num,tag⟩,ξ,_,γ,gd,code⟩ := yes
  have sub := ja_value_trans_l K lx D dx
  have ph := (cut.1 p pq).2
  have star := (act.star_l k ((act p).mp ph).1 (sub _ td) ⟨r,sub _ rd,num,tag⟩
    (ja_value_trans_l K lx) (se_quad_l.mp code)).mp ph
  obtain_dep ⟨_,_,gb,T,L,P,⟨h,oh,lt,_⟩,ll,piece,pl,xt,_⟩ := star
  have gδ := (hW γ).mpr ⟨ja_value_trans_l K lw D dw _ gd,ob.mem gb⟩
  have pw := ja_value_trans_l K lw _ (ll.mem_l Z ⟨s,os,lw,hW⟩ gδ) _ pl
  rcases KP.ordinal_trichotomy_l k oh (lb.1.mem ib) with eq | hi | ih
  · exact ja_value_unique_l K (eq ▸ lt) lu ▸ xt
  · exact ja_value_trans_l K lu _ (ja_value_mem_l K hi lt lu) _ xt
  · exact (out T P (ja_value_mono_l K (oh.transitive i ih) lu lt) piece pw).elim

end YesMetaZFC.SetTheory.LargeCardinal
