import YesMetaZFC.SetTheory.LargeCardinal.Extender.PresentationAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut

/-! # 相容行之间能保留的基数

旧行号若仍为基数，低表的编号迫使它是公共临界点的内部后继。
两张图在中间开区间的每个序数均可用临界点单独生成。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S j d γ f g g' x b r δ A V n h F F' q α : M.Domain}
variable {β η χ μ L U N Y' ρ L' K : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable {K₁ j' : M.Domain}
variable (source : Ep_source_d I ω d K N S) (target : Ep_source_d I ω d K₁ X R)
include source target

/-- 在可接受的后供体中，若一个基数 ρ 不大于两行长度，且严格大于
第一行的生成支撑，则 ρ 只能是公共临界点的内部后继。 -/
theoremₛ Eg_compatible_d.first_cardinal_l (left : Eg_edge_d k ω X Y j d L F) (right : Eg_edge_d k ω X Y' j' d L' F')
    (supp : Eg_support_d ω X j d L χ) (supp' : Eg_support_d ω X j' d L' δ)
    (both : Eg_compatible_d ω X χ δ F F')
    (same : Ea_agree_d ω d N X) (fn : M.mem F' N) (cp : M.mem χ ρ)
    (pl : M.MemberSubset ρ L) (pl' : M.MemberSubset ρ L')
    (oa : M.IsOrdinal α) (ln : InnerModel.Ja_value_d A α N) (acc : Ra_acceptable_d k A α)
    (card : Ra_card_d ρ N) : Ra_local_size_d d ρ N := by
  have hw := source.omega
  have op := card.2.1
  have dp := op.transitive _ cp _ supp.critical
  haveₛ⟨_,crit,_⟩ := left.critical
  have ld := crit.limit_l Z left.map
  haveₛ⟨β,db,bp,cb,small⟩ := ja_internal_next_l Z oa ln ld.1 source.cardinal_mem op card.1 (card.2.2 d dp)
  intro r rp
  by_cases rb : M.mem r β
  · exact small _ rb
  have lt : M.mem β ρ := by
    rcases KP.ordinal_trichotomy_l k cb.2.1 (op.mem rp) with rfl | br | br
    · exact rp
    · exact op.transitive _ rp _ br
    · exact (rb br).elim
  haveₛ⟨_,lb,V,lv,hv,below,cut⟩ := cb.successor_level_l Z hw ld oa ln db small acc
  have agree := same.low_level_l Z source target (cut.agree_l Z hw lb lv hv db below)
  have wp := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) ld.1 source.below op.transitive dp
  haveₛ⟨η,U,ea,lim,lu,ht⟩ := card.level_l Z hw oa ln wp
  have vu : M.mem V U := by
    have be : M.mem β η := by
      rcases KP.ordinal_trichotomy_l k lb.1 lim.1 with eq | h | gt
      · obtain rfl := eq
        obtain rfl := ja_value_unique_l K₀ lv lu
        exact (KP.mem_irrefl_d k _ ((hv _).mpr ((ht _).mp lt))).elim
      · exact h
      · have uv := ja_value_mono_l K₀ (lb.1.transitive _ gt) lu lv
        exact (KP.mem_irrefl_d k _ ((hv _).mpr ⟨uv _ ((ht _).mp lt).1,lb.1⟩)).elim
    exact ja_value_mem_l K₀ be lv lu
  haveₛ⟨b,m⟩ := source.code
  haveₛ⟨μ,mp,num⟩ := both.number_l Z hw lb.1 lv agree lim lu ht vu cp
    source.transitive m source.theory source.collapse (ja_value_mono_l K₀ (oa.transitive _ ea) lu ln)
    card.1 pl left right supp supp' pl' fn
  exact (card.2.2 _ mp num).elim

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable {K₁ j' : M.Domain}
variable (source : Ep_source_d I ω d K N S) (target : Ep_source_d I ω d K₁ X R)
include source target

/-- 从后供体的后继计算还原整段。d 到 ρ 之间的每个序数
在共同前驱中已有 d 编号，且两张嵌入都只需一个种子来生成它。 -/
theoremₛ Eg_compatible_d.gap_l (left : Eg_edge_d k ω X Y j d L F) (right : Eg_edge_d k ω X Y' j' d L' F')
    (supp : Eg_support_d ω X j d L χ) (supp' : Eg_support_d ω X j' d L' δ)
    (both : Eg_compatible_d ω X χ δ F F')
    (same : Ea_agree_d ω d N X) (fn : M.mem F' N) (cp : M.mem χ ρ)
    (pl : M.MemberSubset ρ L) (pl' : M.MemberSubset ρ L')
    (oa : M.IsOrdinal α) (ln : InnerModel.Ja_value_d A α N) (acc : Ra_acceptable_d k A α)
    (card : Ra_card_d ρ N) :
    ∃ V, Ra_agree_d d V N ∧ Ra_agree_d d V X ∧ Ra_local_size_d d ρ V ∧
      ∀ γ, M.mem d γ → M.mem γ ρ →
        ¬ Eg_generator_d ω X j d γ ∧ ¬ Eg_generator_d ω X j' d γ := by
  have hw := source.omega
  have small := both.first_cardinal_l Z source target left right supp supp'
    same fn cp pl pl' oa ln acc card
  have dp := card.2.1.transitive _ cp _ supp.critical
  haveₛ⟨_,crit,_⟩ := left.critical
  have ld := crit.limit_l Z left.map
  haveₛ⟨pa,lim,V,lv,ht,low,cut⟩ := card.successor_level_l Z hw ld oa ln dp small acc
  have old := cut.agree_l Z hw lim lv ht dp low
  have agree := same.low_level_l Z source target old
  have ne : Nonempty {x // M.mem x V} := ⟨⟨d,agree.index⟩⟩
  have kp := ZFCMinus.models_kp_l (cut.model_l Z hw ld lim lv ht dp low
    (ja_value_mem_l K₀ pa lv ln) ne)
  refine ⟨V,old,agree,low,?_⟩
  intro γ dg gp
  have no {Y j L F} (step : Eg_edge_d k ω X Y j d L F) : ¬ Eg_generator_d ω X j d γ := by
    haveₛ⟨_,h,_⟩ := step.critical
    haveₛ⟨g,g',gv,fn,gg,dg'⟩ := h.single_seed_l Z step.map lim.1 lv agree.sub
      agree.index kp (lim.1.mem gp) ((ht _).mp gp).1 dg (low _ gp)
    haveₛ⟨n,q,f,_,nw,inj,_,fv,ff,val⟩ := h.tuple_l Z step.map hw lim.1 lv agree.sub
      agree.index dg gv fn gg dg'
    exact fun gen => gen ⟨n,nw,q,inj,f,agree.sub _ fv,ff,val⟩
  exact ⟨no left,no right⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
