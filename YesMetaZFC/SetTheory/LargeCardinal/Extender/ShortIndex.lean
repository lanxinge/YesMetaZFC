import YesMetaZFC.SetTheory.LargeCardinal.Extender.RowDefect
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion

/-! # 将新行长的压缩图收回供体低层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d γ f P b A V h D F p μ E B L W N π : M.Domain}
variable {θ K C : M.Domain}

/-- 在供体的 d⁺ 层上用该行作超幂，所得传递模型中已有行长的压缩图。 -/
def Eg_short_index_d (l : M.Models KP) (ω N B d L F : M.Domain) : Prop :=
  ∃ θ V W π μ, M.mem d θ ∧ Ra_card_d θ N ∧ Ra_local_size_d d θ N ∧
    InnerModel.Ja_value_d B θ V ∧ Ra_height_d θ V ∧ Ra_agree_d d V N ∧
    Eg_edge_d l ω V W π d L F ∧ M.mem μ L ∧ Ra_number_d μ W L

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 新索引若在后继中可压小，它严格低于临界点的像。压缩图作为低序数
乘积的子集，已落在 J_{j(d)} 中。因此限制作用图时不会丢失该见证。 -/
theoremₛ Eg_edge_d.short_index_l (hw : M.IsOmega ω)
    (edge : Eg_edge_d k ω X Y j d L F) (fin : Ra_fin_map_d k X A Y D j)
    (cl : Ra_closed_d A X) (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d D γ Y)
    (acc : Ra_acceptable_d k D γ) (bad : ¬ Ra_card_d L Y)
    (dt : M.mem d θ) (card : Ra_card_d θ N) (num : Ra_local_size_d d θ N)
    (lv : InnerModel.Ja_value_d B θ V) (ht : Ra_height_d θ V)
    (own : Ra_agree_d d V N) (low : Ra_agree_d d V X)
    (lc : InnerModel.Ja_value_d A d C) (hc : Ra_height_d d C) (cv : M.mem C V) :
    Eg_short_index_d k ω N B d L F := by
  haveₛ⟨b,crit,sub⟩ := edge.critical
  have co := edge.hull.cofinal_l Z hw edge.src edge.map crit.image
  have big := edge.map.card_l Z edge.src.transitive co crit.image
    (crit.card_l Z edge.map (fun _ h => h) crit.source)
  have lb : M.mem L b := by
    rcases KP.ordinal_trichotomy_l k edge.length crit.ordinal_image with e | h | h
    · exact (bad (e.symm ▸ big)).elim
    · exact h
    exact (KP.mem_irrefl_d k _ (sub _ h)).elim
  have ly' := edge.target _ big.1 _ lb
  have miss : ∃ μ, M.mem μ L ∧ Ra_number_d μ Y L := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨ly',edge.length,fun μ h f => none ⟨μ,h,f⟩⟩
  haveₛ⟨μ,ml,f,fy,inj⟩ := miss
  haveₛ⟨E,_,ce⟩ := edge.map.inject.1.2.2 C (low.sub _ cv)
  haveₛ⟨_,_,_,hist,_⟩ := edge.map.history_l Z fin edge.src.transitive cl crit.ordinal lc crit.image ce
  have le := (ra_history_sound_l Z hist).1
  have he := edge.map.height_l k crit.image ce hc
  haveₛ⟨bg,_⟩ := he.inside_l Z crit.ordinal_image le crit.ordinal_image og ly big.1
  have bl := he.nonempty_limit_l Z crit.ordinal_image le ((he _).mp lb).1
  haveₛ⟨P,pe,prod⟩ := ja_prod_l k (ja_value_closed_l K bl.1 le).1
    ((he _).mp lb).1 ((he _).mp (bl.1.transitive _ lb _ ml)).1
  have fe := big.subset_l Z hw og ly bg bl le he acc pe fy (fun _ p => (prod _).mpr (inj.1.1 _ p))
  haveₛ⟨W,π,res,row,union⟩ := edge.restrict_l Z hw card.2.1 lv low
  have fw := (union f).mpr ⟨C,cv,E,(res.2 C E).mpr ⟨cv,ce⟩,fe⟩
  exact ⟨θ,V,W,π,μ,dt,card,num,lv,ht,own,row,ml,f,fw,inj⟩

/-- 真正的索引超幂若认出 L 是基数，且起始层包含供体的低层，
就会同时读到上述压缩图。因此短索引反例迫使 L 在供体中可压到 d。 -/
theoremₛ Eg_short_index_d.short_l (hw : M.IsOmega ω) (bad : Eg_short_index_d k ω N B d L F)
    (edge : Eg_edge_d k ω X Y j d L F) (xn : M.MemberSubset X N)
    (lx : InnerModel.Ja_value_d B L X) (large : Ra_card_d L Y) : Ra_number_d d N L := by
  haveₛ⟨θ,V,W,π,μ,_,card,num,lv,_,own,row,ml,f,fw,inj⟩ := bad
  by_cases lt : M.mem L θ
  · exact num _ lt
  have tl : M.MemberSubset θ L := by
    rcases KP.ordinal_trichotomy_l k card.2.1 edge.length with e | h | h
    · exact e ▸ fun _ u => u
    · exact edge.length.transitive _ h
    exact (lt h).elim
  have low : Ra_agree_d d V X :=
    ⟨own.index,ja_value_mono_l K tl lv lx,own.small,fun _ h => own.power _ (xn _ h)⟩
  have self : Ra_agree_d d V V := ⟨own.index,fun _ u => u,own.small,fun _ h _ => h⟩
  haveₛ⟨_,crit,_⟩ := row.critical
  haveₛ⟨T,U,tu,fu⟩ := row.hull.cofinal_l Z hw row.src row.map crit.image f fw
  have tv := row.map.inject.1.input_mem_of_pairMember tu
  have target := (row.agreement_l Z hw card.2.1 lv edge self low _ tv U).mp tu
  have fy := edge.target _ (edge.map.inject.1.output_mem_of_pairMember target) _ fu
  exact (large.2.2 _ ml ⟨f,fy,inj⟩).elim

end YesMetaZFC.SetTheory.LargeCardinal
