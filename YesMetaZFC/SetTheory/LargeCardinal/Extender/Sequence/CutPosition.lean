import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportUniqueness

/-! # 任意供体基数截点的实际后继索引
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' γ f i b r A t h α χ L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 即使尚不知道截点 r 的平凡补全出现在哪里，也能先在短商里
算出真正的后继索引。r 的像是一个严格更大的内部基数。 -/
theoremₛ Eg_index_d.cardinal_index_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d d' χ L) (ht : Ra_height_d L X)
    (dr : M.mem d r) (card : Ra_card_d r X) (cut : Eg_cut_d k ω X Y j d r U i f) :
    ∃ α, Eg_cut_index_d k ω X Y j d r α := by
  haveₛ⟨map,_,ld,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,lx,ly,_,crit,_,_,top,_⟩ := idx
  have ol := top.2.1
  have src := ja_generated_source_l Z hw ol lx crit.source
  have rl := ol.transitive r ((ht _).mpr ⟨card.1,card.2.1⟩)
  have rd : M.MemberSubset r d' := fun _ h => ld _ (rl _ h)
  haveₛ⟨b,point,rb,_⟩ := cut.critical_l Z hw src map (ja_value_trans_l K ly) crit rd
    dr card.2.1 rd (fun _ h _ => h)
  haveₛ⟨t,tu,rt⟩ := cut.first.inject.1.2.2 _ card.1
  have big := cut.first.card_l Z src.transitive cut.cofinal rt card
  have bt : M.mem b t := by
    transferₛ from dr via cut.first.delta using [point.image,rt] reading Formula.satisfies_mem_iff
  have lt := KP.ordinal_mem_transitive_of_subset_l k card.2.1 point.ordinal_image rb big.2.1.transitive bt
  haveₛ⟨_,_,_,_,⟨_,ou,lu⟩,_⟩ := cut.first.passive_l Z hw ol lx cut.target cut.cofinal ⟨r,card.1⟩
  haveₛ⟨α,ra,_,next,size⟩ := ja_internal_next_l Z ou lu card.2.1
    (cut.target _ tu _ lt) big.2.1 tu (big.2.2 _ lt)
  exact ⟨α,U,i,f,cut,ra,next,size⟩

end YesMetaZFC.SetTheory.LargeCardinal
