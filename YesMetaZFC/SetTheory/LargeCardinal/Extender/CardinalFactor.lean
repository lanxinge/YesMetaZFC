import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFixed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFloor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexData
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor

/-! # 短商与行号层的共同后继基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' γ f i b r A t h w α χ L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在可接受索引层的基数 r 以下，若所有生成元都低于 w < r，
直接构造支撑 w 的短商，并在其中求 w 的后继基数。
短商和原索引层对这一后继以及全部较小序数的可编号性给出同一答案。 -/
theoremₛ Eg_index_d.short_successor_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d d' χ L) (acc : Ra_acceptable_d k A L)
    (dr : M.mem d r) (card : Ra_card_d r X) (wr : M.mem w r)
    (bound : Eg_bound_d ω X j d r w) :
    Ra_height_d L X ∧ ∃ U i f α b, Eg_cut_d k ω X Y j d w U i f ∧ Wd_crit_d I X i d b ∧ M.MemberSubset r b ∧
      (∀ t, M.mem t r → Rd_entry_d t t f) ∧ Ra_card_d r U ∧
      M.mem w α ∧ M.MemberSubset α r ∧ Ra_card_d α U ∧ Ra_local_size_d w α U ∧
      Ra_card_d α X ∧ Ra_local_size_d w α X := by
  haveₛ⟨map,fin,ld,hull⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cl,top,num,all,_⟩ := idx
  haveₛ⟨_,ht,_,_,same,_⟩ :=
    hull.indexed_floor_l Z hw og ly lx acc cl top num map fin crit dc all
  have ol := top.2.1
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have src := ja_generated_source_l Z hw ol lx crit.source
  have rl := ol.transitive r ((ht r).mpr ⟨card.1,card.2.1⟩)
  have wl : M.MemberSubset w L := fun _ h => rl _ (card.2.1.transitive _ wr _ h)
  have wd : M.MemberSubset w d' := fun _ h => ld _ (wl _ h)
  haveₛ⟨U,i,f,cut⟩ := hull.cut_l Z hw ol lx map ty crit ld wl
  have fix := cut.fixed_l Z hw src map ty crit wd card.2.1 bound
  haveₛ⟨b,point,rb,_⟩ := cut.critical_l Z hw src map ty crit wd dr card.2.1
    (fun _ h => ld _ (rl _ h)) bound
  have bu := cut.first.inject.1.output_mem_of_pairMember point.image
  have ru : M.mem r U := by
    rcases KP.ordinal_trichotomy_l k card.2.1 point.ordinal_image with eq | lt | gt
    · exact eq.symm ▸ bu
    · exact cut.target _ bu _ lt
    exact (KP.mem_irrefl_d k _ (rb _ gt)).elim
  have lev : Ra_level_d A Y := ⟨γ,og,ly⟩
  have cy := same.card_l Z tx src.closed hull.closed card
  have cu := cut.next.fixed_card_l Z lev fix cy ru
  haveₛ⟨_,_,_,_,⟨_,ou,lu⟩,_⟩ := cut.first.passive_l Z hw ol lx cut.target cut.cofinal ⟨d,crit.source⟩
  haveₛ⟨α,wa,_,next,size⟩ := ja_internal_next_l Z ou lu (card.2.1.mem wr)
    (cut.target _ ru _ wr) card.2.1 ru (cu.2.2 _ wr)
  haveₛ⟨ar,old,small⟩ := same.fixed_successor_l Z tx src.closed lev
    cut.target cut.next cut.upper fix card wr next size
  exact ⟨ht,U,i,f,α,b,cut,point,rb,fix,cu,wa,ar,next,size,old,small⟩

end YesMetaZFC.SetTheory.LargeCardinal
