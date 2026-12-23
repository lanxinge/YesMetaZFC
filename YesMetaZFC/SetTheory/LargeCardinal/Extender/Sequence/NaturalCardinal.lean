import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ZCut
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.LowFragment

/-! # 供体基数与非 Z 型缺位截点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' γ f P i x b r A t h v w α χ L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 给定供体基数 r，实际求出截到 r 的短商及其自然长度。
若自然长度严格较小，就给出一个具体的非 Z 型自然截点，
其应有的索引在两个位置均无法出现。 -/
theoremₛ Eg_index_d.natural_cardinal_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d d' χ L)
    (pred : ∀ x, M.mem x X → (M.mem x P ↔ M.mem x A)) (ht : Ra_height_d L X)
    (acc : Ra_acceptable_d k P L) (test : Eg_test_bound_d d L X b)
    (dr : M.mem d r) (card : Ra_card_d r X) :
    ∃ U i f w, Eg_cut_d k ω X Y j d r U i f ∧ (∀ t, M.mem t r → Rd_entry_d t t f) ∧
      Eg_natural_d ω X j d b r w ∧ Eg_natural_d ω X i d b r w ∧
      (w = r ∨ M.mem w r ∧ Eg_short_gap_d k ω P X Y j d b r w ∧
        ∃ v α, M.mem v r ∧ (v = w ∨ M.SuccessorOf w v) ∧ M.MemberSubset α r ∧
          Ra_card_d α X ∧ Eg_missing_cut_d k ω P X Y j d b v α) := by
  haveₛ⟨map,_,ld,hull⟩ := idx.recover_l Z hw
  haveₛ⟨_,lx,ly,_,crit,_,_,top,_⟩ := id idx
  have ol := top.2.1
  have src := ja_generated_source_l Z hw ol lx crit.source
  have ty := ja_value_trans_l K ly
  have ord := card.2.1
  have rl := ol.transitive r ((ht r).mpr ⟨card.1,ord⟩)
  have rd : M.MemberSubset r d' := fun _ h => ld _ (rl _ h)
  haveₛ⟨U,i,f,cut⟩ := hull.cut_l Z hw ol lx map ty crit ld rl
  have fix := cut.fixed_l Z hw src map ty crit rd ord (fun _ h _ => h)
  have ob : M.IsOrdinal b := test.2.2.2.elim (fun eq => eq.symm ▸ ol) (fun h => h.2.1)
  haveₛ⟨w,nat,ow,bw,wr,high,stop⟩ := eg_natural_l Z ob ord (test.below_l Z ol dr card) ω X j d
  refine ⟨U,i,f,w,cut,fix,nat,(cut.natural_l Z hw ol lx map ty crit ord rd).mpr nat,?_⟩
  rcases KP.ordinal_trichotomy_l k ow ord with eq | lt | gt
  · exact .inl eq
  · have gap := idx.obstruction_l Z hw pred acc test card bw lt high
    exact .inr ⟨lt,gap,gap.non_z_l Z ord lt stop⟩
  exact (KP.mem_irrefl_d k _ (wr _ gt)).elim

end YesMetaZFC.SetTheory.LargeCardinal
