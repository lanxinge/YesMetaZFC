import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.NextTerms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairHull
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap

/-! # 临界点不在低参数的像壳中
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g g' P i x b r H F q u B J L Q : M.Domain}
variable {U G ζ q' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 临界点不在值域中。更强地，它不能由任何一个像参数和临界点以下
的有限序数集单值生成，所用次数只需有纯公式的双向保真。 -/
theoremₛ Eu_action_d.omits_l {g g' : Ru_kind M}
    (pres : Rp_map_d act.quot.source.model act.quot.target g g' j)
    (qq : Rd_entry_d q q' j) : M.mem d Y ∧ ¬ Rp_term_d ω d act.quot.target g' q' d := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,crit,_⟩ := act.critical
  have map := act.bounded_l Z
  have move := crit.moves_l Z map
  have dy := uq.collapse.transitive _ (map.inject.1.output_mem_of_pairMember crit.image) _ move
  refine ⟨dy,fun term => ?_⟩
  haveₛ⟨x,xd,_⟩ := term.preimage_l Z uq.source.omega uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive uq.source.amenable.1 (act.elementary.s0_l I)
    pres crit.fixed qq dy
  have low : M.mem x d := by
    transferₛ from move via map.delta using [xd,crit.image] reading Formula.satisfies_mem_iff
  exact KP.mem_irrefl_d k _ (map.inject.1.1.2 _ _ _ (crit.fixed _ low) xd ▸ low)

/-- r 以下逐点固定时，任何不超过 r 的极限末界在逐点像上确界下不动。
这里没有使用末界作为对象也不动。 -/
theoremₛ Eu_action_d.fixed_limit_l (lim : M.IsLimitOrdinal ζ)
    (zd : M.MemberSubset ζ d) (move : Ra_image_union_d j ζ ζ') : ζ' = ζ := by
  haveₛ⟨_,crit,_⟩ := act.critical
  refine Z.1.eq_of_same_members ζ' ζ fun x => (move x).trans ⟨?_,?_⟩
  · rintro ⟨i,iz,u,iu,xu⟩
    obtain rfl := act.elementary.inject.1.1.2 _ _ _ (crit.fixed _ (zd _ iz)) iu
    exact lim.1.transitive _ iz _ xu
  intro xz
  haveₛ⟨i,iz,xi⟩ := lim.2.2 x xz
  exact ⟨i,iz,i,crit.fixed _ (zd _ iz),xi⟩

end YesMetaZFC.SetTheory.LargeCardinal
