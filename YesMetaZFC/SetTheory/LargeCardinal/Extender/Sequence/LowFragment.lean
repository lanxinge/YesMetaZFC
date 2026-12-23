import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestLevel
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences

/-! # 基数截面降到后继层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X S d γ P x a b r A h H F p m L T N K C : M.Domain}

/-- 覆盖 H 中全部测试的长度 r 的片段，连同容纳它的实际后继层。
若 r 已是顶基数，则该层为整个供体。 -/
def Eg_cardinal_slice_d (ω P L F X H r : M.Domain) : Prop :=
  ∃ γ N T, Eg_test_bound_d r L X γ ∧ M.IsLimitOrdinal γ ∧ InnerModel.Ja_value_d P γ N ∧
    Ra_height_d γ N ∧ Ra_agree_d r N X ∧ M.mem H N ∧ M.mem T N ∧ Eg_piece_d ω r F H T

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把较高层中的片段降到 r 的后继层。只需低层 N 在 r 上与高层 X
有相同子集。支撑全在 N 中的有限列空间里，测试只取自 H。 -/
theoremₛ Eg_piece_d.lower_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal γ) (ln : InnerModel.Ja_value_d C γ N)
    (wx : M.mem ω N) (cx : Rd_closed_d X) (same : Ra_agree_d r N X)
    (hn : M.mem H N) (tx : M.mem T X) (piece : Eg_piece_d ω r F H T) :
    M.mem T N := by
  have cn := (ja_value_closed_l K lim.1 ln).1
  haveₛ⟨S,sn,seq⟩ := ja_fseq_space_l Z hw lim ln wx same.index
  haveₛ⟨P,pn,prod⟩ := ja_prod_l k cn sn hn
  refine same.subset_l k cn cx pn tx fun p pt => ?_
  haveₛ⟨m,mw,a,inj,x,xh,key,_⟩ := (piece p).mp pt
  exact (prod p).mpr ⟨a,(seq a).mpr ⟨m,mw,fn0_function_l k inj.1⟩,x,xh,key⟩

theoremₛ Eg_test_bound_d.below_l (ol : M.IsOrdinal L)
    (dl : Eg_test_bound_d d L X b) (dr : M.mem d r) (card : Ra_card_d r X) :
    M.MemberSubset b r := by
  have ob : M.IsOrdinal b := dl.2.2.2.elim (fun h => h.symm ▸ ol) (fun h => h.2.1)
  rcases KP.ordinal_trichotomy_l k ob card.2.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact card.2.1.transitive _ lt
  exact (card.2.2 d dr (dl.2.2.1 r gt)).elim

/-- 供体行号为 L，H 是 d 的测试层。若 r 是 d 与 L 之间的供体基数，
则 b ≤ r，故 H 本身属于同一序列上任意高于 r 的层。 -/
theoremₛ Eg_test_bound_d.nested_l (ol : M.IsOrdinal L)
    (dl : Eg_test_bound_d d L X b) (lh : InnerModel.Ja_value_d A b H)
    (dr : M.mem d r) (card : Ra_card_d r X)
    (og : M.IsOrdinal γ) (rg : M.mem r γ) (ln : InnerModel.Ja_value_d A γ N) :
    M.mem H N := by
  have ob : M.IsOrdinal b := dl.2.2.2.elim (fun h => h.symm ▸ ol) (fun h => h.2.1)
  have bg := KP.ordinal_mem_transitive_of_subset_l k ob card.2.1
    (dl.below_l Z ol dr card) og.transitive rg
  exact ja_value_mem_l K bg lh ln

/-- r 的内部后继存在时取后继层，否则取整个供体。该层同时包含
较小的测试层和给定片段，且保持供体中全部 r 子集。 -/
theoremₛ Eg_piece_d.successor_l (hw : M.IsOmega ω) (wr : M.mem ω r)
    (lim : M.IsLimitOrdinal L) (lx : InnerModel.Ja_value_d A L X)
    (ht : Ra_height_d L X) (acc : Ra_acceptable_d k A L)
    (bound : Eg_test_bound_d d L X b) (lh : InnerModel.Ja_value_d A b H)
    (dr : M.mem d r) (card : Ra_card_d r X) (tx : M.mem T X) (piece : Eg_piece_d ω r F H T) :
    ∃ γ N, Eg_test_bound_d r L X γ ∧ M.IsLimitOrdinal γ ∧ InnerModel.Ja_value_d A γ N ∧
      Ra_height_d γ N ∧ Ra_agree_d r N X ∧ M.mem H N ∧ M.mem T N := by
  have rl := (ht _).mpr ⟨card.1,card.2.1⟩
  haveₛ lr := card.limit_l via [lim.1]
  haveₛ⟨γ,next⟩ := eg_test_bound_l Z lim.1 lx ht rl
  haveₛ⟨lg,N,ln,hn,same⟩ := next.layer_l Z hw lr lim lx ht acc
  have hn' := bound.nested_l Z lim.1 lh dr card lg.1 next.1 ln
  have wn := ja_value_trans_l K ln _ same.index _ wr
  exact ⟨γ,N,next,lg,ln,hn,same,hn',piece.lower_l Z hw lg ln wn
    (ja_value_closed_l K lim.1 lx).1 same hn' tx⟩

end YesMetaZFC.SetTheory.LargeCardinal
