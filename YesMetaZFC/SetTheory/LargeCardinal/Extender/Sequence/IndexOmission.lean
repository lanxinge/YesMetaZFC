import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.NonCardinalIndex
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberedCardinal

/-! # 后继基数索引在供体中的缺表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ b A V H F w α χ μ T N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若 α 在 N 中是 w 的后继基数，H 的高度严格低于 α，
则任何以 H 为共同测试层、索引为 α 的短行都不能作为集合落入 N。
这里不要求该行来自 N 自己的序列。 -/
theoremₛ Eg_edge_d.index_out_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (wa : M.mem w α) (card : Ra_card_d α N) (size : Ra_local_size_d w α N)
    (lh : InnerModel.Ja_value_d A b H) (ba : M.mem b α) (small : Ra_agree_d d H V)
    (edge : Eg_edge_d k ω V Y j d α F) (cl : M.mem χ α) (bound : Eg_bound_d ω V j d α χ) :
    ¬ M.mem F N ∧ ∃ T, Eg_piece_d ω α F H T ∧ ¬ M.mem T N := by
  haveₛ⟨_,crit,_⟩ := edge.critical
  have wt := card.2.1.transitive _ edge.above _ (crit.above_omega_l Z hw edge.map)
  haveₛ⟨ag,_,X,lx,ht,_⟩ := card.numbered_l Z hw wt og ln wa size acc
  have xn := ja_value_mem_l K ag lx ln
  have hx := ja_value_mem_l K ba lh lx
  have out T (piece : Eg_piece_d ω α F H T) (tn : M.mem T N) : False := by
    haveₛ⟨μ,ma,num⟩ :=
      edge.index_number_l Z hw bound cl lx ht (card.2.1.mem ba) lh hx small og ln card.1 xn tn piece
    exact card.2.2 μ ma num
  haveₛ⟨T,piece⟩ := eg_piece_exists_l Z hw α F H
  refine ⟨fun fn => ?_,T,piece,out _ piece⟩
  have tr := ja_value_trans_l K ln
  haveₛ⟨R,rn,part⟩ := eg_layer_piece_l Z og ln (tr _ card.1 _ wt) card.1 fn (tr _ xn _ hx)
  exact out _ part rn

end YesMetaZFC.SetTheory.LargeCardinal
