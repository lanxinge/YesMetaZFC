import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageRankImage

/-! # 在商中按序数标签截出下一行的真实理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ γ' f f' P i x y a b δ A V n z : M.Domain}
variable {h H F p v β E B J L Q T U W G V' a' ρ τ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (src : Rth_positive_d k ω c X A ρ a p W) (tab : Rth_positive_d k ω b Y E τ a' p' T)
include dst keep img aa pp src tab

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 由层内带序数标签的上界表恢复商中全部新实参的真实理论。
若像表有多余条目，截点本身是某个多余条目的标签。 -/
theoremₛ Eu_action_d.rank_cut_l (cover : M.MemberSubset W V)
    (ranks : Rst_ranks_d k ω X A ρ (Rp_value_d k act.quot.source.model kind h)
      (Rst_ask_d k ω c X a p) V γ f)
    (vv : Rd_entry_d V V' j) (gg : Rd_entry_d γ γ' j) (ff : Rd_entry_d f f' j) :
    M.mem T Y ∧ (T = V' ∨ ∃ δ, M.mem δ γ' ∧
      ∀ z, M.mem z T ↔ M.mem z V' ∧ ∃ i, M.mem i δ ∧ Rd_entry_d z i f') := by
  have uq := act.quot
  haveₛ⟨⟨_,_,⟨_,_,lx⟩,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have map := act.elementary.s0_l I
  have out {x z} (xz : Rd_entry_d x z j) := map.inject.1.output_mem_of_pairMember xz
  have ord := (map.ordinal_l k uq.source.model uq.target (ja_value_trans_l K lx)
    uq.collapse.transitive gg).mp ranks.ordinal
  have labels : Rst_labels_d V' γ' f' := by
    transferₛ from ranks.total via (act.bounded_l Z).delta
      using [vv,gg,ff,rst_labels_delta_l] reading rst_labels_sat_l
  have sub := act.upper_table_l Z top dst keep img aa pp src tab cover vv
  refine rst_cut_l Z ob ly (out vv) (out gg) (out ff) ord labels sub ?_
  intro y z i v yt zv no iv vg yi zv'
  exact act.ranks_image_l Z top dst keep img aa pp src tab hx gen cover ranks vv gg ff yt zv no
    i iv yi v vg zv'

/-- 在源层内能取得上述资料时，目标把整张高一行理论收为成员。
所用的表、序数界和标签图均沿实际对角图取像。 -/
theoremₛ Eu_action_d.rank_table_l (cover : M.MemberSubset W V)
    (ranks : Rst_ranks_d k ω X A ρ (Rp_value_d k act.quot.source.model kind h)
      (Rst_ask_d k ω c X a p) V γ f)
    (vx : M.mem V X) (gx : M.mem γ X) (fx : M.mem f X) : M.mem T Y := by
  have fn := act.elementary.inject.1
  haveₛ⟨_,_,vv⟩ := fn.2.2 _ vx
  haveₛ⟨_,_,gg⟩ := fn.2.2 _ gx
  haveₛ⟨_,_,ff⟩ := fn.2.2 _ fx
  exact (act.rank_cut_l Z top dst keep img aa pp src tab hx gen cover ranks vv gg ff).1

end YesMetaZFC.SetTheory.LargeCardinal
