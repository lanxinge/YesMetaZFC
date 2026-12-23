import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFloor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 后继索引两侧的 ZFC 层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' A h D α β χ E K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc bound

/-- β 是目标计算的 χ 的后继。索引层 X 夹在 J_d 和 J_{j(d)}
之间，最上层对 X 的所有旧集合都不添子集。 -/
theoremₛ Eg_hull_d.indexed_models_l :
    M.IsLimitOrdinal β ∧ Ra_local_size_d χ β X ∧ Ra_agree_d χ X Y ∧ ∃ D E,
      InnerModel.Ja_value_d A d D ∧ Rd_entry_d D E j ∧ InnerModel.Ja_value_d A d' E ∧
      M.mem D X ∧ Ra_agree_d χ X E ∧ Ra_height_d d D ∧
      ∃ nd ne, (rt_model_l D nd).Models ZFC ∧ (rt_model_l E ne).Models ZFC := by
  haveₛ⟨lim,_,_,low,agree,D,E,ld,de,xe⟩ := span.indexed_floor_l via []
  have ty := ja_value_trans_l K ly
  have dx := emb.inject.1.input_mem_of_pairMember de
  have ey := emb.inject.1.output_mem_of_pairMember de
  haveₛ⟨_,_,_,hist,_⟩ := emb.history_l Z fin (ja_value_trans_l K lx)
    (ja_value_closed_l K lim.1 lx) crit.ordinal ld crit.image de
  have co := span.cofinal_l Z hw (ja_generated_source_l Z hw lim.1 lx crit.source) emb crit.image
  have same : Ra_agree_d χ X E :=
    ⟨agree.index,xe,agree.small,fun _ h => agree.power _ (ty _ ey _ h)⟩
  exact ⟨lim,low,agree,D,E,ld,de,(ra_history_sound_l Z hist).1,dx,same,
    crit.critical_models_l Z hw emb lim.1 lx ty co acc agree ld de (xe _ dx)⟩

end YesMetaZFC.SetTheory.LargeCardinal
