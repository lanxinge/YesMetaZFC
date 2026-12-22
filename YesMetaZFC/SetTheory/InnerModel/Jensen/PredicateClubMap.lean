import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.Ideal.ClubAgreement

/-! # 固定一条 club 的有界嵌入保留滤子 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
open Ideal
variable {θ F : M.Domain}

theoremₛ Ra_fin_map_d.delta_l (m : Ra_fin_map_d k X A Y B f) (lx : Ra_level_d A X)
    (ty : M.TransitiveSet Y) (ne : ∃ x, M.mem x X) : Ra_delta_map_d k X Y f := by
  obtain_dep ⟨x,xx⟩ := ne
  obtain_dep ⟨_,_,_,_,_,_,_,_,sx,sy,g⟩ := m.traces_l Z lx ty xx
  obtain_dep ⟨_,_,h⟩ := lx
  exact ⟨m.inject,fun {_ _} => g.base_l I k sx sy (ja_value_trans_l K h) ty⟩

theoremₛ Ra_delta_map_d.club_l (m : Ra_delta_map_d k X Y f) (hw : M.IsOmega ω)
    (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ) (fil : Oc_club_filter_d θ F)
    (club : Oc_club_d θ E) (tt : Rd_entry_d θ θ f) (fix : ∀ i, M.mem i E → Rd_entry_d i i f)
    (xy : Rd_entry_d x y f) : M.mem x F ↔ M.mem y F := by
  apply fil.agree_l I Z hw wt reg club
  · transferₛ via m.delta using [xy,tt] reading Formula.satisfies_subset_iff
  · intro i ie
    transferₛ via m.delta using [fix i ie,xy] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.InnerModel
