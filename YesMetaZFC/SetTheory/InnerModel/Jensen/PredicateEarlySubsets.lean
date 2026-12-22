import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapProjection

/-! # 把前驱中的有界子集降回旧层

前驱不增加 κ 的子集。若 D 在旧层里有到 κ 的单射，同一结论就对 D 成立。
单射像在前驱内形成，原像在旧层内解码，无需任何幂集公理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (kx : M.mem κ X)
include oa lx kx

theoremₛ Ra_power_cut_d.subset_l (s : Ra_power_cut_d A a X κ c U) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f D κ) (eu : M.mem E U) (sub : M.MemberSubset E D) :
    M.mem E X := by
  have inc := ja_value_mono_l K s.above lx s.level
  obtain_dep ⟨B,bu,bk,dec⟩ := ja_compress_subset_l Z s.ordinal s.level (inc _ kx) (inc _ fx) inj eu sub
  exact ja_preimage_mem_l Z oa lx fx (s.old B bu bk) dec

include Z in
theoremₛ Ra_power_cut_d.initial_l (s : Ra_power_cut_d A a X κ c U)
    (small : Ra_local_size_d κ θ X) (it : M.mem i θ)
    (eu : M.mem E U) (sub : M.MemberSubset E i) : M.mem E X := by
  obtain_dep ⟨f,fx,inj⟩ := small i it
  exact s.subset_l Z oa lx kx fx ((co_inj0_iff_l k).mp inj) eu sub

end YesMetaZFC.SetTheory.InnerModel
