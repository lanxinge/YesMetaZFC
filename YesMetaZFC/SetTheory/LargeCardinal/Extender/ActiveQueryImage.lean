import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage

/-! # 共尾像中不能有过高的活动回答

把每一份目标证书包在一个传递像集里。将旧谓词在原像上的迹搬到目标，
即可用有界公式把整份证书的测试范围限制在一个低层的像中。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}

variable (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (map : Ra_delta_map_d k X X' j₀) (co : Ra_cofinal_d X' j₀)
    (cl : Ra_closed_d H X) (fin : Ra_fin_map_d k X H X' H' j₀)
include ob lx map co cl fin

include Z in
theoremₛ Eg_limited_d.upper_l (vx : M.MemberSubset V X) (bound : Eg_limited_d X H V) (sub : M.MemberSubset H' X')
    (yes : Eg_yes_d X' H' a x) : ∃ T, M.mem T V ∧ ∃ T', Rd_entry_d T T' j₀ ∧ M.mem x T' := by
  obtain_dep ⟨p,ph,t,_,tag,ξ,_,γ,_,code⟩ := yes
  obtain_dep ⟨D,D',dd,_,td,pd⟩ := fin.cover_l Z ⟨β,ob,lx⟩ co [p] (by simpa using sub p ph) ⟨p,sub p ph⟩
  have dx := map.inject.1.input_mem_of_pairMember dd
  obtain_dep ⟨Q,cut⟩ := ra_cut_exists_l k H D
  obtain_dep ⟨Q',_,qq⟩ := map.inject.1.2.2 Q (cl.2 D dx Q cut)
  obtain_dep ⟨T,tv,small⟩ := bound D dx
  obtain_dep ⟨T',_,tt⟩ := map.inject.1.2.2 T (vx _ tv)
  have cover : Eg_responses_d D' Q' T' := by
    transferₛ from (small Q cut) via map.delta using [dd,qq,tt,eg_responses_delta_l] reading eg_responses_sat_l
  have c := se_quad_l.mp code
  have pp := pd p (by simp)
  have tag' := tag
  obtain_dep ⟨_,_,_,pair⟩ := tag'
  obtain ⟨_,_,ad,xd⟩ := c.mem_l td (pair.mem_l M td pp).2
  exact ⟨T,tv,T',tt,cover a ad x xd (Eg_yes_d.restrict_l td (fin.cut dd qq cut) c tag pp ph)⟩

end YesMetaZFC.SetTheory.LargeCardinal
