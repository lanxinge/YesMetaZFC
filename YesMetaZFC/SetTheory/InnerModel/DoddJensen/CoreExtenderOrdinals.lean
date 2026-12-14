import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderClub

/-! # 过渡映射不降低任何序数

用背景内部的成员归纳，归纳公式直接引用两段支撑之间的项定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw
namespace Dj_long_d
variable (s : Dj_long_d k ω κ X θ Y j α) (t : Dj_long_d k ω κ X θ Y j β)
  (sub : M.MemberSubset α β)
include s t sub

theoremₛ link_ord_l (xy : Dj_link_d k ω κ j α β x y) : M.IsOrdinal x ↔ M.IsOrdinal y := by
  have tr := s.link_delta_l C hw t sub (n := 1) (φ := KP.ord0_m .newest) (KP.ord0_delta_l ..)
    (by simp -implicitDefEqProofs) ⟨fun _ => x,fun _ => x⟩ ⟨fun _ => y,fun _ => y⟩ (fun _ => xy)
  exact (KP.ord0_sat_l k ..).symm.trans (tr.trans (KP.ord0_sat_l k ..))

theoremₛ link_above_l (xy) (ox : M.IsOrdinal x) : M.MemberSubset x y := by
  let φ : UnarySchema 5 := ⟨closedₛ .imp (KP.ord0_m .newest) (.forallE (.imp
    (dj_link_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)
    (Formula.subset (.bound 1) .newest)))⟩
  let ρ : Env M 5 := ⟨fun i => [ω,κ,j,α,β].get i,fun _ => ω⟩
  have read a : φ.denote ρ a ↔ M.IsOrdinal a → ∀ b, Dj_link_d k ω κ j α β a b → M.MemberSubset a b := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,KP.ord0_sat_l k,Formula.satisfies_forall_iff,
      dj_link_sat_l k,Formula.satisfies_subset_iff]
    rfl
  apply (read x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x) ox y xy
  intro a ih
  apply (read a).mpr
  intro oa b ab c ca
  have oc := oa.mem ca
  obtain_dep ⟨d,cd⟩ := s.link_total_l C hw t sub (dj_core_ordinal_l Z c oc)
  exact ordinal_down_l k oc ((s.link_ord_l C hw t sub ab).mp oa)
    ((read c).mp (ih c ca) oc d cd) ((s.link_mem_l C hw t cd ab).mp ca)

end Dj_long_d

end YesMetaZFC.SetTheory.InnerModel
