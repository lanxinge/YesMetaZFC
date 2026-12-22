import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageCofinality
import YesMetaZFC.SetTheory.FinitaryCover
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableTrace

/-! # 内部覆盖推出逆坍塌在可数共尾度处连续

设 A 在 b 中可数共尾。用一个属于壳的集合 P 包含 σ[A]，且 P 是壳的子集。
于是 P 的原像在 b 内共尾。这个断言有界，送出后每个高点都可由 P 中
一点越过，而 P 中的点本来就在像域中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private set_predicate Ra_above_d / ra_above_m (b P) in M :=
  ⟪∀ x ∈ b, ∃ y ∈ P, y ∈ b ∧ x ∈ y⟫

private theoremₛ ra_above_delta_l {l} (b P : Term l) : (ra_above_m b P).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.mem ..) (.mem ..)))

theoremₛ Ra_delta_map_d.internal_continuity_l (hw : M.IsOmega ω) (tn : M.TransitiveSet N)
    (map : Ra_delta_map_d k N W σ) (bij : M.IsSetBijectionFromTo I σ N H)
    (cover : Fc_internal_d I ω H) (bt : Rd_entry_d b θ σ) (cf : M.IsCofinality I ω b) :
    Ra_image_union_d σ b θ := by
  obtain_dep ⟨A,⟨lb,ab,un⟩,size⟩ := (ZF.cf_omega_countable_l I Z hw).mp cf
  have bn := map.inject.1.input_mem_of_pairMember bt
  have an : M.MemberSubset A N := fun x h => tn b bn x (ab x h)
  obtainₛ f,res := ⟪σ ↾ A⟫ using I
  have fn := res.isSetFunctionFromTo bij.1.1 an
  obtainₛ D,ran := ⟪ranₛ(f)⟫ via fn
  have dh : M.MemberSubset D H := fun y h =>
    ((ran y).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨P,ph,dp,sub⟩ := cover D dh (ZF.range_size_l I Z (hw.isOrdinal k) size fn ran)
  obtain_dep ⟨Q,_,qp⟩ := bij.2 P ph
  have low : Ra_above_d b Q := by
    intro x xb
    obtain_dep ⟨y,ya,xy⟩ := (un x).mp xb
    obtain_dep ⟨z,_,yz⟩ := fn.2.2 y ya
    have zp := dp z ((ran z).mpr ⟨y,yz⟩)
    have image := ((res.2 y z).mp yz).2
    refine ⟨y,?_,ab y ya,xy⟩
    transferₛ from zp via map.delta using [image,qp] reading Formula.satisfies_mem_iff
  have high : Ra_above_d θ P := by
    transferₛ from low via map.delta using [bt,qp,ra_above_delta_l] reading ra_above_sat_l
  have ot : M.IsOrdinal θ := by
    transferₛ from lb.1 via map.delta using [bt,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  apply map.continuous_l Z bt ot
  intro x xt
  obtain_dep ⟨y,yp,yt,xy⟩ := high x xt
  obtain_dep ⟨z,_,zy⟩ := bij.2 y (sub y yp)
  exact ⟨z,y,zy,yt,xy⟩

theoremₛ Ra_delta_map_d.internal_sup_l (hw : M.IsOmega ω) (tn : M.TransitiveSet N)
    (full : Ra_delta_map_d k N U σ) (bij : M.IsSetBijectionFromTo I σ N H)
    (cover : Fc_internal_d I ω H) (res : M.IsRestrictionOf I π σ V)
    (map : Ra_delta_map_d k V W π) (bv : M.MemberSubset b V)
    (bt : Rd_entry_d b θ σ) (cf : M.IsCofinality I ω b) :
    Ra_image_union_d π b θ ∧ M.IsCofinality I ω θ := by
  obtain ⟨_,⟨lb,_,_⟩,_⟩ := (ZF.cf_omega_countable_l I Z hw).mp cf
  have all := full.internal_continuity_l Z hw tn bij cover bt cf
  have sup : Ra_image_union_d π b θ := fun x => (all x).trans
    (exists_congr fun i => and_congr_right fun ib => exists_congr fun y =>
      and_congr ((res.2 i y).trans (and_iff_right (bv i ib))).symm Iff.rfl)
  have lt : M.IsLimitOrdinal θ := by
    transferₛ from lb via full.delta using [bt,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  exact ⟨sup,(sup.cofinality_l Z map lb bv lt ω).mp cf⟩

end YesMetaZFC.SetTheory.InnerModel
