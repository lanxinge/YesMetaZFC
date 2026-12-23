import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCover

/-! # 内部可逼近壳中不良基的必要条件

商不良基时，共同后继 b 的共尾度为 ω，内部覆盖在 b 处给出连续性，
像序数的共尾度也为 ω。若上方后继有不可数共尾度，或壳图在 b 处
不连续，则零次商实际良基。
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
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (raw : Ew_raw_d ω d ζ X X F G R)
include hw ld lb lv ht db num cut map dz seq fam raw
variable (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p) (dc : Dc_d I ω)
    (tn : M.TransitiveSet N) (full : Ra_delta_map_d k N U σ)
    (bij : M.IsSetBijectionFromTo I σ N H) (cover : Fc_internal_d I ω H)
    (res : M.IsRestrictionOf I π σ V) (bt : Rd_entry_d b θ σ)
include rv gen dc tn full bij cover res bt

theoremₛ Ew_raw_d.continuity_l (ill : ¬ Wf_rel_d G R) :
    M.IsCofinality I ω b ∧ Ra_image_union_d π b θ ∧ M.IsCofinality I ω θ := by
  have cf := Classical.byContradiction fun unc =>
    ill (raw.uncountable_l Z hw ld lb lv ht db num cut map dz seq fam rv gen dc unc)
  exact ⟨cf,full.internal_sup_l Z hw tn bij cover res map (fun i ib => ((ht i).mp ib).1) bt cf⟩

theoremₛ Ew_raw_d.uncountable_target_l (unc : ¬ M.IsCofinality I ω θ) : Wf_rel_d G R :=
  Classical.byContradiction fun ill => unc
    (raw.continuity_l Z hw ld lb lv ht db num cut map dz seq fam rv gen dc tn full bij cover res bt ill).2.2

end YesMetaZFC.SetTheory.LargeCardinal
