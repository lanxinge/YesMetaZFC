import YesMetaZFC.SetTheory.Stationary.FullPCorrespondence
import YesMetaZFC.SetTheory.Stationary.FullExtensionOrdinal

/-! # 目标传递模型的精确序数高度

原始塔中 V_{J(m)} 的序数恰为 J(m) 的前驱。完整低序数识别与扩张内部
坍塌递归恒等性相接，得到 Ord∩P=check(m)，并排除任何额外的非标准高度。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
  (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L U f : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  (iso : Wc_iso_d C L U f)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
include hω rank carrier order generic hE inj full quot iso

theorem fe_p_height_cofinal_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) :
    ∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m) := by
  have limit := regular.isLimitOrdinal
  have ordinals := (fe_collapse_ordinals_l hZFC hω limit rank carrier order generic hE e inj full quot
    iso.function iso.graph_l).1
  have hEm : E.IsOrdinal (e m) := by
    let ρ : Env M 1 := ⟨fun _ => m,fun _ => m⟩
    exact (KP.ord0_sat_l (ZF.modelsKP hE) (image_env_l e ρ) .newest).mp
      ((delta0_image_l e inj full (KP.ord0_delta_l .newest) ρ).mp
        ((KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mpr limit.1))
  obtain ⟨k,hk⟩ := ft_image_total_l Z order generic m
  obtain ⟨W,hW⟩ := ft_image_total_l Z order generic V
  obtain ⟨target,trans,_,_⟩ := ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hW
  have height := (ft_height_exact_l hZFC hω rank carrier order generic above regular strong cofinal hk).2.1
  intro x
  constructor
  · rintro ⟨hx,ordx⟩
    obtain ⟨p,hp,px⟩ := fe_collapse_backward_l Z order generic quot iso carrier hW hx
    have ordp : (N).IsOrdinal p := (px.ordinal_l hZFC hω above regular strong
      rank carrier order generic quot iso hW trans (ZF.modelsKP hE)).mpr ordx
    have pk := ZF.v_ordinal_height_l (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)) target ordp hp
    obtain ⟨β,hβ,copy⟩ := (height p).mp pk
    have eq := px.ordinal_value_l hZFC hω limit rank carrier order generic hE e inj full quot iso hβ copy
    exact eq.symm ▸ (image_member_l e inj full).mpr hβ
  · intro hx
    exact ⟨ordinals x hx,hEm.mem hx⟩

theorem fe_p_height_l (measurable : Measurable_d I m) :
    ∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e m) := by
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  exact fe_p_height_cofinal_l hZFC hω rank carrier order generic hE e inj full quot iso
    fj.2.1 fj.2.2.1 fj.2.2.2.1 (ft_jonsson_measurable_l hZFC hω measurable)

end YesMetaZFC.SetTheory.Stationary
