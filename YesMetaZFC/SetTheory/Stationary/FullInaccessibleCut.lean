import YesMetaZFC.SetTheory.Stationary.FullPCorrespondence
import YesMetaZFC.SetTheory.CumulativeRelativeRead

/-! # 全塔坍塌中的不可达秩初段 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 完整外层坍塌传输内层的秩历史和不可达性，并在扩张中读回绝对判断。 -/
theorem fe_inaccessible_cut_l {ω δ V P R : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega ω) (above : M.mem ω δ) (regular : M.IsRegularCardinal I δ)
    (strong : M.IsStrongLimitCardinal I δ) (rank : V_d I δ V) (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (g : Generic_d M P R P G) (ZE : E.Models ZF)
    {e : M.Domain → E.Domain} {A q B L U f d : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e V A q B L) (iso : Wc_iso_d B L U f)
    (limit : E.IsLimitOrdinal d) (rU : V_d (kp_pair_l (ZF.modelsKP ZE)) d U)
    {W jδ w κ X : (ft_structure_l Z order g).Domain} (hW : Ft_image_d Z order g V W)
    (rW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l C hw rank (carrier.refines_l _) order g)))) jδ W)
    (limitW : (ft_structure_l Z order g).IsLimitOrdinal jδ)
    {w' κ' X' : E.Domain} (cw : Fe_collapse_d Z order g e V q f w w')
    (cκ : Fe_collapse_d Z order g e V q f κ κ') (cX : Fe_collapse_d Z order g e V q f X X') :
    let N := ft_structure_l Z order g
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l C hw rank (carrier.refines_l _) order g)))
    N.mem w κ → N.IsRegularCardinal J κ → N.IsStrongLimitCardinal J κ → V_d J κ X →
      E.mem w' κ' ∧ E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) κ' ∧
      E.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZE)) κ' ∧ V_d (kp_pair_l (ZF.modelsKP ZE)) κ' X' := by
  intro _ _ wκ reg str rX
  let ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank (carrier.refines_l _) order g)
  let J := kp_pair_l (ZF.modelsKP ZN)
  let K := kp_pair_l (ZF.modelsKP ZE)
  have src {p x} (cx : Fe_collapse_d Z order g e V q f p x) := cx.source_l Z order g carrier hW
  have trW := v_transitive_l J rW
  have κW := src cκ
  have κδ := ZF.v_ordinal_height_l ZN rW reg.isCardinal.1 κW
  let nW : Nonempty {x // (ft_structure_l Z order g).mem x W} := ⟨⟨w,src cw⟩⟩
  let nU : Nonempty {x // E.mem x U} := ⟨⟨w',cw.target_l Z order g iso⟩⟩
  let ρ : Env (rt_model_l W nW) 3 := ⟨Fin.cases ⟨X,src cX⟩ (Fin.cases ⟨κ,κW⟩ (fun _ => ⟨w,src cw⟩)),fun _ => ⟨w,src cw⟩⟩
  let η : Env (rt_model_l U nU) 3 := ⟨Fin.cases ⟨X',cX.target_l Z order g iso⟩ (Fin.cases ⟨κ',cκ.target_l Z order g iso⟩ (fun _ => ⟨w',cw.target_l Z order g iso⟩)),fun _ => ⟨w',cw.target_l Z order g iso⟩⟩
  have move φ closed := fe_collapse_truth_l C hw above regular strong rank carrier order g quot iso
    hW nW nU φ closed ρ η (Fin.cases cX (Fin.cases cκ (fun _ => cw)))
  have tU := v_transitive_l K rU
  have inc := sc_v_inaccessible_l ZN rW κW wκ reg str
  have incW := (sc_inaccessible_sat_l ZN.1 trW (sc_v_pair_l (ZF.modelsKP ZN) limitW rW) nW ρ (.bound 2) (.bound 1)).mpr inc
  have incU := (sc_inaccessible_sat_l ZE.1 tU (sc_v_pair_l (ZF.modelsKP ZE) limit rU) nU η (.bound 2) (.bound 1)).mp
    ((move _ (sc_inaccessible_m_freeClosed _ _ rfl rfl)).mp incW)
  obtain_dep ⟨D,F,hD,hF,read,_⟩ := vr_source_l ZN rW limitW κδ rX
  have low := (vr_sat_l (ZF.modelsKP ZN) trW nW ρ (.bound 1) .newest).mpr ⟨D,F,hD,hF,fun t _ => read t⟩
  have dest := (vr_sat_l (ZF.modelsKP ZE) tU nU η (.bound 1) .newest).mp
    ((move _ (v_sigma_m_freeClosed _ _ rfl rfl)).mp low)
  obtain_dep ⟨a,b,c⟩ := sc_v_inaccessible_up_l (ZF.modelsKP ZE) limit rU incU
  exact ⟨a,b,c,dest.absolute_l (ZF.modelsKP ZE) tU (cX.target_l Z order g iso) (fun _ _ => v_subset_mem_l K rU)⟩

end YesMetaZFC.SetTheory.Stationary
