import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # 原始全塔中的实际目标秩模型

由原可测性推出不可达性，将它与真实累积层方程一起沿常值初等关系运输。
随后在已证明满足 ZFC 的原始商内构造不可达层的完整内部公理证书，得到该
实际秩片段的 native ZFC 模型性。这里没有把内部传递性当成扩张中的真实坍塌。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ft_rank_data_native_d / ft_rank_data_m (ω m V) in M using I satisfies ft_rank_data_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ ω ∈ m ∧ Formula.satisfies_isRegularCardinal_iff(m) ∧ Formula.satisfies_isStrongLimitCardinal_iff(m) ∧
    v_sat_l(m, V)⟫

end

theorem ft_rank_data_sat_l {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (hE : Extensional M) {d} (ρ : Env M d) (ω m V : Term d) :
    Formula.satisfies ρ (ft_rank_data_m ω m V) ↔ M.IsOmega (ω.eval ρ) ∧ M.mem (ω.eval ρ) (m.eval ρ) ∧
      M.IsRegularCardinal I (m.eval ρ) ∧ M.IsStrongLimitCardinal I (m.eval ρ) ∧
      V_d I (m.eval ρ) (V.eval ρ) := by
  simp only [ft_rank_data_m, Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_isRegularCardinal_iff I hE,
    Formula.satisfies_isStrongLimitCardinal_iff I hE, v_sat_l I hE]

variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local_alias "NZFC" => ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))
include hω rank carrier order generic

theorem ft_inacc_data_l {ν X : M.Domain} (above : M.mem ω ν) (regular : M.IsRegularCardinal I ν)
    (strong : M.IsStrongLimitCardinal I ν) (low : V_d I ν X)
    {w k B : (N).Domain} (hw : Ft_image_d Z order generic ω w)
    (hk : Ft_image_d Z order generic ν k) (hB : Ft_image_d Z order generic X B) :
    (N).IsOmega w ∧ (N).mem w k ∧ (N).IsRegularCardinal NI k ∧
      (N).IsStrongLimitCardinal NI k ∧ V_d NI k B := by
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases ν (fun _ => ω)), fun _ => ω⟩
  let η : Env (N) 3 := ⟨Fin.cases B (Fin.cases k (fun _ => w)), fun _ => w⟩
  let φ : Formula 1 3 := ft_rank_data_m (.bound 2) (.bound 1) (.bound 0)
  have ground : Formula.satisfies ρ φ :=
    (ft_rank_data_sat_l I Z.1 ρ (.bound 2) (.bound 1) (.bound 0)).mpr ⟨hω, above, regular, strong, low⟩
  have moved := (ft_project_elementary_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic φ
    (ft_rank_data_m_freeClosed _ _ _ rfl rfl rfl) ρ η (Fin.cases hB (Fin.cases hk (fun _ => hw)))).mpr ground
  exact (ft_rank_data_sat_l NI NZ.1 η (.bound 2) (.bound 1) (.bound 0)).mp moved

/-- J(Vm) 是原始商中真正的 V_{J(m)}，且其实际诱导模型满足 ZFC。 -/
theorem ft_inacc_rank_model_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    {k B : (N).Domain} (hk : Ft_image_d Z order generic m k)
    (hB : Ft_image_d Z order generic V B) :
    V_d NI k B ∧ (N).TransitiveSet B ∧
      ∃ nb : Nonempty {x // (N).mem x B}, (rt_model_l B nb).Models ZFC := by
  obtain_dep ⟨w, hw⟩ := ft_image_total_l Z order generic ω
  obtain_dep ⟨targetOmega, targetAbove, targetRegular, targetStrong, targetRank⟩ :=
    ft_inacc_data_l hZFC hω rank carrier order generic above regular strong rank hw hk hB
  have hWB := ZF.v_ordinal_mem_l NI NZ targetRank targetAbove
  let nb : Nonempty {x // (N).mem x B} := ⟨⟨w, hWB⟩⟩
  obtain_dep ⟨c, S, model, theory⟩ := zc_inaccessible_l NZFC targetOmega targetAbove targetRegular targetStrong targetRank
  exact ⟨targetRank, v_transitive_l NI targetRank, nb, theory.membership_l NI NZ targetOmega model nb⟩

theorem ft_rank_model_l (measurable : Measurable_d I m)
    {k B : (N).Domain} (hk : Ft_image_d Z order generic m k)
    (hB : Ft_image_d Z order generic V B) :
    V_d NI k B ∧ (N).TransitiveSet B ∧
      ∃ nb : Nonempty {x // (N).mem x B}, (rt_model_l B nb).Models ZFC := by
  have regular := measurable.regular_l I Z
  have strong := measurable.strong_limit_l I hZFC
  obtain_dep ⟨_,w,_,hw,above,_,_,_⟩ := measurable
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω hω.1 x,hω.2 w hw.1 x⟩)
  exact ft_inacc_rank_model_l hZFC hω rank carrier order generic (eq ▸ above) regular strong hk hB

/-- 高度像与层值像同时实际取得，完整入口不要求调用者另造目标秩模型。 -/
theorem ft_rank_model_exists_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) :
    ∃ k B : (N).Domain, Ft_image_d Z order generic m k ∧ Ft_image_d Z order generic V B ∧
      V_d NI k B ∧ (N).TransitiveSet B ∧
      ∃ nb : Nonempty {x // (N).mem x B}, (rt_model_l B nb).Models ZFC := by
  obtain_dep ⟨k, hk⟩ := ft_image_total_l Z order generic m
  obtain_dep ⟨B, hB⟩ := ft_image_total_l Z order generic V
  exact ⟨k, B, hk, hB, ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hB⟩

end YesMetaZFC.SetTheory.Stationary
