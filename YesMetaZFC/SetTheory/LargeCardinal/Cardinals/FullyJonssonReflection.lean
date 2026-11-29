import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonPower
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerAbsolute
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank

/-! # 同一正规测度上的完全 Jónsson 反射

普通超幂的共同幂集层、恒等种子处的真实累积层以及全部公式运输均已实际
构造。将同一个 Jónsson 判据搬到目标，再用原 U 的 Łoś 判定取得测度一
反射集合。全链不要求原始商外部良基，也不添加目标正确性字段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local notation "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
local notation "NZ" => ZFC.models_zf_l (nu_models_zfc_l hZFC hU)
local notation "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_models_zfc_l hZFC hU)))

/-- 源的完全 Jónsson 性在同一普通超幂的恒等种子处成立。 -/
theorem nu_fully_jonsson_l (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (normal : Nm_normal_d κ U) (full : FullyJonsson_d I ω κ)
    {s : Nu_rep_m I κ} (id : Nu_identity_d Z s) {w : (N).Domain} (image : Nu_image_d I hU.1 ω w) :
    FullyJonsson_d NI w (nu_class_l I hU.1 s) := by
  have hw := full.1
  have above := full.2.1
  have regular := full.2.2.1
  have hk := regular.isCardinal.1
  have limit := regular.isLimitOrdinal
  obtain ⟨V, rank⟩ := ZF.v_exists_l I Z hk
  obtain ⟨P, B, Q, power, copy, _, target, _, _, _⟩ :=
    nu_rank_power_l hZFC hU hw above hk hn complete normal rank
  obtain ⟨T, space⟩ := ZF.fseq_space_exists_l I Z hw V
  have subT := fj_fseq_subset_l Z hw limit above rank (fun _ h => h) space
  have hTP := (power T).mpr subT
  obtain ⟨t, htQ, copyT⟩ := nu_power_forward_l hZFC hU hw above hk hn complete normal rank power copy target hTP
  let k := nu_class_l I hU.1 s
  have copyκ : Nu_copy_d hZFC hU κ k := nu_identity_seed_l Z hk hU hn complete normal id
  have hωV := ZF.v_ordinal_mem_l I Z rank above
  have subω := v_transitive_l I rank ω hωV
  have copyω : Nu_copy_d hZFC hU ω w := nu_rank_pred_l Z hZFC hw above hk hU hn complete rank hωV image
  have subκ := ZF.v_ordinal_subset_l I Z rank
  have hwP := (power ω).mpr subω
  have hkP := (power κ).mpr subκ
  have hVP := (power V).mpr (fun _ h => h)
  have hwQ := (target w).mpr ((copyω.subset_l hZFC hU copy).mpr subω)
  have hkQ := (target k).mpr ((copyκ.subset_l hZFC hU copy).mpr subκ)
  have hBQ := (target B).mpr (fun _ h => h)
  let np : Nonempty {x // M.mem x P} := ⟨⟨V, hVP⟩⟩
  let nq : Nonempty {x // (N).mem x Q} := ⟨⟨B, hBQ⟩⟩
  let ρ : Env (rt_model_l P np) 4 :=
    ⟨Fin.cases ⟨T, hTP⟩ (Fin.cases ⟨V, hVP⟩ (Fin.cases ⟨κ, hkP⟩ (fun _ => ⟨ω, hwP⟩))), fun _ => ⟨V, hVP⟩⟩
  let η : Env (rt_model_l Q nq) 4 :=
    ⟨Fin.cases ⟨t, htQ⟩ (Fin.cases ⟨B, hBQ⟩ (Fin.cases ⟨k, hkQ⟩ (fun _ => ⟨w, hwQ⟩))), fun _ => ⟨B, hBQ⟩⟩
  let φ : Formula 1 4 := fj_criterion_m (.bound 3) (.bound 2) (.bound 1) (.bound 0)
  have hφ : φ.FreeClosed := fj_criterion_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have source : Formula.satisfies ρ φ :=
    (fj_criterion_absolute_l Z hw limit above rank power np ρ (.bound 3) (.bound 2) (.bound 1) (.bound 0)
      rfl rfl rfl rfl).mpr ⟨space, full⟩
  have moved := (nu_power_truth_l hZFC hU hw above hk hn complete normal rank power copy target φ hφ ρ η
    (Fin.cases copyT (Fin.cases copy (Fin.cases copyκ (fun _ => copyω))))).mp source
  have targetRank := nu_rank_identify_l hZFC hU hw above hk hn complete normal rank id copy
  have targetLimit := nu_identity_limit_l hZFC hU limit hn complete normal id
  obtain ⟨targetOmega, targetAbove⟩ := nu_identity_omega_above_l hZFC hU hw above hk hn complete normal id image
  exact ((fj_criterion_absolute_l NZ targetOmega targetLimit targetAbove targetRank target nq η
    (.bound 3) (.bound 2) (.bound 1) (.bound 0) rfl rfl rfl rfl).mp moved).2

include hU in
/-- 真正测度一且无界的完全 Jónsson 反射集合，仍属于给定的同一个 U。 -/
theorem fully_jonsson_reflect_l (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (normal : Nm_normal_d κ U) (full : FullyJonsson_d I ω κ) : ∃ C, M.mem C U ∧
      (∀ α, M.mem α C ↔ M.mem α κ ∧ FullyJonsson_d I ω α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  obtain ⟨s, id⟩ := nu_identity_exists_l Z κ
  obtain ⟨w, image⟩ := nu_image_total_l I hU.1 Z ω
  have target := nu_fully_jonsson_l hZFC hU hn complete normal full id image
  let φ : Formula 1 2 := fj_m (𝒞 := kpair_convention_l) (.bound 1) .newest
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let η : Env (N) 1 := ⟨fun _ => w, fun _ => w⟩
  obtain ⟨C, sep, reflect⟩ := nu_reflect_l hZFC hU φ (fj_m_freeClosed _ _ rfl rfl) ρ η (fun _ => image) id
  have hC : M.mem C U := reflect.mp ((fj_sat_l NI (nu_extensional_l hZFC hU) _ _ _).mpr target)
  exact ⟨C, hC, fun α => (sep α).trans (and_congr_right fun _ => fj_sat_l I Z.1 (ρ.push α) (.bound 1) .newest),
    nm_large_unbounded_l Z full.2.2.1.isCardinal.1 hU hn complete hC⟩

end YesMetaZFC.SetTheory.LargeCardinal
