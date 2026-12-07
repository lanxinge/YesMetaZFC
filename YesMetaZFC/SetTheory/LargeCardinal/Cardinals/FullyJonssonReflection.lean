import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonInaccessible
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonTestAbsolute
import YesMetaZFC.SetTheory.Stationary.FullSupportDense
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerAbsolute
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank

section _merged_0_FullyJonssonPower
/-! # 完全 Jónsson 性在共同 Vκ+1 中的完整判据

固定实际 Vκ 与其有限列空间，先消去高秩大点集合，再把所有平稳条件、支撑、
函数图和闭点的量词回收到 P(Vκ)。判据保留原不可达性和全部闭包函数检验，
不是仅有固定公式复杂度的近似。有限列空间也写在判据中，方便两源直接运输。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Fj_criterion_check_d / fj_criterion_m (ω κ V T) in M using I₀ :=
  ⟪Fseq_space_d(ω,V,T) ∧ Sc_inaccessible_check_d(ω,κ) ∧
    (∀ A, A ∈ V → ∀ X S, Fs_stationary_d(ω,X,S,A) → Fj_test_d(ω,κ,V,X,A,T))⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 原判据在真实共同幂集层中，等价于完整的背景完全 Jónsson 性。 -/
theorem fj_criterion_absolute_l {ω κ V P T : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal κ) (above : M.mem ω κ) (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (np : Nonempty {x // M.mem x P}) {d} (ρ : Env (rt_model_l P np) d) (wt kt vt tt : Term d)
    (hw : (wt.eval ρ).val = ω) (hk : (kt.eval ρ).val = κ)
    (hv : (vt.eval ρ).val = V) (ht : (tt.eval ρ).val = T) :
    Formula.satisfies ρ (fj_criterion_m wt kt vt tt) ↔
      Fseq_space_d I ω V T ∧ FullyJonsson_d I ω κ := by
  have transV := v_transitive_l I rank
  have into x (hx : M.mem x V) : M.mem x P := (power x).mpr (transV x hx)
  have nonemptyV : ∃ v, M.mem v V := ⟨ω, ZF.v_ordinal_mem_l I hZF rank above⟩
  rw [fj_criterion_m, Formula.satisfies_conj_iff,
    fj_fseq_space_absolute_l hZF hω limit above rank power np ρ wt vt tt hw, hv, ht]
  apply and_congr_right
  intro space
  have pos (A X S : (rt_model_l P np).Domain) :
      Formula.satisfies (((ρ.push A).push X).push S)
        (fj_test_m (𝒞 := kpair_convention_l) wt.weaken.weaken.weaken kt.weaken.weaken.weaken
          vt.weaken.weaken.weaken Term.newest.weaken Term.newest.weaken.weaken tt.weaken.weaken.weaken) ↔
        Fj_positive_d I ω κ V X.val A.val := by
    exact (fj_test_absolute_l hZF hω limit above rank power space np _ _ _ _ _ _ _
      (by simpa only [Definitional.Term.eval_weaken] using hw)
      (by simpa only [Definitional.Term.eval_weaken] using hk)
      (by simpa only [Definitional.Term.eval_weaken] using hv)
      (by simpa only [Definitional.Term.eval_weaken] using ht)).trans
        (fj_positive_test_l I hZF space nonemptyV).symm
  have stat (A X S : (rt_model_l P np).Domain) :
      Formula.satisfies (((ρ.push A).push X).push S)
        (fs_stationary_m (𝒞 := kpair_convention_l) wt.weaken.weaken.weaken Term.newest.weaken .newest Term.newest.weaken.weaken) ↔
        Fs_stationary_d I ω X.val S.val A.val :=
    fj_stationary_absolute_l hZF hω limit above rank power np _ _ _ _ _
      (by simpa only [Definitional.Term.eval_weaken] using hw)
  simp only [Formula.satisfies_conj_iff, fj_inaccessible_absolute_l hZF limit rank power np ρ wt kt hk,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
    stat, pos, Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hw]
  change ((M.mem ω κ ∧ M.IsRegularCardinal I κ ∧ M.IsStrongLimitCardinal I κ) ∧
    ∀ A : (rt_model_l P np).Domain, M.mem A.val (vt.eval ρ).val →
      ∀ X S : (rt_model_l P np).Domain, Fs_stationary_d I ω X.val S.val A.val →
        Fj_positive_d I ω κ V X.val A.val) ↔ _
  rw [hv]
  constructor
  · rintro ⟨⟨above', regular, strong⟩, positive⟩
    refine ⟨hω, above', regular, strong, fun W A X S rankW hA stationary => ?_⟩
    have eq := ZF.v_unique_l I hZF rankW rank
    subst W
    have hX := ft_support_mem_l I hZF rank hA (stationary.union_l I hZF hω)
    have hS := (power S).mpr (fj_fseq_subset_l hZF hω limit above rank (transV X hX) stationary.1)
    exact positive ⟨A, into A hA⟩ hA ⟨X, into X hX⟩ ⟨S, hS⟩ stationary
  · intro jonsson
    exact ⟨⟨jonsson.2.1, jonsson.2.2.1, jonsson.2.2.2.1⟩,
      fun A hA X S stationary => jonsson.2.2.2.2 V A.val X.val S.val rank hA stationary⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_FullyJonssonPower

section _merged_1_FullyJonssonReflection
/-! # 同一正规测度上的完全 Jónsson 反射

普通超幂的共同幂集层、恒等种子处的真实累积层以及全部公式运输均已实际
构造。将同一个 Jónsson 判据搬到目标，再用原 U 的 Łoś 判定取得测度一
反射集合。全链不要求原始商外部良基，也不添加目标正确性字段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
local_alias "NZ" => ZFC.models_zf_l (nu_models_zfc_l hZFC hU)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_models_zfc_l hZFC hU)))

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
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l I Z hk
  obtain_dep ⟨P, B, Q, power, copy, _, target, _, _, _⟩ :=
    nu_rank_power_l hZFC hU hw above hk hn complete normal rank
  obtain_dep ⟨T, space⟩ := ZF.fseq_space_exists_l I Z hw V
  have subT := fj_fseq_subset_l Z hw limit above rank (fun _ h => h) space
  have hTP := (power T).mpr subT
  obtain_dep ⟨t, htQ, copyT⟩ := nu_power_forward_l hZFC hU hw above hk hn complete normal rank power copy target hTP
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
  obtain_dep ⟨targetOmega, targetAbove⟩ := nu_identity_omega_above_l hZFC hU hw above hk hn complete normal id image
  exact ((fj_criterion_absolute_l NZ targetOmega targetLimit targetAbove targetRank target nq η
    (.bound 3) (.bound 2) (.bound 1) (.bound 0) rfl rfl rfl rfl).mp moved).2

include hU in
/-- 真正测度一且无界的完全 Jónsson 反射集合，仍属于给定的同一个 U。 -/
theorem fully_jonsson_reflect_l (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (normal : Nm_normal_d κ U) (full : FullyJonsson_d I ω κ) : ∃ C, M.mem C U ∧
      (∀ α, M.mem α C ↔ M.mem α κ ∧ FullyJonsson_d I ω α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  obtain_dep ⟨s, id⟩ := nu_identity_exists_l Z κ
  obtain_dep ⟨w, image⟩ := nu_image_total_l I hU.1 Z ω
  have target := nu_fully_jonsson_l hZFC hU hn complete normal full id image
  let φ : Formula 1 2 := fj_m (𝒞 := kpair_convention_l) (.bound 1) .newest
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let η : Env (N) 1 := ⟨fun _ => w, fun _ => w⟩
  obtain_dep ⟨C, sep, reflect⟩ := nu_reflect_l hZFC hU φ (fj_m_freeClosed _ _ rfl rfl) ρ η (fun _ => image) id
  have hC : M.mem C U := reflect.mp ((fj_sat_l NI (nu_extensional_l hZFC hU) _ _ _).mpr target)
  exact ⟨C, hC, fun α => (sep α).trans (and_congr_right fun _ => fj_sat_l I Z.1 (ρ.push α) (.bound 1) .newest),
    nm_large_unbounded_l Z full.2.2.1.isCardinal.1 hU hn complete hC⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_FullyJonssonReflection
