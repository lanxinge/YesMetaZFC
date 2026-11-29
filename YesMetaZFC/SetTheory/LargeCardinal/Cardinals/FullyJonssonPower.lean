import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonInaccessible
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonTestAbsolute
import YesMetaZFC.SetTheory.Stationary.FullSupportDense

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
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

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
