import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.Notation

/-! # 从实际不可分辨集构造源公式蓝图

蓝图是全部公式任务域中的实际子集。成员条件只读取原集合结构的公式真值：
同一元数的全部递增不可分辨元组均使该公式成立。它不按项的求值相等核定义。
已有不可分辨性将此全称条件识别为任意给定实际元组上的真值。
这里先构造测度源中的蓝图；塔极限 B_N 的运输和实数编码另行实现。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 蓝图的句子是带元数及固定基集参数的原语言公式。 -/
set_predicate Bp_truth_d / bp_truth_m (ω c X B u H j) in M using I :=
  ⟪∃ a n p, mc_task_sat_l(j, a, n, p) ∧ (∀ s, fn0_sat_l(n, H, s) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(s, n) → mc_truth_sat_l(ω, c, X, B, u, n, a, p, s))⟫


/-- D 是实际任务集 J 中由源公式真值分离出的蓝图。 -/
set_predicate Bp_set_d / bp_set_m (ω c X B u H J D) in M using I :=
  ⟪∀ j, j ∈ D ↔ j ∈ J ∧ bp_truth_sat_l(ω, c, X, B, u, H, j)⟫


theorem bp_exists_l (hZF : M.Models ZF) (ω c X B u H J : M.Domain) :
    ∃ D, Bp_set_d I ω c X B u H J D := by
  let ρ : Env M 6 := ⟨Fin.cases H (Fin.cases u (Fin.cases B (Fin.cases X
    (Fin.cases c (fun _ => ω))))), fun _ => ω⟩
  let φ : UnarySchema 6 := {
    code := closedₛ bp_truth_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ J
  exact ⟨D, fun j => (hD j).trans (and_congr_right fun _ => readₛ bp_truth_sat_l I hZF.1 ..)⟩

theorem Bp_set_d.unique_l (hE : Extensional M) {ω c X B u H J D E : M.Domain}
    (h : Bp_set_d I ω c X B u H J D) (g : Bp_set_d I ω c X B u H J E) : D = E :=
  hE.eq_of_same_members D E fun j => (h j).trans (g j).symm

/-- 一个实际递增元组就完整读取蓝图；没有假设项等号或成员关系已经正确。 -/
theorem Bp_set_d.read_l {ω c X B u H J D j a n p l F r m s : M.Domain}
    (h : Bp_set_d I ω c X B u H J D) (ind : Mc_indiscernible_d I ω c X B u H)
    (hj : M.mem j J) (task : Mc_task_d I j a n p) (ha : Sformula_d I ω a l F r)
    (hn : M.mem n ω) (hm : M.mem m ω) (hp : Fn0_d m B p)
    (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence I s n) :
    M.mem j D ↔ Mc_truth_d I ω c X B u n a p s := by
  constructor
  · intro hd
    obtain_dep ⟨a', n', p', ht, truth⟩ := ((h j).mp hd).2
    obtain ⟨rfl, rfl, rfl⟩ := ht.unique_l I task
    exact truth s hs hi
  · intro truth
    refine (h j).mpr ⟨hj, a, n, p, task, fun t ht hit => ?_⟩
    exact (ind a l F r n m p s t ha hn hm hp hs ht hi hit).mp truth

/-- 蓝图在任意实际拼接完整赋值上读取源语言真值，取值图 K 不出现在结论中。 -/
theorem Bp_set_d.assignment_l (hZF : M.Models ZF)
    {ω c X B u H J D j a n p l F r m s k q f : M.Domain}
    (hω : M.IsOmega ω) (h : Bp_set_d I ω c X B u H J D)
    (ind : Mc_indiscernible_d I ω c X B u H) (hj : M.mem j J) (task : Mc_task_d I j a n p)
    (ha : Sformula_d I ω a l F r) (hn : M.mem n ω) (hm : M.mem m ω)
    (hp : Fn0_d m B p) (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence I s n)
    (hk : M.mem k ω) (hadd : M.IsOrdinalAddition I k n m)
    (hq : M.IsSetFunctionFromTo I q k X) (hpre : M.IsRestrictionOf I s q n)
    (tail : Fs_tail_d I n m q p) (fill : Senv_fill_d I ω u k q f)
    (pfn : M.IsSetFunctionFromTo I p m B) :
    M.mem j D ↔ Satisfies_d I ω c a f :=
  (h.read_l I ind hj task ha hn hm hp hs hi).trans
    (mc_truth_decode_l I hZF hω hm pfn hk hadd hq hpre tail fill)

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (hM : M.Models ZFDC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))

/-- 原可测见证实际产生规范公式任务域、不可分辨集及其蓝图集合。 -/
theorem bp_measurable_exists_l {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
    {ω κ μ : M.Domain} (hω : M.IsOmega ω) (hm : Measurable_d K κ)
    (hμκ : M.mem μ κ) (hμ : M.IsInfiniteCardinal I ω μ)
    (c X B u : M.Domain) (bound : M.CardinalLessOrEqual I B μ) :
    ∃ U H e C Q S P T J A F D,
      FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I e κ H ∧ M.IsIncreasingOrdinalSequence I e κ ∧
      Mc_indiscernible_d I ω c X B u H ∧
      Mc_family_d (ZF.modelsKP (ZFDC.models_zf_l hM)) ω κ c X B u C Q S P T J A F ∧
      Bp_set_d I ω c X B u H J D := by
  obtain_dep ⟨U, H, hU, nonprincipal, complete, normal, hH, ind⟩ :=
    mc_measurable_indiscernibles_l hM K hω hm hμκ hμ c X B u bound
  obtain_dep ⟨e, he, increasing⟩ := nm_large_enumeration_l I (ZFDC.models_zf_l hM) hm.1.1
    hU nonprincipal complete hH
  obtain_dep ⟨C, Q, S, P, T, J, A, F, family⟩ := mc_family_exists_l (ZFDC.models_zf_l hM) hω κ c X B u
  obtain_dep ⟨D, blueprint⟩ := bp_exists_l I (ZFDC.models_zf_l hM) ω c X B u H J
  exact_pack ⟨U, H, e, C, Q, S, P, T, J, A, F, D,
    hU, nonprincipal, complete, normal, hH, he, increasing, ind, family, blueprint⟩

end YesMetaZFC.SetTheory.Internal
