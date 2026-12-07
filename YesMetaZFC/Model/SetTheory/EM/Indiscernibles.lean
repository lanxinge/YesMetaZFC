import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SimultaneousHomogeneity

/-! # 同一测度一集合对全部内部公式不可分辨

全公式、任意内部有限元数与基集参数均已进入同一个实际小索引族。规范齐化
表与 κ 完备交一次给出共同大集。最后先构造两张完整赋值图，再量化公式码，
因此实际赋值不随所检验的公式变化。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 前 n 槽为递增序数列、随后为固定基集参数；覆盖全部合法内部公式码。 -/
noncomputable def Mc_indiscernible_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω c X B u H : M.Domain) : Prop := ∀ a l F r n m p s t,
  Sformula_d I ω a l F r → M.mem n ω → M.mem m ω → Fn0_d m B p →
  Fn0_d n H s → Fn0_d n H t → M.IsIncreasingOrdinalSequence I s n →
  M.IsIncreasingOrdinalSequence I t n →
    (Mc_truth_d I ω c X B u n a p s ↔ Mc_truth_d I ω c X B u n a p t)

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M) in
set_predicate existing Mc_indiscernible_d / mc_indiscernible_m (ω c X B u H) in M using J :=
  ⟪∀ a l F r n m p s t, Sformula_d(ω,a,l,F,r) → n ∈ ω → m ∈ ω → fn0_sat_l(m,B,p) →
    fn0_sat_l(n,H,s) → fn0_sat_l(n,H,t) → Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(t,n) →
    (mc_truth_sat_l(ω,c,X,B,u,n,a,p,s) ↔ mc_truth_sat_l(ω,c,X,B,u,n,a,p,t))⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 真实正规完备测度对全部公式与全部基集有限参数同时产生不可分辨元。 -/
theorem mc_indiscernibles_l {ω κ U μ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (normal : Nm_normal_d κ U) (complete : Ed_complete_d κ κ U)
    (hμκ : M.mem μ κ) (hμ : M.IsInfiniteCardinal I ω μ)
    (c X B u : M.Domain) (hB : M.CardinalLessOrEqual I B μ) :
    ∃ H, M.mem H U ∧ Mc_indiscernible_d I ω c X B u H := by
  obtain_dep ⟨C, Q, S, P, T, J, A, F, family⟩ := mc_family_exists_l hZF hω κ c X B u
  obtain_dep ⟨e, he⟩ := family.bound_l hZF hω hμ hB
  obtain_dep ⟨H, hH, homogeneous⟩ := mh_simultaneous_l hZF hω hκ hU normal complete
    family.tuples family.power hμκ he family.arity family.colors
  refine ⟨H, hH, ?_⟩
  intro a l G r n m p s t ha hn hm hp hs ht his hit
  obtain_dep ⟨j, hj, task, arity⟩ := family.index_l hZF ((family.codes a).mpr ⟨l, G, r, ha⟩)
    hn ((family.params p).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP hZF) hp⟩)
  obtain_dep ⟨R, _, color⟩ := family.colors.2.1 j hj
  have hHκ := hU.1.1 H hH
  have read_s := family.read_l hZF task color (fn0_function_l (ZF.modelsKP hZF) (hs.mono_target_l hHκ))
  have read_t := family.read_l hZF task color (fn0_function_l (ZF.modelsKP hZF) (ht.mono_target_l hHκ))
  apply read_s.symm.trans
  apply Iff.trans ?_ read_t
  rcases homogeneous j n R arity color with pos | neg
  · exact ⟨fun _ => pos t ht hit, fun _ => pos s hs his⟩
  · exact ⟨fun h => (neg s hs his h).elim, fun h => (neg t ht hit h).elim⟩

/-- 同一个大集给出实际完整赋值；两张图先于公式码构造，统一保持所有真值。 -/
theorem mc_indiscernibles_env_l {ω κ U μ c X B u : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (normal : Nm_normal_d κ U) (complete : Ed_complete_d κ κ U)
    (hμκ : M.mem μ κ) (hμ : M.IsInfiniteCardinal I ω μ) (bound : M.CardinalLessOrEqual I B μ)
    (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X) (hu : M.mem u X) :
    ∃ H, M.mem H U ∧ Mc_indiscernible_d I ω c X B u H ∧
      ∀ n m p s t, M.mem n ω → M.mem m ω → Fn0_d m B p → Fn0_d n H s → Fn0_d n H t →
        M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
        ∃ f g, Fn0_d ω X f ∧ Fn0_d ω X g ∧
          (∀ a, Mc_truth_d I ω c X B u n a p s ↔ Satisfies_d I ω c a f) ∧
          (∀ a, Mc_truth_d I ω c X B u n a p t ↔ Satisfies_d I ω c a g) ∧
          ∀ a l F r, Sformula_d I ω a l F r → (Satisfies_d I ω c a f ↔ Satisfies_d I ω c a g) := by
  obtain_dep ⟨H, hH, indiscernible⟩ := mc_indiscernibles_l hZF hω hκ hU normal complete hμκ hμ c X B u bound
  refine ⟨H, hH, indiscernible, ?_⟩
  intro n m p s t hn hm hp hs ht his hit
  have hHκ := hU.1.1 H hH
  obtain_dep ⟨f, hf, rf⟩ := mc_truth_env_l I hZF (c := c) hω hκX hBX hu hn hm
    (fn0_function_l (ZF.modelsKP hZF) (hs.mono_target_l hHκ)) (fn0_function_l (ZF.modelsKP hZF) hp)
  obtain_dep ⟨g, hg, rg⟩ := mc_truth_env_l I hZF (c := c) hω hκX hBX hu hn hm
    (fn0_function_l (ZF.modelsKP hZF) (ht.mono_target_l hHκ)) (fn0_function_l (ZF.modelsKP hZF) hp)
  refine_pack ⟨f, g, fn0_of_function_l (ZF.modelsKP hZF) hf, fn0_of_function_l (ZF.modelsKP hZF) hg, rf, rg, ?_⟩
  intro a l F r ha
  exact (rf a).symm.trans ((indiscernible a l F r n m p s t ha hn hm hp hs ht his hit).trans (rg a))

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (hM : M.Models ZFDC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))

/-- 原可测性经实际正规化，给出同一个正规完备非主测度及全公式不可分辨集。 -/
theorem mc_measurable_indiscernibles_l {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
    {ω κ μ : M.Domain} (hω : M.IsOmega ω) (hm : Measurable_d J κ)
    (hμκ : M.mem μ κ) (hμ : M.IsInfiniteCardinal I ω μ)
    (c X B u : M.Domain) (bound : M.CardinalLessOrEqual I B μ) :
    ∃ U H, FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U ∧ M.mem H U ∧ Mc_indiscernible_d I ω c X B u H := by
  obtain_dep ⟨U, hU, nonprincipal, complete, normal⟩ := measurable_normal_l J hM hm
  obtain_dep ⟨H, hH, indiscernible⟩ := mc_indiscernibles_l (ZFDC.models_zf_l hM) hω hm.1.1
    hU normal complete hμκ hμ c X B u bound
  exact_pack ⟨U, H, hU, nonprincipal, complete, normal, hH, indiscernible⟩

end YesMetaZFC.SetTheory.Internal
