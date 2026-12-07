import YesMetaZFC.SetTheory.Stationary.TraceEnumeration
import YesMetaZFC.SetTheory.Stationary.ScalarClosure

/-! # 完整幂集平稳集的上投影

把大支撑上的闭包函数化为实际单标签运算族，枚举每个有限生成壳在
小支撑上的迹，再将这些可数投影规则压成一个标量函数。所选平稳点
可以任意大；有限支撑定理保证其最小壳具有恰好的原迹。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 选取恰好保留原迹的闭点；原点可数时，所选闭点也可数。 -/
theorem fs_lift_closed_l (hZFC : M.Models ZFC) {ω X Y S T A F : M.Domain}
    (hω : M.IsOmega ω) (hA : Fs_stationary_d I ω X S A) (sub : M.MemberSubset X Y)
    (hT : Fseq_space_d I ω Y T) (hF : M.IsSetFunctionFromTo I F T Y) :
    ∃ a N, M.mem a A ∧ Sp_inter_d X N a ∧ M.MemberSubset N Y ∧ Fs_closed_d I ω F N ∧
      (M.CardinalLessOrEqual I a ω → M.CardinalLessOrEqual I N ω) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨L, D, K, countL, hD, hK, closed⟩ := fs_label_l I hZF hω hF
  by_cases nonempty : ∃ u, M.mem u X
  · obtain ⟨u, hu⟩ := nonempty
    obtain ⟨A₀, ha⟩ := KP.exists_singleton (ZF.modelsKP hZF) u
    have hA₀Y : M.MemberSubset A₀ Y := fun x hx => (ha x).mp hx ▸ sub u hu
    obtain_dep ⟨o, _, ho⟩ := hω.1.1
    obtain_dep ⟨f, hf, _⟩ := ZF.exists_constantFunction hZF I (source := A₀) ho
    have countA₀ : M.CardinalLessOrEqual I A₀ ω := ⟨f, hf, fun x y _ hx hy =>
      ((ha x).mp (hf.input_mem_of_pairMember hx)).trans ((ha y).mp (hf.input_mem_of_pairMember hy)).symm⟩
    obtain_dep ⟨P, G, hP, hG, trace⟩ := ft_rules_l I hZFC hω hT hD hK countL
      hA₀Y countA₀ sub ((ha u).mpr rfl) hu hA.1
    obtain_dep ⟨G₀, hG₀, refineClosed⟩ := fc_scalar_l I hZF hω hA.1 hP hG
    obtain_dep ⟨a, haA, haG⟩ := hA.2.2.2 G₀ hG₀
    have haX := hA.2.1 a haA
    have haY : M.MemberSubset a Y := fun x hx => sub x (haX x hx)
    obtain ⟨N, hull⟩ := ZF.fc_seed_exists_l I hZF hω hK hA₀Y haY
    have cap := trace a N haX (refineClosed a haX haG) hull
    refine_pack ⟨a, N, haA, cap, hull.2.2.1, (closed N).mpr hull.2.2.2.1, fun hca => ?_⟩
    -- 先找包含两份可数种子的可数闭集，再用最小性限制实际壳。
    obtain ⟨B, hB⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A₀ a
    have hBY : M.MemberSubset B Y := fun x hx => ((hB x).mp hx).elim (hA₀Y x) (haY x)
    obtain_dep ⟨C, hC, _⟩ := ZFC.cc_all_l I hZFC hω Y
    obtain_dep ⟨E, hE, hBE, hEc⟩ := ZFC.fc_club_hull_l I hZFC hω hT hD hK countL hC hBY
      (ZF.countable_union_two_l I hZF hω countA₀ hca hB)
    have hNE := hull.2.2.2.2 E
      (fun x hx => hBE x ((hB x).mpr (Or.inl hx)))
      (fun x hx => hBE x ((hB x).mpr (Or.inr hx))) hEc
    obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection hZF I hNE
    obtain ⟨k, hk⟩ := (hC.members E hE).2
    exact ZF.exists_compositionInjection hZF I hj hk
  · -- 空支撑上的原点为空；以它为种子取得可数闭点。
    obtain ⟨a₀, ha₀⟩ := hA.2.2.1
    have ha : ∀ x, ¬M.mem x a₀ := fun x hx => nonempty ⟨x, hA.2.1 a₀ ha₀ x hx⟩
    have empty {Z : M.Domain} : M.MemberSubset a₀ Z := fun x hx => (ha x hx).elim
    obtain_dep ⟨C, hC, _⟩ := ZFC.cc_all_l I hZFC hω Y
    obtain_dep ⟨N, hN, _, hc⟩ := ZFC.fc_club_hull_l I hZFC hω hT hD hK countL hC empty
      (ZF.exists_inclusionInjection hZF I empty)
    have cap : Sp_inter_d X N a₀ := fun x =>
      ⟨fun hx => (ha x hx).elim, fun hx => (nonempty ⟨x, hx.2⟩).elim⟩
    exact_pack ⟨a₀, N, ha₀, cap, (hC.members N hN).1, (closed N).mpr hc, fun _ => (hC.members N hN).2⟩

/-- z↦z∩X 的真实逆像保持完整 P(X) 上的平稳性。 -/
theorem fs_lift_stationary_l (hZFC : M.Models ZFC) {ω X Y S T A B Q : M.Domain}
    (hω : M.IsOmega ω) (hA : Fs_stationary_d I ω X S A) (sub : M.MemberSubset X Y)
    (hT : Fseq_space_d I ω Y T) (power : M.IsPowerSetOf Q Y) (lift : Sp_lift_d X Q A B) :
    Fs_stationary_d I ω Y T B := by
  obtain ⟨a₀, ha₀⟩ := hA.2.2.1
  have haX := hA.2.1 a₀ ha₀
  have hB : M.mem a₀ B := (lift a₀).mpr ⟨(power a₀).mpr (fun x hx => sub x (haX x hx)),
    a₀, ha₀, fun x => ⟨fun hx => ⟨hx, haX x hx⟩, And.left⟩⟩
  refine ⟨hT, fun z hz => (power z).mp ((lift z).mp hz).1, ⟨a₀, hB⟩, fun F hF => ?_⟩
  obtain_dep ⟨a, N, ha, cap, hNY, hc, _⟩ := fs_lift_closed_l I hZFC hω hA sub hT hF
  exact ⟨N, (lift N).mpr ⟨(power N).mpr hNY, a, ha, cap⟩, hc⟩

/-- 有限列空间、完整幂集及上投影条件同时构造，没有待补的存在性接口。 -/
theorem fs_lift_exists_l (hZFC : M.Models ZFC) {ω X Y S A : M.Domain}
    (hω : M.IsOmega ω) (hA : Fs_stationary_d I ω X S A) (sub : M.MemberSubset X Y) :
    ∃ T Q B, M.IsPowerSetOf Q Y ∧ Sp_lift_d X Q A B ∧ Fs_stationary_d I ω Y T B := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨T, hT⟩ := ZF.fseq_space_exists_l I hZF hω Y
  obtain ⟨Q, power⟩ := ZF.exists_powerSet hZF Y
  obtain ⟨B, lift⟩ := sp_lift_exists_l hZF X Q A
  exact_pack ⟨T, Q, B, power, lift, fs_lift_stationary_l I hZFC hω hA sub hT power lift⟩

end YesMetaZFC.SetTheory.Stationary
