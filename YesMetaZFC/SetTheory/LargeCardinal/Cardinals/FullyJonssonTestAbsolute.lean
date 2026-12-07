import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonPointAbsolute
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonTest

/-! # 全平稳性及 Jónsson 闭包检验的共同幂集层绝对性

所有有限列位于 Vκ，所有低坐标函数图位于 P(Vκ)。这些实际界覆盖原公式
的全部函数量词，使完整平稳性与逐闭包函数检验均可在共同层准确读取。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem fj_fseq_space_absolute_l {ω κ V P : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal κ) (above : M.mem ω κ) (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (np : Nonempty {x // M.mem x P}) {d} (ρ : Env (rt_model_l P np) d) (wt xt st : Term d)
    (hw : (wt.eval ρ).val = ω) :
    Formula.satisfies ρ (fseq_space_m (𝒞 := kpair_convention_l) wt xt st) ↔
      Fseq_space_d I ω (xt.eval ρ).val (st.eval ρ).val := by
  have vt := v_transitive_l I rank
  have trans := fj_power_transitive_l vt power
  have omegaV := ZF.v_ordinal_mem_l I hZF rank above
  have into x (hx : M.mem x V) : M.mem x P := (power x).mpr (vt x hx)
  have number n (hn : M.mem n ω) : M.mem n P := into n (vt ω omegaV n hn)
  have finite {n s} (hn : M.mem n ω) (fn : M.IsSetFunctionFromTo I s n (xt.eval ρ).val) : M.mem s P := by
    obtain_dep ⟨_, _, _, hsV⟩ := ZF.v_finite_function_l hZF hω limit rank omegaV hn
      (fn.mono_target_l I ((power (xt.eval ρ).val).mp (xt.eval ρ).property))
    exact into s hsV
  simp only [fseq_space_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    rt_function_from_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)), Definitional.Term.eval_weaken]
  change (∀ s : (rt_model_l P np).Domain, M.mem s.val (st.eval ρ).val ↔
    ∃ n : (rt_model_l P np).Domain, M.mem n.val (wt.eval ρ).val ∧ M.IsSetFunctionFromTo I s.val n.val (xt.eval ρ).val) ↔ _
  rw [hw]
  constructor
  · intro h s
    constructor
    · intro hs
      obtain_dep ⟨n, hn, fn⟩ := (h ⟨s, trans _ (st.eval ρ).property s hs⟩).mp hs
      exact ⟨n.val, hn, fn⟩
    · rintro ⟨n, hn, fn⟩
      exact (h ⟨s, finite hn fn⟩).mpr ⟨⟨n, number n hn⟩, hn, fn⟩
  · intro h s
    exact ⟨fun hs => (h s.val).mp hs |>.elim fun n hn => ⟨⟨n, number n hn.1⟩, hn⟩,
      fun ⟨n, hn, fn⟩ => (h s.val).mpr ⟨n.val, hn, fn⟩⟩

/-- 完整有限列空间本身是 Vκ 的子集，因而其闭包函数图都在共同幂集中。 -/
theorem fj_fseq_subset_l {ω κ V X S : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal κ) (above : M.mem ω κ) (rank : V_d I κ V)
    (sub : M.MemberSubset X V) (space : Fseq_space_d I ω X S) : M.MemberSubset S V := by
  intro s hs
  obtain_dep ⟨n, hn, fn⟩ := (space s).mp hs
  obtain_dep ⟨_, _, _, hsV⟩ := ZF.v_finite_function_l hZF hω limit rank
    (ZF.v_ordinal_mem_l I hZF rank above) hn (fn.mono_target_l I sub)
  exact hsV

/-- 原全平稳公式的函数量词涵盖所有背景闭包图。 -/
theorem fj_stationary_absolute_l {ω κ V P : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal κ) (above : M.mem ω κ) (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (np : Nonempty {x // M.mem x P}) {d} (ρ : Env (rt_model_l P np) d) (wt xt st atm : Term d)
    (hw : (wt.eval ρ).val = ω) :
    Formula.satisfies ρ (fs_stationary_m (𝒞 := kpair_convention_l) wt xt st atm) ↔
      Fs_stationary_d I ω (xt.eval ρ).val (st.eval ρ).val (atm.eval ρ).val := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subX := (power (xt.eval ρ).val).mp (xt.eval ρ).property
  have subset {b : Nat} (σ : Env (rt_model_l P np) b) (a c : Term b) :
      Formula.satisfies σ (Formula.subset a c) ↔ M.MemberSubset (a.eval σ).val (c.eval σ).val :=
    (Formula.satisfies_subset_iff ..).trans (rt_member_subset_l trans np _ _)
  have closed (F a : (rt_model_l P np).Domain) :
      Formula.satisfies ((ρ.push F).push a)
        (fs_closed_m (𝒞 := kpair_convention_l) wt.weaken.weaken Term.newest.weaken .newest) ↔
        Fs_closed_d I ω F.val a.val :=
    fj_closed_absolute_l hZF hω limit above rank power np _ _ _ _ (by simpa only [Definitional.Term.eval_weaken] using hw)
  simp only [fs_stationary_m, Formula.satisfies_conj_iff,
    fj_fseq_space_absolute_l hZF hω limit above rank power np ρ wt xt st hw,
    Formula.satisfies_forallMem_iff, subset,
    Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, rt_function_from_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    closed, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  change (Fseq_space_d I ω (xt.eval ρ).val (st.eval ρ).val ∧
    (∀ a : (rt_model_l P np).Domain, M.mem a.val (atm.eval ρ).val → M.MemberSubset a.val (xt.eval ρ).val) ∧
    (∃ a : (rt_model_l P np).Domain, M.mem a.val (atm.eval ρ).val) ∧
    ∀ F : (rt_model_l P np).Domain, M.IsSetFunctionFromTo I F.val (st.eval ρ).val (xt.eval ρ).val →
      ∃ a : (rt_model_l P np).Domain, M.mem a.val (atm.eval ρ).val ∧ Fs_closed_d I ω F.val a.val) ↔ _
  constructor
  · rintro ⟨space, subsets, inhabited, club⟩
    have subS := fj_fseq_subset_l hZF hω limit above rank subX space
    refine ⟨space, fun a ha => subsets ⟨a, trans _ (atm.eval ρ).property a ha⟩ ha,
      inhabited.elim (fun a ha => ⟨a.val, ha⟩), fun F hF => ?_⟩
    obtain_dep ⟨a, ha, close⟩ := club ⟨F, fj_graph_power_l hZF limit rank power subS subX hF⟩ hF
    exact ⟨a.val, ha, close⟩
  · intro h
    refine ⟨h.1, fun a ha => h.2.1 a.val ha, ?_, fun F hF => ?_⟩
    · obtain_dep ⟨a, ha⟩ := h.2.2.1
      exact ⟨⟨a, trans _ (atm.eval ρ).property a ha⟩, ha⟩
    · obtain_dep ⟨a, ha, closed⟩ := h.2.2.2 F.val hF
      exact ⟨⟨a, trans _ (atm.eval ρ).property a ha⟩, ha, closed⟩

/-- Jónsson 的单一闭包检验直接在共同幂集层解释，不量化高秩大点集。 -/
theorem fj_test_absolute_l {ω κ V P T : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal κ) (above : M.mem ω κ) (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (space : Fseq_space_d I ω V T) (np : Nonempty {x // M.mem x P})
    {d} (ρ : Env (rt_model_l P np) d) (wt kt vt xt atm tt : Term d)
    (hw : (wt.eval ρ).val = ω) (hk : (kt.eval ρ).val = κ)
    (hv : (vt.eval ρ).val = V) (ht : (tt.eval ρ).val = T) :
    Formula.satisfies ρ (fj_test_m (𝒞 := kpair_convention_l) wt kt vt xt atm tt) ↔
      Fj_test_d I ω κ V (xt.eval ρ).val (atm.eval ρ).val T := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subT := fj_fseq_subset_l hZF hω limit above rank (fun _ h => h) space
  have point (F a : (rt_model_l P np).Domain) :
      Formula.satisfies ((ρ.push F).push a)
        (fj_point_m (𝒞 := kpair_convention_l) kt.weaken.weaken vt.weaken.weaken
          xt.weaken.weaken atm.weaken.weaken .newest) ↔
        Fj_point_d I κ V (xt.eval ρ).val (atm.eval ρ).val a.val := by
    simpa only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest] using
      fj_point_absolute_l hZF limit rank power np ((ρ.push F).push a)
        kt.weaken.weaken vt.weaken.weaken xt.weaken.weaken atm.weaken.weaken .newest
        (by simpa only [Definitional.Term.eval_weaken] using hk)
        (by simpa only [Definitional.Term.eval_weaken] using hv)
  have closed (F a : (rt_model_l P np).Domain) :
      Formula.satisfies ((ρ.push F).push a)
        (fs_closed_m (𝒞 := kpair_convention_l) wt.weaken.weaken Term.newest.weaken .newest) ↔
        Fs_closed_d I ω F.val a.val :=
    fj_closed_absolute_l hZF hω limit above rank power np _ _ _ _ (by simpa only [Definitional.Term.eval_weaken] using hw)
  simp only [fj_test_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    rt_function_from_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, point, closed,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  change (∀ F : (rt_model_l P np).Domain, M.IsSetFunctionFromTo I F.val (tt.eval ρ).val (vt.eval ρ).val →
    ∃ a : (rt_model_l P np).Domain, Fj_point_d I κ V (xt.eval ρ).val (atm.eval ρ).val a.val ∧
      Fs_closed_d I ω F.val a.val) ↔ _
  rw [ht, hv]
  constructor
  · intro test F hF
    obtain_dep ⟨a, ha⟩ := test ⟨F, fj_graph_power_l hZF limit rank power subT (fun _ h => h) hF⟩ hF
    exact ⟨a.val, ha⟩
  · intro test F hF
    obtain_dep ⟨a, point, closed⟩ := test F.val hF
    exact ⟨⟨a, (power a).mpr point.1⟩, point, closed⟩

end YesMetaZFC.SetTheory.LargeCardinal
