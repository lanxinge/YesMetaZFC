import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallIntersection
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 小值域函数的唯一大纤维与同时常值表

若所有单值纤维都不属于超滤，则其补集构成一个小指标族；完备交中的
任一点却必须属于自己的函数值纤维，矛盾。唯一的大纤维随后直接给出
整族函数的常值表，不需要选择公理，也不预设这些常值属于某个初等壳。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule mf_entry := rd_entry0_sat_l

set_predicate Mf_fiber_d / mf_fiber_m (κ f c E) in M :=
  ⟪∀ x, x ∈ E ↔ x ∈ κ ∧ mf_entry(x, c, f)⟫

set_predicate Mf_value_d / mf_value_m (κ U f c) in M :=
  ⟪∃ E ∈ U, Mf_fiber_d(κ, f, c, E)⟫

theorem mf_fiber_exists_l (hZF : M.Models ZF) (κ f c : M.Domain) : ∃ E, Mf_fiber_d κ f c E := by
  let φ : UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  obtain_dep ⟨E, he⟩ := ZF.separation_exists_d hZF φ ⟨Fin.cases c (fun _ => f), fun _ => κ⟩ κ
  exact ⟨E, fun x => (he x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l hZF.1 ..)⟩

/-- 两个大纤维的共同点强制其常值相同；这里只用真滤子的有限交。 -/
theorem Mf_value_d.unique_l {κ U A f c d : M.Domain} (hU : FilterZF.IsFilter_d (ℳ := M) κ U)
    (proper : FilterZF.Proper_d (ℳ := M) U) (hf : Fn0_d κ A f)
    (h : Mf_value_d κ U f c) (k : Mf_value_d κ U f d) : c = d := by
  obtain_dep ⟨C, hCU, hc⟩ := h
  obtain_dep ⟨D, hDU, hd⟩ := k
  obtain_dep ⟨E, hEU, hEC, hED⟩ := hU.2.2.2 C D hCU hDU
  obtain_dep ⟨x, hx⟩ := proper E hEU
  have hxc := ((hc x).mp (hEC x hx)).2
  have hxd := ((hd x).mp (hED x hx)).2
  exact hf.2.2 x (hf.bound_l hxc).1 c (hf.bound_l hxc).2 d (hf.bound_l hxd).2 hxc hxd

/-- 小值域的每个实际函数都有唯一的测度一常值纤维。 -/
theorem nm_small_fiber_l (hZF : M.Models ZF) {κ σ U A ν e f : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (complete : Ed_complete_d σ κ U)
    (hν : M.mem ν σ) (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e A ν)
    (hf : Fn0_d κ A f) :
    ∃ c E, M.mem c A ∧ M.mem E U ∧ Mf_fiber_d κ f c E ∧
      ∀ d, Mf_value_d κ U f d → d = c := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  have found : ∃ c, M.mem c A ∧ Mf_value_d κ U f c := by
    apply Classical.byContradiction
    intro none
    obtain_dep ⟨P, hp⟩ := ZF.exists_powerSet hZF κ
    let φ : BinarySchema 2 := { code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 4)) (.neg (rd_entry0_m .newest (.bound 2) (.bound 3))))) }
    let ρ : Env M 2 := ⟨Fin.cases f (fun _ => κ), fun _ => κ⟩
    have sat c C : φ.denote ρ c C ↔ ∀ x, M.mem x C ↔ M.mem x κ ∧ ¬ Rd_entry_d x c f := by
      simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l hZF.1]
      rfl
    have total c (hcA : M.mem c A) : ∃ C, M.mem C U ∧ φ.denote ρ c C := by
      obtain_dep ⟨E, he⟩ := mf_fiber_exists_l hZF κ f c
      obtain_dep ⟨C, hc⟩ := KP.difference_exists_d (ZF.modelsKP hZF) E κ
      have hCU := (FilterZF.maximal_decides_d (ZF.modelsKP hZF) hp hU
        (fun x hx => ((he x).mp hx).1) hc).elim
        (fun hEU => (none ⟨c, hcA, E, hEU, he⟩).elim) id
      refine ⟨C, hCU, (sat c C).mpr (fun x => (hc x).trans ?_)⟩
      exact ⟨fun ⟨hx, no⟩ => ⟨hx, fun h => no ((he x).mpr ⟨hx, h⟩)⟩,
        fun ⟨hx, no⟩ => ⟨hx, fun h => no ((he x).mp h).2⟩⟩
    have unique c C D (hc : φ.denote ρ c C) (hd : φ.denote ρ c D) : C = D :=
      hZF.1.eq_of_same_members C D (fun x => ((sat c C).mp hc x).trans ((sat c D).mp hd x).symm)
    -- 所有精确补集唯一，替换给出实际 A→U 图；小注入把它送入同一个完备性交。
    obtain_dep ⟨F, hF, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := A) (target := U)
      (fun c hc => (total c hc).imp (fun _ h => h.2))
      (fun c _ C D hc hd => unique c C D hc hd)
      (fun c C hcA hc => by
        obtain_dep ⟨D, hDU, hd⟩ := total c hcA
        exact unique c D C hd hc ▸ hDU)
    obtain_dep ⟨B, hBU, hb⟩ := nm_indexed_intersection_l hZF hU.1.2.1 complete hν small
      (fn0_of_function_l (ZF.modelsKP hZF) hF)
    obtain_dep ⟨x, hx⟩ := hU.2.1 B hBU
    obtain ⟨hxκ, all⟩ := (hb x).mp hx
    obtain_dep ⟨c, hcA, hxc⟩ := hf.2.1 x hxκ
    obtain_dep ⟨C, _, hcC⟩ := hF.2.2 c hcA
    exact (((sat c C).mp ((read c C).mp hcC).2 x).mp (all c C hcC)).2 hxc
  obtain_dep ⟨c, hcA, E, hEU, he⟩ := found
  exact_pack ⟨c, E, hcA, hEU, he, fun d hd => hd.unique_l hU.1 hU.2.1 hf ⟨E, hEU, he⟩⟩

/-- 小函数族的唯一大纤维实际收集成常值表，再取精确共同交。 -/
theorem nm_joint_fiber_l (hZF : M.Models ZF) {κ σ U A J Q μ ν j a : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (complete : Ed_complete_d σ κ U)
    (hμ : M.mem μ σ) (hν : M.mem ν σ)
    (smallJ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) j J μ)
    (smallA : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) a A ν)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) Q κ A) (sub : M.MemberSubset J Q) :
    ∃ C E, Fn0_d J A C ∧ (∀ f c, Rd_entry_d f c C → Mf_value_d κ U f c) ∧
      M.mem E U ∧ ∀ x, M.mem x E ↔ M.mem x κ ∧
        ∀ f c, Rd_entry_d f c C → Rd_entry_d x c f := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have function f (hf : M.mem f J) : Fn0_d κ A f :=
    fn0_of_function_l (ZF.modelsKP hZF) ((space f).mp (sub f hf))
  let φ : BinarySchema 2 := { code := closedₛ mf_value_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => κ), fun _ => κ⟩
  have sat f c : φ.denote ρ f c ↔ Mf_value_d κ U f c := readₛ mf_value_sat_l hZF.1 ..
  obtain_dep ⟨C, hC, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := J) (target := A)
    (fun f hf => by
      obtain_dep ⟨c, E, _, hEU, he, _⟩ := nm_small_fiber_l hZF hU complete hν smallA (function f hf)
      exact ⟨c, (sat f c).mpr ⟨E, hEU, he⟩⟩)
    (fun f hf c d hc hd => ((sat f c).mp hc).unique_l hU.1 hU.2.1 (function f hf) ((sat f d).mp hd))
    (fun f c hf hc => by
      obtain_dep ⟨E, hEU, he⟩ := (sat f c).mp hc
      obtain_dep ⟨x, hx⟩ := hU.2.1 E hEU
      exact ((function f hf).bound_l ((he x).mp hx).2).2)
  have fc := fn0_of_function_l (ZF.modelsKP hZF) hC
  have value f c (hfc : Rd_entry_d f c C) : Mf_value_d κ U f c := (sat f c).mp ((read f c).mp hfc).2
  -- 由已构造的常值表读取精确纤维；纤维集合自身的唯一性再次免除选择。
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (mf_fiber_m (.bound 4) (.bound 2) .newest (.bound 1))) }
  let η : Env M 2 := ⟨Fin.cases C (fun _ => κ), fun _ => κ⟩
  have fiber f B : ψ.denote η f B ↔ ∃ c, Rd_entry_d f c C ∧ Mf_fiber_d κ f c B := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, mf_fiber_sat_l hZF.1]
    rfl
  obtain_dep ⟨T, hT, trace⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ η (source := J) (target := U)
    (fun f hf => by
      obtain_dep ⟨c, _, hfc⟩ := fc.2.1 f hf
      obtain_dep ⟨B, hb⟩ := mf_fiber_exists_l hZF κ f c
      exact ⟨B, (fiber f B).mpr ⟨c, hfc, hb⟩⟩)
    (fun f hf B D hb hd => by
      obtain_dep ⟨c, hfc, hb⟩ := (fiber f B).mp hb
      obtain_dep ⟨d, hfd, hd⟩ := (fiber f D).mp hd
      have eq := fc.2.2 f hf d (fc.bound_l hfd).2 c (fc.bound_l hfc).2 hfd hfc
      subst d
      exact hZF.1.eq_of_same_members B D (fun x => (hb x).trans (hd x).symm))
    (fun f B _ hb => by
      obtain_dep ⟨c, hfc, hb⟩ := (fiber f B).mp hb
      obtain_dep ⟨D, hDU, hd⟩ := value f c hfc
      exact hZF.1.eq_of_same_members D B (fun x => (hd x).trans (hb x).symm) ▸ hDU)
  obtain_dep ⟨E, hEU, he⟩ := nm_indexed_intersection_l hZF hU.1.2.1 complete hμ smallJ
    (fn0_of_function_l (ZF.modelsKP hZF) hT)
  refine_pack ⟨C, E, fc, value, hEU, fun x => (he x).trans (and_congr_right fun hxκ => ?_)⟩
  constructor
  · intro hx f c hfc
    obtain_dep ⟨B, _, hfB⟩ := hT.2.2 f (fc.bound_l hfc).1
    obtain_dep ⟨d, hfd, hb⟩ := (fiber f B).mp ((trace f B).mp hfB).2
    have eq := fc.2.2 f (fc.bound_l hfc).1 d (fc.bound_l hfd).2 c (fc.bound_l hfc).2 hfd hfc
    exact eq ▸ ((hb x).mp (hx f B hfB)).2
  · intro hx f B hfB
    obtain_dep ⟨c, hfc, hb⟩ := (fiber f B).mp ((trace f B).mp hfB).2
    exact (hb x).mpr ⟨hxκ, hx f c hfc⟩

/-- 从实际源集 X 分离全部 κ→A 函数，并将 X 的小注入限制到这个真实函数族。 -/
theorem nm_source_fibers_l (hZF : M.Models ZF) {κ U A X μ ν j a : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (complete : Ed_complete_d κ κ U)
    (hμ : M.mem μ κ) (hν : M.mem ν κ)
    (smallX : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) j X μ)
    (smallA : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) a A ν) :
    ∃ J C E, (∀ f, M.mem f J ↔ M.mem f X ∧ Fn0_d κ A f) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) J μ ∧ Fn0_d J A C ∧
      (∀ f c, Rd_entry_d f c C → Mf_value_d κ U f c) ∧ M.mem E U ∧
      ∀ x, M.mem x E ↔ M.mem x κ ∧ ∀ f c, Rd_entry_d f c C → Rd_entry_d x c f := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨Q, space⟩ := ZF.exists_functionSpace hZF I κ A
  let φ : UnarySchema 2 := { code := closedₛ fn0_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨J, hJ⟩ := ZF.separation_exists_d hZF φ ⟨Fin.cases A (fun _ => κ), fun _ => κ⟩ X
  have spec f : M.mem f J ↔ M.mem f X ∧ Fn0_d κ A f :=
    (hJ f).trans (and_congr_right fun _ => readₛ fn0_sat_l hZF.1 ..)
  have subX : M.MemberSubset J X := fun f hf => ((spec f).mp hf).1
  have subQ : M.MemberSubset J Q := fun f hf =>
    (space f).mpr (fn0_function_l (ZF.modelsKP hZF) ((spec f).mp hf).2)
  obtain_dep ⟨d, hd⟩ := ZF.exists_restriction hZF I j J
  have smallJ : M.IsSetInjectionFromTo I d J μ :=
    ⟨hd.isSetFunctionFromTo smallX.1 subX,
      fun f g y hfy hgy => smallX.2 f g y ((hd.2 f y).mp hfy).2 ((hd.2 g y).mp hgy).2⟩
  obtain_dep ⟨C, E, result⟩ := nm_joint_fiber_l hZF hU complete hμ hν smallJ smallA space subQ
  exact_pack ⟨J, C, E, spec, ⟨d, smallJ⟩, result⟩

end YesMetaZFC.SetTheory.LargeCardinal
