import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportWellFounded

/-! # 任意外部可数交非空蕴含单测度前鼠模型可迭代

给每一项再交一个尾集，可以剔除指定可数集。故任一可数族的公共部分
能容纳一条 ω₁ 长的递增列，足以同时安放下降列的全部有限支撑。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ U X : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_cc_d / dj_cc_m (ω κ U) in M using e :=
  ⟪∀ F, Fn0_d(ω,U,F) → ∃ v ∈ κ, ∀ i A, rd_entry0_sat_l(i,A,F) → v ∈ A⟫

variable (e : Extensional M) in
private set_predicate Dj_avoid_d / dj_avoid_m (F H g i D) in M using e :=
  ⟪(∀ A, rd_entry0_sat_l(i,A,F) → D ⊆ A) ∧ ∀ x ∈ H, rd_entry0_sat_l(x,i,g) → x ∉ D⟫

theorem dj_uncountable_seq_l (Z : M.Models ZF) {H : M.Domain} (hw : M.IsOmega ω)
    (ok : M.IsOrdinal κ) (sub : M.MemberSubset H κ)
    (big : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) H ω) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ τ e, M.IsCardinal I τ ∧ M.mem ω τ ∧ M.IsSetFunctionFromTo I e τ H ∧
      M.IsIncreasingOrdinalSequence I e τ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨τ, ht⟩ := ZF.exists_hartogsNumber Z I ω
  have wt := (ht.2 ω (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨R, α, read, order, type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I ok sub
  have oa := type.isOrdinal Z I order
  obtain_dep ⟨g, cl, ran⟩ := type
  have fn : M.IsSetFunctionFromTo I g H α :=
    ⟨cl.1, cl.2.1, fun x hx => ((cl.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
  have bij : M.IsSetBijectionFromTo I g H α := ⟨⟨fn, cl.isSetInjective Z I order⟩,
    fun y hy => ((ran y).mp hy).imp fun x h => ⟨fn.input_mem_of_pairMember h, h⟩⟩
  obtain_dep ⟨f, fb, inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have le : M.MemberSubset τ α := by
    rcases KP.ordinal_trichotomy_l k ht.1 oa with rfl | lt | gt
    · exact fun _ h => h
    · exact oa.transitive τ lt
    · obtain_dep ⟨_, az⟩ := (ht.2 α oa).mp gt
      exact (big (ZF.exists_compositionInjection Z I bij.1 az)).elim
  obtain_dep ⟨e, res⟩ := ZF.exists_restriction Z I f τ
  have ef := res.isSetFunctionFromTo fb.1.1 le
  refine ⟨τ, e, ht.isCardinal Z I, wt, ef, ⟨⟨ht.1, ef.1, ef.2.1⟩, ?_⟩, ?_⟩
  · exact fun _ _ x ix => ok.mem (sub x (ef.output_mem_of_pairMember ix))
  · intro i _ j _ ij x y ix jy
    have xi := (inv i x).mp ((res.2 i x).mp ix).2
    have yj := (inv j y).mp ((res.2 j y).mp jy).2
    exact ((read x y).mp ((cl.relation_iff_mem Z I order xi yj).mpr ij)).2.2

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem Dj_stage_d.sample_l (hw : M.IsOmega ω) (st : Dj_stage_d κ X U) (cc : Dj_cc_d ω κ U) :
    Nm_sample_d I ω κ U := by
  classical
  intro F fn
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : UnarySchema 1 := ⟨closedₛ .forallE (.forallE (.imp
    (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)))⟩
  obtain_dep ⟨H, sep⟩ := ZF.separation_exists_d Z φ ρ κ
  have read x : M.mem x H ↔ M.mem x κ ∧ ∀ i A, Rd_entry_d i A F → M.mem x A := by
    refine (sep x).trans (and_congr_right fun _ => ?_)
    simp only [φ, schema_read, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  have hk : M.MemberSubset H κ := fun x hx => ((read x).mp hx).1
  have big : ¬ M.CardinalLessOrEqual I H ω := by
    rintro ⟨g, inj⟩
    let η : Env M 3 := ⟨fun i => [F, H, g].get i, fun _ => F⟩
    let ψ : BinarySchema 3 := ⟨closedₛ dj_avoid_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    have sat i A : ψ.denote η i A ↔ Dj_avoid_d F H g i A := readₛ dj_avoid_sat_l Z.1 ..
    obtain_dep ⟨G, fg, choice⟩ := ZFC.uniformize_formula_l I C ψ η (X := ω) (Y := U) (by
      intro i hi
      obtain_dep ⟨A, au, ia⟩ := fn.2.1 i hi
      have same D (id : Rd_entry_d i D F) := (fn0_function_l k fn).1.2 i D A id ia
      by_cases hit : ∃ x, Rd_entry_d x i g
      · obtain_dep ⟨x, xi⟩ := hit
        obtain_dep ⟨T, tu, tail⟩ := st.tails x (hk x (inj.1.input_mem_of_pairMember xi))
        obtain_dep ⟨D, du, da, dt⟩ := st.ultra.base.meet A T au tu
        refine ⟨D, du, (sat i D).mpr ⟨fun E ie => (same E ie).symm ▸ da, ?_⟩⟩
        intro y _ yi yd
        have eq := inj.2 y x i yi xi
        exact KP.mem_irrefl_d k x (eq ▸ tail y (dt y yd))
      · exact ⟨A, au, (sat i A).mpr ⟨fun E ie => (same E ie).symm ▸ fun _ h => h,
          fun x _ xi => (hit ⟨x, xi⟩).elim⟩⟩)
    obtain_dep ⟨x, xk, common⟩ := cc G (fn0_of_function_l k fg)
    have xh : M.mem x H := by
      refine (read x).mpr ⟨xk, ?_⟩
      intro i A ia
      obtain_dep ⟨D, _, id⟩ := fg.2.2 i (fn.bound_l ia).1
      exact ((sat i D).mp (choice i D id)).1 A ia x (common i D id)
    obtain_dep ⟨i, iw, xi⟩ := inj.1.2.2 x xh
    obtain_dep ⟨D, _, id⟩ := fg.2.2 i iw
    exact ((sat i D).mp (choice i D id)).2 x xh xi (common i D id)
  obtain_dep ⟨τ, e, card, wt, fe, inc⟩ := dj_uncountable_seq_l Z hw st.ordinal hk big
  exact ⟨H, τ, e, hk, card, wt, fe, inc, fun i A ia x hx => ((read x).mp hx).2 i A ia⟩

theorem Dj_stage_d.countable_iterable_l (hw : M.IsOmega ω) (st : Dj_stage_d κ X U)
    (cc : Dj_cc_d ω κ U) : Dj_iterable_d k κ X U :=
  st.iterable_l C hw (st.sample_l C hw cc)

/-- 每个以不可数正则基数上的 club 滤子迹为测度的实际前鼠模型都有任意序数长的规范历史。 -/
theorem dj_club_iterable_l (Z : M.Models ZFC) {ω κ X U F : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) (cut : Ra_cut_d F X U) (st : Dj_stage_d κ X U) :
    Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) κ X U := by
  apply st.countable_iterable_l Z hw
  intro P fn
  have ff := fn.mono_target_l (fun A au => (cut.1 A au).2)
  obtain_dep ⟨H, hh, meet⟩ := oc_filter_small_inter_l Z hw wκ reg wκ club ff
  obtain_dep ⟨x, xh, _⟩ := hh.2 ω wκ
  exact ⟨x, hh.1.1 x xh, fun i A ia => meet i A ia x xh⟩

end YesMetaZFC.SetTheory.InnerModel
