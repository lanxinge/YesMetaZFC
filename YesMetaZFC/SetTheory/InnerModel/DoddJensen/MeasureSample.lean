import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupport
import YesMetaZFC.SetTheory.Filter.Relative
open scoped YesMetaZFC.Tactic.Slim

/-! # 可数交与任意序数支撑的共同赋值

给每一项再交一个尾集，可以剔除指定可数集。因此任一可数族的公共部分
容纳 ω₁ 长的递增列。只用滤基的有向性，不要求其谓词生成源模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ U : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_cc_d / dj_cc_m (ω κ U) in M using e :=
  ⟪∀ F, Fn0_d(ω,U,F) → ∃ v ∈ κ, ∀ i A, rd_entry0_sat_l(i,A,F) → v ∈ A⟫

variable (e : Extensional M) in
private set_predicate Dj_avoid_d / dj_avoid_m (F H g i D) in M using e :=
  ⟪(∀ A, rd_entry0_sat_l(i,A,F) → D ⊆ A) ∧ ∀ x ∈ H, rd_entry0_sat_l(x,i,g) → x ∉ D⟫

theoremₛ dj_uncountable_seq_l (Z : M.Models ZF) {H} (hw : M.IsOmega ω)
    (ok : M.IsOrdinal κ) (sub : M.MemberSubset H κ)
    (big : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) H ω) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ τ e, M.IsCardinal I τ ∧ M.mem ω τ ∧ M.IsSetFunctionFromTo I e τ H ∧
      M.IsIncreasingOrdinalSequence I e τ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  haveₛ⟨τ, ht⟩ := ZF.exists_hartogsNumber Z I ω
  have wt := (ht.2 ω (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  haveₛ⟨R, α, read, order, type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I ok sub
  haveₛ oa := type.isOrdinal via []
  haveₛ⟨g, cl, ran⟩ := type
  have fn : M.IsSetFunctionFromTo I g H α :=
    ⟨cl.1, cl.2.1, fun x hx => ((cl.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
  have bij : M.IsSetBijectionFromTo I g H α := ⟨⟨fn, cl.isSetInjective Z I order⟩,
    fun y hy => ((ran y).mp hy).imp fun x h => ⟨fn.input_mem_of_pairMember h, h⟩⟩
  obtainₛ f, fb, inv := ⟪invₛ(g)⟫
  have le : M.MemberSubset τ α := by
    rcases KP.ordinal_trichotomy_l k ht.1 oa with rfl | lt | gt
    · balance via []
    · exact oa.transitive τ lt
    · haveₛ⟨_, az⟩ := (ht.2 α oa).mp gt
      exact (big (ZF.exists_compositionInjection Z I bij.1 az)).elim
  obtainₛ e, res := ⟪f ↾ τ⟫ using I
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

theoremₛ Dj_cc_d.sample_l (hw) (ok : M.IsOrdinal κ) (base : FilterZF.Base_d κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (cc : Dj_cc_d ω κ U) :
    Nm_sample_d I ω κ U := by
  classical
  intro F fn
  obtainₛ H, read := ⟪x ∈ κ | ∀ i A, rd_entry0_sat_l(i, A, F) → x ∈ A⟫
  have hk : M.MemberSubset H κ := fun x hx => ((read x).mp hx).1
  have big : ¬ M.CardinalLessOrEqual I H ω := by
    rintro ⟨g, inj⟩
    let η : Env M 3 := ⟨fun i => [F, H, g].get i, fun _ => F⟩
    let ψ : BinarySchema 3 := ⟨closedₛ dj_avoid_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    have sat i A : ψ.denote η i A ↔ Dj_avoid_d F H g i A := readₛ dj_avoid_sat_l Z.1 ..
    haveₛ⟨G, fg, choice⟩ := ZFC.uniformize_formula_l I C ψ η (X := ω) (Y := U) (by
      intro i hi
      chaseₛ [fn] at i as ⟨A, au, ia⟩
      have same D (id : Rd_entry_d i D F) := (fn0_function_l k fn).1.2 i D A id ia
      by_cases hit : ∃ x, Rd_entry_d x i g
      · haveₛ⟨x, xi⟩ := hit
        haveₛ⟨T, tu, tail⟩ := tails x (hk x (by chaseₛ))
        haveₛ⟨D, du, da, dt⟩ := base.meet A T au tu
        refine ⟨D, du, (sat i D).mpr ⟨fun E ie => (same E ie).symm ▸ da, ?_⟩⟩
        intro y _ yi yd
        have eq := inj.2 y x i yi xi
        exact KP.mem_irrefl_d k x (eq ▸ tail y (dt y yd))
      · exact ⟨A, au, (sat i A).mpr ⟨fun E ie => (same E ie).symm ▸ fun _ h => h,
          fun x _ xi => (hit ⟨x, xi⟩).elim⟩⟩)
    haveₛ⟨x, xk, common⟩ := cc G (fn0_of_function_l k fg)
    have xh : M.mem x H := by
      refine (read x).mpr ⟨xk, ?_⟩
      intro i A ia
      chaseₛ [fg] at i as ⟨D, _, id⟩
      exact ((sat i D).mp (choice i D id)).1 A ia x (common i D id)
    chaseₛ [inj] at x as ⟨i, iw, xi⟩
    chaseₛ [fg] at i as ⟨D, _, id⟩
    exact ((sat i D).mp (choice i D id)).2 x xh xi (common i D id)
  haveₛ⟨τ, e, card, wt, fe, inc⟩ := dj_uncountable_seq_l Z hw ok hk big
  exact ⟨H, τ, e, hk, card, wt, fe, inc, fun i A ia x hx => ((read x).mp hx).2 i A ia⟩

end YesMetaZFC.SetTheory.InnerModel
