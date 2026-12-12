import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 闭无界滤子的小交与递增取值

对实际序列统一选取每一项包含的闭无界集。交集仍闭无界，其成员序型
至少达到原正则基数，因此也给出整段递增坐标。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theorem oc_filter_small_inter_l (Z : M.Models ZFC) {ω κ δ F P : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (dκ : M.mem δ κ) (club : Oc_club_filter_d κ F) (fn : Fn0_d δ F P) :
    ∃ C, Oc_club_d κ C ∧ ∀ i A, Rd_entry_d i A P → M.MemberSubset C A := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨S, hS⟩ := ZF.exists_powerSet z κ
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => P), fun _ => κ⟩
  let φ : BinarySchema 2 := ⟨closedₛ .conj (oc_club_m (.bound 2) .newest)
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (Formula.subset (.bound 1) .newest)))⟩
  have sat i C : φ.denote ρ i C ↔ Oc_club_d κ C ∧ ∃ A, Rd_entry_d i A P ∧ M.MemberSubset C A := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      oc_club_sat_l, rd_entry0_sat_l k.1, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨G, fG, cols⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := δ) (Y := S) (by
    intro i hi
    obtain_dep ⟨A, af, ia⟩ := fn.2.1 i hi
    obtain_dep ⟨_, C, hC, ca⟩ := (club A).mp af
    exact ⟨C, (hS C).mpr hC.1.1, (sat i C).mpr ⟨hC, A, ia, ca⟩⟩)
  obtain_dep ⟨C, hC, common⟩ := oc_small_inter_club_l I z hw wκ reg dκ (fn0_of_function_l k fG)
    fun i B ib => ((sat i B).mp (cols i B ib)).1
  refine ⟨C, hC, fun i A ia x hx => ?_⟩
  have hi := (fn.bound_l ia).1
  obtain_dep ⟨B, _, ib⟩ := fG.2.2 i hi
  obtain_dep ⟨_, A', ia', ba⟩ := (sat i B).mp (cols i B ib)
  have eq := (fn0_function_l k fn).1.2 i A' A ia' ia
  exact eq ▸ ba x (((common x).mp hx).2 i B ib)

/-- 小指标集不必本身是序数，实际良序枚举把它化为短序列。 -/
theorem oc_filter_indexed_inter_l (Z : M.Models ZFC) {ω κ δ A F P : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (dκ : M.mem δ κ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) A δ)
    (club : Oc_club_filter_d κ F) (fn : Fn0_d A F P) :
    ∃ C, Oc_club_d κ C ∧ ∀ i B, Rd_entry_d i B P → M.MemberSubset C B := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have oκ := reg.isCardinal.1
  obtain_dep ⟨a, e, ca, he⟩ := ZF.bounded_cardinal_l I z (oκ.mem dκ) small
  obtain_dep ⟨g, hg⟩ := small
  obtain_dep ⟨f, hf⟩ := ZF.exists_compositionInjection z I he.1 hg
  have aκ : M.mem a κ := by
    rcases KP.ordinal_trichotomy_l k ca.1 oκ with rfl | lt | gt
    · exact (ZF.cardinal_not_le_member_l I z reg.isCardinal dκ ⟨f, hf⟩).elim
    · exact lt
    · obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection z I (ca.1.transitive κ gt)
      exact (ZF.cardinal_not_le_member_l I z reg.isCardinal dκ (ZF.exists_compositionInjection z I hj hf)).elim
  obtain_dep ⟨Q, hQ, comp⟩ := ZF.exists_compositionFunction z I he.1.1 (fn0_function_l k fn)
  obtain_dep ⟨C, hC, meet⟩ := oc_filter_small_inter_l Z hw wκ reg aκ club (fn0_of_function_l k hQ)
  refine ⟨C, hC, fun i B ib => ?_⟩
  obtain_dep ⟨j, hj, ji⟩ := he.2 i (fn.bound_l ib).1
  exact meet j B ((comp j B).mpr ⟨hj, i, ji, ib⟩)

/-- 正则基数上的 club 有该基数长度的实际递增取值图。 -/
theorem oc_club_increasing_l (Z : M.Models ZF) {κ C : M.Domain}
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (club : Oc_club_d κ C) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ e, M.IsSetFunctionFromTo I e κ C ∧ M.IsIncreasingOrdinalSequence I e κ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have oκ := reg.isCardinal.1
  obtain_dep ⟨R, a, read, order, type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I oκ club.1.1
  have oa := type.isOrdinal Z I order
  obtain_dep ⟨g, cl, ran⟩ := type
  have fn : M.IsSetFunctionFromTo I g C a :=
    ⟨cl.1, cl.2.1, fun x hx => ((cl.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
  have bij : M.IsSetBijectionFromTo I g C a := ⟨⟨fn, cl.isSetInjective Z I order⟩,
    fun y hy => ((ran y).mp hy).imp fun x h => ⟨fn.input_mem_of_pairMember h, h⟩⟩
  obtain_dep ⟨e, eb, inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have ef := eb.1.1
  have le : M.MemberSubset κ a := by
    rcases KP.ordinal_trichotomy_l k oκ oa with rfl | lt | short
    · exact fun _ h => h
    · exact oa.transitive κ lt
    · have er : M.IsRangeOf I C e := fun x =>
        ⟨fun hx => (eb.2 x hx).imp fun _ h => h.2, fun ⟨_, ex⟩ => ef.output_mem_of_pairMember ex⟩
      obtain_dep ⟨b, bκ, bound⟩ := (reg.range_bounded_of_domain_mem Z I short
        (ef.mono_target_l I club.1.1) er).exists_bound
      obtain_dep ⟨x, xC, bx⟩ := club.2 b bκ
      exact ((bound x xC).elim
        (fun eq => KP.mem_irrefl_d k b (eq ▸ bx))
        (fun xb => KP.mem_irrefl_d k x ((oκ.mem (club.1.1 x xC)).transitive b bx x xb))).elim
  obtain_dep ⟨f, hf⟩ := ZF.exists_restriction Z I e κ
  have ff := hf.isSetFunctionFromTo ef le
  refine ⟨f, ff, ⟨⟨⟨oκ, ff.1, ff.2.1⟩, ?_⟩, ?_⟩⟩
  · exact fun _ _ x ix => oκ.mem (club.1.1 x (ff.output_mem_of_pairMember ix))
  · intro i _ j _ ij x y ix jy
    have xi := (inv i x).mp ((hf.2 i x).mp ix).2
    have yj := (inv j y).mp ((hf.2 j y).mp jy).2
    exact ((read x y).mp ((cl.relation_iff_mem Z I order xi yj).mpr ij)).2.2

end YesMetaZFC.SetTheory.Ideal
