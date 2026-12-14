import YesMetaZFC.SetTheory.Filter.FiniteBase
import YesMetaZFC.SetTheory.Combinatorics.Pseudointersection
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 自由滤子的可数子族有无限伪交 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project Combinatorics

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fi_prefix_points_d / fi_prefix_points_m (f n x) in M using I :=
  ⟪∀ i ∈ n, ∀ A, Formula.satisfies_orderedPairMem_iff(i, A, f) → x ∈ A⟫

set_predicate Fi_prefix_meet_d / fi_prefix_meet_m (ω f n T) in M using I :=
  ⟪∀ x, x ∈ T ↔ x ∈ ω ∧ Fi_prefix_points_d(f, n, x)⟫

/-- 任一内部 ω 列的有限前缀交形成实际函数图。 -/
theoremₛ fi_prefix_meets_l (h : M.Models ZF) {ω P f}
    (pow : M.IsPowerSetOf P ω) :
    ∃ C, M.IsSetFunctionFromTo I C ω P ∧ ∀ n T, M.PairMember I n T C ↔ M.mem n ω ∧ Fi_prefix_meet_d I ω f n T := by
  obtainₛ C, cc, read := ⟪n ∈ ω ↦ T ∈ P | Fi_prefix_meet_d(ω, f, n, T)⟫ using I
  case total =>
    intro n nw
    let ψ : UnarySchema 2 := {code := closedₛ (fi_prefix_points_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push n
    have view x : ψ.denote η x ↔ Fi_prefix_points_d I f n x := readₛ fi_prefix_points_sat_l I ..
    obtain ⟨T, tt⟩ := ZF.separation_exists_d h ψ η ω
    exact ⟨T, (fun x => (tt x).trans (and_congr_right fun _ => view x))⟩
  case unique =>
    exact fun n _ T U ht hu => h.1.eq_of_same_members T U (fun x =>
      (ht x).trans (hu x).symm)
  case bound => exact fun n T _ ht => (pow T).mpr fun x hx => ((ht x).mp hx).1
  exact ⟨C, cc, read⟩

/-- 每个前缀交是原取值域的一个实际有限交。 -/
theoremₛ fi_prefix_base_l (h) {ω S f n T} (hw : M.IsOmega ω)
    (ff : M.IsSetFunctionFromTo I f ω S) (nw : M.mem n ω) (tt : Fi_prefix_meet_d I ω f n T) :
    Fi_finite_base_d I ω ω S T := by
  let wo := hw.isOrdinal (ZF.modelsKP h)
  obtainₛ g, gg := ⟪f ↾ n⟫ using I
  have gs := gg.isSetFunctionFromTo ff (wo.transitive n nw)
  obtainₛ R, rr := ⟪ranₛ(g)⟫
  have gr : M.IsSetFunctionFromTo I g n R := ⟨gs.1, gs.2.1, fun i hi =>
    (gs.2.2 i hi).imp fun A ha => ⟨(rr A).mpr ⟨i, ha.2⟩, ha.2⟩⟩
  have fin := ZF.finite_image_l I h hw ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ => id)⟩ gr
    (fun A ar => ((rr A).mp ar).imp fun i ia => ⟨gs.input_mem_of_pairMember ia, ia⟩)
  refine ⟨R, fun A ar => ((rr A).mp ar).elim fun _ ia => gs.output_mem_of_pairMember ia, fin, ?_⟩
  intro x
  exact (tt x).trans (and_congr_right fun _ => ⟨fun hx A ha =>
    ((rr A).mp ha).elim fun i ia => hx i ((gg.2 i A).mp ia).1 A ((gg.2 i A).mp ia).2,
    fun hx i hi A ia => hx A ((rr A).mpr ⟨i, (gg.2 i A).mpr ⟨hi, ia⟩⟩)⟩)

/-- 较晚的前缀交包含于较早的前缀交。 -/
theoremₛ fi_prefix_desc_l {ω f i n A B} (o : M.IsOrdinal n) (in' : M.mem i n)
    (aa : Fi_prefix_meet_d I ω f i A) (bb : Fi_prefix_meet_d I ω f n B) :
    M.MemberSubset B A := fun x hx =>
  (aa x).mpr ⟨((bb x).mp hx).1, fun j ji T jt => ((bb x).mp hx).2 j (o.transitive i in' j ji) T jt⟩

/-- 先取枚举的实际递减有限交列，再用逐行对角选点取得模有限下界。 -/
theoremₛ fi_countable_pseudointersection_l (h) {ω P p S} (hw pow) (filter' : IsFilter_d ω p) (free : ∀ A, M.mem A p → ¬ Finite_d I ω A)
    (sp : M.MemberSubset S p) (size : M.CardinalLessOrEqual I S ω) :
    ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧ ∀ A, M.mem A S → Fe_subset_d I ω X A := by
  let wo := hw.isOrdinal (ZF.modelsKP h)
  obtain ⟨j, ji⟩ := size
  obtain ⟨f, ff, covers⟩ := ZF.injection_retract_l I h ji sp filter'.2.1
  obtain ⟨C, cc, read⟩ := fi_prefix_meets_l I h pow (f := f)
  have row n T (nt : M.PairMember I n T C) := ((read n T).mp nt).2
  obtain ⟨X, xw, xi, lower⟩ := fe_pseudointersection_l I h hw pow cc
    (fun n T nt => by
      obtain ⟨R, rs, rf, meet⟩ := fi_prefix_base_l I h hw ff (cc.input_mem_of_pairMember nt) (row n T nt)
      balance [free, fi_filter_finite_meet_l])
    (fun i n A B in' ia nb =>
      fi_prefix_desc_l I (wo.mem (cc.input_mem_of_pairMember nb)) in' (row i A ia) (row n B nb))
  refine ⟨X, xw, xi, fun A ha => ?_⟩
  obtain ⟨i, iw, ai⟩ := ji.1.2.2 A ha
  obtain ⟨n, sn, nw⟩ := hw.1.2 i iw
  obtain ⟨T, _, nt⟩ := cc.2.2 n nw
  obtain ⟨F, hf, err⟩ := lower n T nt
  exact ⟨F, hf, fun x hx => (err x hx).imp_left (fun hT =>
    ((row n T nt x).mp hT).2 i sn.predecessor_mem A (covers A i ai))⟩

end YesMetaZFC.SetTheory.FilterZF
