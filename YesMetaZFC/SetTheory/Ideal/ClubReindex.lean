import YesMetaZFC.SetTheory.Ord.CardinalTail
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 尾段编号的共同不动点

对每个起点取尾段编号的闭点集，再取对角交。
由此得到同一条闭无界集，截去任意首段时都固定其中较晚的指标。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω κ α i : M.Domain}
namespace Ideal

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate Oc_tail_row_d / oc_tail_row_m (κ α i E) in M using I :=
  ⟪Oc_club_d(κ,E) ∧ ∃ f, Formula.satisfies_isInjectionFromTo_iff(f,α,α) ∧
    (∀ x, (∃ j, Formula.satisfies_orderedPairMem_iff(j,x,f)) ↔ x ∈ α ∧ (Formula.satisfies_extensionalEq_iff_eq(i,x) ∨ i ∈ x)) ∧
    (∀ j k x y, Formula.satisfies_orderedPairMem_iff(j,x,f) → Formula.satisfies_orderedPairMem_iff(k,y,f) →
      (j ∈ k ↔ x ∈ y)) ∧ Formula.satisfies_orderedPairMem_iff(κ,κ,f) ∧
    ∀ m ∈ E, Formula.satisfies_orderedPairMem_iff(m,m,f)⟫

omit I in
private theoremₛ oc_tail_row_l (Z : M.Models ZF) (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (step : M.SuccessorOf α κ) (ik : M.mem i κ) :
    ∃ E, Oc_tail_row_d (kp_pair_l (ZF.modelsKP Z)) κ α i E := by
  let k := ZF.modelsKP Z
  let J := kp_pair_l k
  have ok := reg.isCardinal.1
  obtain_dep ⟨f, tail, kk⟩ := ot_cardinal_tail_l J Z reg ik step
  obtainₛ g, res := ⟪f ↾ κ⟫ using J
  have sub := tail.ordinal.transitive κ step.predecessor_mem
  have raw := fn0_of_function_l k (res.isSetFunctionFromTo tail.inject.1 sub)
  have fn : Fn0_d κ κ g := raw.retarget_l fun x y xy =>
    (tail.order x κ y κ ((res.2 x y).mp xy).2 kk).mp (raw.bound_l xy).1
  obtain_dep ⟨D, cd, closed⟩ := oc_fn_club_l J Z hw wk reg fn
  obtain_dep ⟨B, cb, high⟩ := oc_tail_club_l k reg.isLimitOrdinal ik
  obtain_dep ⟨E, ce, both⟩ := oc_inter_club_l J Z hw wk reg cd cb
  refine ⟨E, ce, f, tail.inject, tail.range, tail.order, kk, ?_⟩
  intro m me
  obtain ⟨md, mb⟩ := (both m).mp me
  obtain ⟨mk, im⟩ := (high m).mp mb
  obtain_dep ⟨j, jm⟩ := (tail.range m).mpr ⟨sub _ mk, .inr im⟩
  have jk := (tail.order j κ m κ jm kk).mpr mk
  have edge := (res.2 j m).mpr ⟨jk, jm⟩
  rcases ok.compare_eq_l Z.1 jk mk with rfl | lt | gt
  · exact jm
  · exact (KP.mem_irrefl_d k m (((closed m).mp md).2.2 j m lt edge)).elim
  · exact (LargeCardinal.nm_no_drop_l J Z ok (fn0_function_l k fn) (fun x y u v xy xu yv =>
      (tail.order x y u v ((res.2 x u).mp xu).2 ((res.2 y v).mp yv).2).mp xy) j m edge gt).elim

omit I in
theoremₛ oc_reindex_club_l (C : M.Models ZFC) (hw wk)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (step) :
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
    ∃ D, Oc_club_d κ D ∧ ∀ i, M.mem i κ → ∃ f, Ot_reindex_d J α i α f ∧
      M.PairMember J κ κ f ∧ ∀ m, M.mem i m → M.mem m D → M.PairMember J m m f := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  let J := kp_pair_l k
  let φ : BinarySchema 2 := {code := closedₛ oc_tail_row_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => α), fun _ => κ⟩
  have sat a E : φ.denote ρ a E ↔ Oc_tail_row_d J κ α a E := readₛ oc_tail_row_sat_l J Z.1 ..
  obtain_dep ⟨_, F, fn, pick⟩ := ZFC.collect_choice_l J C φ ρ κ (fun a ak =>
    (oc_tail_row_l Z hw wk reg step ak).imp fun E ce => (sat a E).mpr ce)
  have row a E h := (sat a E).mp (pick a E h)
  obtain_dep ⟨D, cd, diag⟩ := oc_diagonal_club_l J Z hw wk reg (fn0_of_function_l k fn)
    (fun a E h => (row a E h).1)
  refine ⟨D, cd, fun a ak => ?_⟩
  obtain_dep ⟨E, _, ae⟩ := fn.2.2 a ak
  obtain_dep ⟨_, f, inj, ran, ord, endpt, fix⟩ := row a E ae
  exact ⟨f, ⟨KP.successor_isOrdinal k reg.isCardinal.1 step, inj, ran, ord⟩, endpt,
    fun m am md => fix m (((diag m).mp md).2 a E am ae)⟩

end Ideal

end YesMetaZFC.SetTheory
