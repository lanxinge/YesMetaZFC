import YesMetaZFC.SetTheory.Topology.OmegaStarNovak
import YesMetaZFC.SetTheory.Filter.AlmostChain
import YesMetaZFC.SetTheory.Filter.CountablePseudointersection
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # ω* 的 Novák 数严格大于 ω₁ -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics FilterZF

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem os_basic_nonempty_l (Z : M.Models ZFC) {ω P S τ A} (hw : M.IsOmega ω)
    (space : Os_space_d I ω P S τ) (aw : M.MemberSubset A ω) (ai : ¬ Finite_d I ω A) :
    ∃ p, M.mem p S ∧ M.mem A p := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨R, rr⟩ := KP.exists_singleton K A
  obtain ⟨O, emp⟩ := KP.exists_empty K
  obtain ⟨p, hp, free, inc⟩ := fi_almost_chain_ultrafilter_l I Z hw
    (fun B br => ((rr B).mp br).symm ▸ And.intro aw ai)
    (fun B br C cr => Or.inl ⟨O, ZF.finite_empty_l I h hw emp, fun x hx =>
      Or.inl ((((rr B).mp br).trans ((rr C).mp cr).symm) ▸ hx)⟩)
  exact ⟨p, (space.points p).mpr ⟨hp, free⟩, inc A ((rr A).mpr rfl)⟩

/-- 在一个非空基本闭开集内，取落在指定稠密开集中的基本闭开细化。 -/
private theorem os_dense_refine_l (Z : M.Models ZFC) {ω P S τ A U} (hw : M.IsOmega ω)
    (space : Os_space_d I ω P S τ) (aw : M.MemberSubset A ω) (ai : ¬ Finite_d I ω A)
    (uo : M.mem U τ) (dense : Os_dense_d P S U) :
    ∃ B, M.MemberSubset B A ∧ ¬ Finite_d I ω B ∧ ∀ p, M.mem p S → M.mem B p → M.mem p U := by
  let h := ZFC.models_zf_l Z
  have open' := (space.opens U).mp uo
  obtain ⟨p, pu, ap⟩ := dense A ((space.power A).mpr aw) (os_basic_nonempty_l I Z hw space aw ai)
  have ps := open'.1 p pu
  obtain ⟨C, cp, cq, inside⟩ := open'.2 p pu
  obtain ⟨B, bb⟩ := KP.intersection_exists_d (ZF.modelsKP h) A C
  have fp := (space.points p).mp ps
  have bp := inter_mem_d fp.1.1 ap cq bb
  refine ⟨B, fun x hx => ((bb x).mp hx).1, fp.2 B bp, fun q qs bq => ?_⟩
  exact inside q qs (((space.points q).mp qs).1.1.2.2.1 B C bq
    (fun x hx => ((bb x).mp hx).2) ((space.power C).mp cp))

private set_predicate Os_novak_step_d / os_novak_step_m (ω S e F A) in M using I :=
  ⟪A ⊆ ω ∧ ¬ finite_sat_l(ω, A) ∧
    (∀ j B, Formula.satisfies_orderedPairMem_iff(j, B, F) → Fe_subset_d(ω, A, B)) ∧
    ∀ i U, Formula.satisfies_isDomain_iff(i, F) → Formula.satisfies_orderedPairMem_iff(i, U, e) →
      ∀ p ∈ S, A ∈ p → p ∈ U⟫

/-- 沿 ω₁ 递归选择递减的基本闭开集，真初段用可数伪交，最后用自由超滤延拓。 -/
theorem os_novak_omega1_l (Z : M.Models ZFC) {ω κ P S τ} (hw : M.IsOmega ω)
    (sc : M.IsCardinalSuccessor I κ ω) (space : Os_space_d I ω P S τ) :
    Os_novak_gt_d I κ P S τ := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := sc.1.1
  intro D size opens
  by_cases nonempty : ∃ U, M.mem U D
  · obtain ⟨U₀, u₀⟩ := nonempty
    obtain ⟨j, ji⟩ := size
    obtain ⟨e, ee, enum⟩ := ZF.injection_retract_l I h ji (fun _ => id) u₀
    let φ : BinarySchema 3 := {code := closedₛ (os_novak_step_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push S |>.push e
    have sat F A : φ.denote ρ F A ↔ Os_novak_step_d I ω S e F A := readₛ os_novak_step_sat_l I h.1 ..
    have row {F i} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) j A (ja : M.PairMember I j A F) :
        ∃ H, M.IsRestrictionOf I H F j ∧ Os_novak_step_d I ω S e H A :=
      (seq.2 j ((seq.1.2.2 j).mpr ⟨A, ja⟩) A ja).imp fun H hh => ⟨hh.1, (sat H A).mp hh.2⟩
    have history {i F R} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (rr : M.IsRangeOf I R F) :
        (∀ A, M.mem A R → M.MemberSubset A ω ∧ ¬ Finite_d I ω A) ∧
        ∀ A, M.mem A R → ∀ B, M.mem B R → Fe_subset_d I ω A B ∨ Fe_subset_d I ω B A := by
      refine ⟨fun A ar => ?_, fun A ar B br => ?_⟩
      · obtain ⟨j, ja⟩ := (rr A).mp ar
        obtain ⟨_, _, data⟩ := row seq j A ja
        exact ⟨data.1, data.2.1⟩
      · obtain ⟨j, ja⟩ := (rr A).mp ar
        obtain ⟨k, kb⟩ := (rr B).mp br
        obtain ⟨H, hr, ad⟩ := row seq j A ja
        obtain ⟨J, jr, bd⟩ := row seq k B kb
        rcases seq.1.1.compare_eq_l h.1 ((seq.1.2.2 j).mpr ⟨A, ja⟩) ((seq.1.2.2 k).mpr ⟨B, kb⟩) with eq | jk | kj
        · subst k
          have eq := seq.1.2.1.2 j A B ja kb
          obtain ⟨O, emp⟩ := KP.exists_empty K
          exact Or.inl ⟨O, ZF.finite_empty_l I h hw emp, fun x hx => Or.inl (eq ▸ hx)⟩
        · exact Or.inr (bd.2.2.1 j A ((jr.2 j A).mpr ⟨jk, ja⟩))
        · exact Or.inl (ad.2.2.1 k B ((hr.2 k B).mpr ⟨kj, kb⟩))
    obtain ⟨F, seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw ko φ ρ (by
      intro i H ik hs
      obtain ⟨R, rr⟩ := ZF.exists_range_of_setFunction h I hs.1.2.1 hs.1.2.2
      obtain ⟨rs, chain⟩ := history hs rr
      have fn : M.IsSetFunctionFromTo I H i R :=
        ⟨hs.1.2.1, hs.1.2.2, fun j hi => ((hs.1.2.2 j).mp hi).imp fun A ja => ⟨(rr A).mpr ⟨j, ja⟩, ja⟩⟩
      have count := ZF.ordinal_image_bound_l I h (hw.isOrdinal K) (ZF.cardinal_succ_bound_l I h sc ik)
        fn (fun A ar => ((rr A).mp ar).imp fun j ja => ⟨fn.input_mem_of_pairMember ja, ja⟩)
      obtain ⟨p, pf, _, rp, free, _⟩ := fi_almost_chain_filter_l I h hw rs chain
      obtain ⟨A, aw, ai, lower⟩ := fi_countable_pseudointersection_l I h hw space.power pf free rp count
      obtain ⟨U, ud, iu⟩ := ee.2.2 i ik
      obtain ⟨B, ba, bi, inside⟩ := os_dense_refine_l I Z hw space aw ai (opens U ud).1 (opens U ud).2
      refine ⟨B, (sat H B).mpr ⟨fun x hx => aw x (ba x hx), bi, ?_, ?_⟩⟩
      · intro j T jt
        obtain ⟨O, emp⟩ := KP.exists_empty K
        exact fe_subset_trans_l I h hw ⟨O, ZF.finite_empty_l I h hw emp, fun x hx => Or.inl (ba x hx)⟩
          (lower T ((rr T).mpr ⟨j, jt⟩))
      · intro j V jd jv
        have eq := jd.eq h.1 hs.1.2.2
        exact (ee.1.2 i U V iu (eq ▸ jv)) ▸ inside)
    obtain ⟨R, rr⟩ := ZF.exists_range_of_setFunction h I seq.1.2.1 seq.1.2.2
    obtain ⟨rs, chain⟩ := history seq rr
    obtain ⟨p, hp, free, inc⟩ := fi_almost_chain_ultrafilter_l I Z hw rs chain
    have ps := (space.points p).mpr ⟨hp, free⟩
    refine ⟨p, ps, fun U ud => ?_⟩
    obtain ⟨i, ik, ui⟩ := ji.1.2.2 U ud
    obtain ⟨B, ib⟩ := (seq.1.2.2 i).mp ik
    obtain ⟨H, hr, data⟩ := row seq i B ib
    exact data.2.2.2 i U (hr.isDomainOf seq.1.2.2 (ko.transitive i ik))
      (enum U i ui) p ps (inc B ((rr B).mpr ⟨i, ib⟩))
  · have inf : ¬ Finite_d I ω ω := fun ⟨n, nw, f, ff⟩ => ZF.omega_not_le_finite_l I h hw n nw ⟨f, ff⟩
    obtain ⟨p, ps, _⟩ := os_basic_nonempty_l I Z hw space (fun _ => id) inf
    exact ⟨p, ps, fun U ud => (nonempty ⟨U, ud⟩).elim⟩

end YesMetaZFC.SetTheory.Topology
