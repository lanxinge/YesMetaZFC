import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth
import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Filter.Pushforward

/-! # 由自然数函数确定的有限区间划分 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_bounds_d / ev_bounds_m (ω h a) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(a, ω, ω) ∧ Ev_incr_d(a) ∧
    (∀ z, Formula.satisfies_isEmpty_iff(z) → Formula.satisfies_orderedPairMem_iff(z, z, a)) ∧
    ∀ i j x y, Formula.satisfies_isSuccessor_iff(j, i) → Formula.satisfies_orderedPairMem_iff(i, x, a) →
      Formula.satisfies_orderedPairMem_iff(j, y, a) → ∀ k b,
        Ev_ord_le_d(k, x) → Formula.satisfies_orderedPairMem_iff(k, b, h) → b ∈ y⟫

private set_predicate Ev_bound_step_d / ev_bound_step_m (g x y) in M using I :=
  ⟪x ∈ y ∧ ∀ b, Formula.satisfies_orderedPairMem_iff(x, b, g) → b ∈ y⟫

/-- 边界列从零开始，后一边界严格超过前一边界之前的所有函数值。 -/
theoremₛ ev_boundaries_l (Z : M.Models ZFC) {ω h} (hw : M.IsOmega ω) (hh : M.IsSetFunctionFromTo I h ω ω) :
    ∃ a, Ev_bounds_d I ω h a := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hw.isOrdinal K
  obtain ⟨g, hg, inc, major⟩ := ev_major_l I Z hw hh
  obtain ⟨e, he, ew⟩ := hw.1.1
  let φ : UnarySchema 3 := {code := closedₛ (ev_bound_step_m (𝒞 := 𝒞) (.bound 3) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => g, fun _ => g⟩
  have sat i x y : φ.denote ((ρ.push i).push x) y ↔ Ev_bound_step_d I g x y := readₛ ev_bound_step_sat_l I ..
  obtain ⟨a, af, zero, step⟩ := ZFC.indexed_choice_l I Z φ ρ hw ew (by
    intro i x _ xw
    chaseₛ [hg] at x as ⟨b, bw, xb⟩
    obtain ⟨m, mw, xm, bm⟩ : ∃ m, M.mem m ω ∧ Ev_ord_le_d x m ∧ Ev_ord_le_d b m := by
      rcases o.compare_eq_l z.1 xw bw with e | lt | lt
      · exact ⟨b, bw, Or.inr e, Or.inr rfl⟩
      · exact ⟨b, bw, Or.inl lt, Or.inr rfl⟩
      · exact ⟨x, xw, Or.inr rfl, Or.inl lt⟩
    obtain ⟨y, hy, yw⟩ := hw.1.2 m mw
    have xy := xm.elim (fun h => (hy x).mpr (Or.inl h)) (fun e => e.symm ▸ hy.predecessor_mem)
    have by' := bm.elim (fun h => (hy b).mpr (Or.inl h)) (fun e => e.symm ▸ hy.predecessor_mem)
    exact ⟨y, yw, (sat i x y).mpr ⟨xy, fun c xc => hg.1.2 x b c xb xc ▸ by'⟩⟩)
  let η : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have lt a b : (RelationSchema.membership : BinarySchema 0).denote η a b ↔ M.mem a b := by
    simp only [RelationSchema.membership, schema_eval, Formula.satisfies_mem_iff]; rfl
  have increasing : Ev_incr_d I a := fun i j x y ij ix jy => (lt x y).mp
    (ZF.rel_chain_l I z RelationSchema.membership η hw af
      (fun a b c _ _ hc ab bc => (lt a c).mpr ((o.mem hc).transitive b ((lt b c).mp bc) a ((lt a b).mp ab)))
      (fun i j x y ij ix jy => (lt x y).mpr ((sat i x y).mp (step i j x y ij ix jy)).1) i j x y ij ix jy)
  refine ⟨a, af, increasing, fun t ht => ?_, fun i j x y ij ix jy k b kx kb => ?_⟩
  · have e' := z.1.eq_of_same_members t e (fun x => iff_of_false (ht x) (he x))
    balance [e'.symm]
  · chaseₛ [hg] at x as ⟨d, _, xd⟩
    have dy := ((sat i x y).mp (step i j x y ij ix jy)).2 d xd
    have bd : Ev_ord_le_d b d := by
      rcases kx with lt | rfl
      · chaseₛ [hg] at k as ⟨c, _, kc⟩
        have cd := inc k x c d lt kc xd
        exact Or.inl ((major k b c kb kc).elim
          (fun bc => (o.mem (hg.output_mem_of_pairMember xd)).transitive c cd b bc) (fun e => e.symm ▸ cd))
      · balance [major]
    exact bd.elim (fun bd => (o.mem (by chaseₛ)).transitive d dy b bd) (fun e => e.symm ▸ dy)

private set_predicate Ev_index_lower_d / ev_index_lower_m (a i) in M using I :=
  ⟪∀ x, Formula.satisfies_orderedPairMem_iff(i, x, a) → Ev_ord_le_d(i, x)⟫

theoremₛ ev_boundaries_cofinal_l (h : M.Models ZF) {ω h₀ a} (hw) (ha : Ev_bounds_d I ω h₀ a) :
    ∀ i x, M.PairMember I i x a → Ev_ord_le_d i x := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  have low : ∀ i, M.mem i ω → Ev_index_lower_d I a i := by
    refine_balance [hw.induction]
    · letₛ D := ⟪i ∈ ω | Ev_index_lower_d(a, i)⟫ using I
      exact ⟨D, hD⟩
    · intro z hz x zx
      balance [Or.inr, ha.1.1.2, ha.2.2.1]
    · intro i iw ih j ij y jy
      chaseₛ [ha.1] as jw : M.mem j ω
      chaseₛ [ha.1] at i as ⟨x, xw, ix⟩
      have xy := ha.2.1 i j x y ij.predecessor_mem ix jy
      have iy := (ih x ix).elim (fun h => (o.mem (by chaseₛ [ha.1])).transitive x xy i h)
        (fun e => e.symm ▸ xy)
      exact (o.compare_eq_l h.1 jw (by chaseₛ [ha.1])).elim Or.inr
        (fun e => e.elim Or.inl (fun yj => (((ij y).mp yj).elim
          (fun yi => KP.mem_irrefl_d K i ((o.mem iw).transitive y yi i iy))
          (fun eq => KP.mem_irrefl_d K i ((h.1.eq_of_same_members y i eq) ▸ iy))).elim))
  exact fun i x ix => low i (by chaseₛ [ha.1]) x ix

set_predicate Ev_block_at_d / ev_block_at_m (a x n) in M using I :=
  ⟪∃ m u v, Formula.satisfies_isSuccessor_iff(m, n) ∧ Formula.satisfies_orderedPairMem_iff(n, u, a) ∧
    Formula.satisfies_orderedPairMem_iff(m, v, a) ∧ Ev_ord_le_d(u, x) ∧ x ∈ v⟫

private set_predicate Ev_block_upper_d / ev_block_upper_m (a x j) in M using I :=
  ⟪∃ v, Formula.satisfies_orderedPairMem_iff(j, v, a) ∧ x ∈ v⟫

/-- 把每个自然数送到它所在区间的编号，纤维由下一边界有限界住。 -/
theoremₛ ev_block_index_l (h) .. (hw ha) :
    ∃ p, M.IsSetFunctionFromTo I p ω ω ∧ Fi_finite_to_one_d I ω p ∧
      ∀ x n, M.PairMember I x n p ↔ M.mem x ω ∧ Ev_block_at_d I a x n := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have before {n m x u v t} (nm : M.mem n m) (sn : M.SuccessorOf t n)
      (tv : M.PairMember I t v a) (mu : M.PairMember I m u a)
      (ux : Ev_ord_le_d u x) (xv : M.mem x v) : False := by
    have tu : Ev_ord_le_d v u := by
      rcases o.compare_eq_l h.1 (ha.1.input_mem_of_pairMember tv) (ha.1.input_mem_of_pairMember mu) with rfl | lt | lt
      · balance [Or.inr, ha.1.1.2]
      · balance [Or.inl, ha.2.1]
      · exact (((sn m).mp lt).elim (fun mn => KP.mem_irrefl_d K m
          ((o.mem (by chaseₛ [ha.1])).transitive n nm m mn))
          (fun eq => KP.mem_irrefl_d K n ((h.1.eq_of_same_members m n eq) ▸ nm))).elim
    chaseₛ [ha.1] as vw : M.mem v ω
    chaseₛ [ha.1] as uw : M.mem u ω
    have xu : M.mem x u := tu.elim (fun vu => (o.mem uw).transitive v vu x xv) (fun e => e ▸ xv)
    exact ux.elim (fun ux => KP.mem_irrefl_d K u ((o.mem uw).transitive x xu u ux)) (fun e => KP.mem_irrefl_d K u (e.symm ▸ xu))
  obtainₛ p, pf, pred := ⟪x ∈ ω ↦ n ∈ ω | Ev_block_at_d(a, x, n)⟫ using I
  case total =>
    intro x xw
    obtain ⟨s, xs, sw⟩ := hw.1.2 x xw
    chaseₛ [ha.1] at s as ⟨b, bw, sb⟩
    have xb := (ev_boundaries_cofinal_l I h hw ha s b sb).elim (fun lt => (o.mem bw).transitive s lt x xs.predecessor_mem)
      (fun e => e ▸ xs.predecessor_mem)
    let ψ : UnarySchema 2 := {code := closedₛ (ev_block_upper_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    have upper j : ψ.denote (ρ.push x) j ↔ Ev_block_upper_d I a x j := readₛ ev_block_upper_sat_l I ..
    obtain ⟨j, _, hj, least⟩ := ZF.ordinal_min_l h ψ (ρ.push x) (o.mem sw) ((upper s).mpr ⟨b, sb, xb⟩)
    obtain ⟨v, jv, xv⟩ := (upper j).mp hj
    chaseₛ [ha.1] as jw : M.mem j ω
    have jne : ∃ i, M.mem i j := Classical.byContradiction (fun he => by
      have jzero i : ¬ M.mem i j := fun hi => he ⟨i, hi⟩
      exact jzero x (ha.1.1.2 j v j jv (ha.2.2.1 j jzero) ▸ xv))
    obtain ⟨n, nw, nj⟩ := hw.exists_predecessor_of_mem_of_nonempty h jw jne
    chaseₛ [ha.1] at n as ⟨u, uw, nu⟩
    have ux : Ev_ord_le_d u x := (o.compare_eq_l h.1 uw xw).elim Or.inr (fun e => e.elim Or.inl (fun xu =>
      (least n nj.predecessor_mem ((upper n).mpr ⟨u, nu, xu⟩)).elim))
    balance via []
  case unique =>
    intro x _ n m h₁ h₂
    obtain ⟨s, a₀, a₁, ns, na, sa, ax, xa⟩ := h₁
    obtain ⟨t, b₀, b₁, mt, mb, tb, bx, xb⟩ := h₂
    exact (o.compare_eq_l h.1 (by chaseₛ [ha.1]) (by chaseₛ [ha.1])).elim id
      (fun e => (e.elim (fun nm => before nm ns sa mb bx xa) (fun mn => before mn mt tb na ax xb)).elim)
  case bound => exact fun x n _ hn => hn.elim fun _ ⟨_, _, _, na, _⟩ => ha.1.input_mem_of_pairMember na
  refine ⟨p, pf, fun n B hB => ?_, pred⟩
  classical
  by_cases ne : ∃ x, M.mem x B
  · obtainₛ x from ne
    obtain ⟨m, u, v, nm, nu, mv, _, _⟩ := ((pred x n).mp ((hB x).mp hx)).2
    refine ⟨v, by chaseₛ [ha.1] , ZF.exists_inclusionInjection h I (fun y hy => ?_)⟩
    obtain ⟨m', u', v', nm', nu', mv', _, yv⟩ := ((pred y n).mp ((hB y).mp hy)).2
    have eq := nm.eq h.1 nm'
    balance via [ha.1.1]
  · exact ZF.finite_empty_l I h hw (fun x hx => ne ⟨x, hx⟩)

end YesMetaZFC.SetTheory.Combinatorics
