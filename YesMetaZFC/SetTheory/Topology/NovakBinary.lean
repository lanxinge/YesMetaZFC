import YesMetaZFC.SetTheory.Topology.NovakBinaryStep
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 同一无限种子上的内部二叉矩阵 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Nv_binary_row_d / nv_binary_row_m (ω X D T n p) in M using I :=
  ⟪∃ i f A S, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, f) ∧
    Formula.satisfies_orderedPairMem_iff(i, A, T) ∧ Formula.satisfies_isFunctionSpace_iff(S, n, D) ∧
    Formula.satisfies_isInjectionFromTo_iff(f, S, A) ∧
    ∀ s B, Formula.satisfies_orderedPairMem_iff(s, B, f) → ¬ Fe_orth_d(ω, X, B)⟫

set_predicate Nv_binary_refines_d / nv_binary_refines_m (ω n p q) in M using I :=
  ⟪∃ i f j g, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, f) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, j, g) ∧ i ∈ j ∧
    ∀ s B t C, Formula.satisfies_orderedPairMem_iff(s, B, f) → Formula.satisfies_orderedPairMem_iff(t, C, g) →
      Formula.satisfies_isRestriction_iff(s, t, n) → Fe_subset_d(ω, C, B)⟫

structure Nv_binary_d (ω X D T H : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength I H ω
  row : ∀ n p, M.PairMember I n p H → Nv_binary_row_d I ω X D T n p
  refines : ∀ n m p q, M.mem n m → M.PairMember I n p H → M.PairMember I m q H →
    Nv_binary_refines_d I ω n p q

private set_predicate Nv_binary_next_d / nv_binary_next_m (ω X D T H p) in M using I :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n, H) ∧ Nv_binary_row_d(ω, X, D, T, n, p) ∧
    ∀ k q, Formula.satisfies_orderedPairMem_iff(k, q, H) → Nv_binary_refines_d(ω, k, q, p)⟫

/-- 在内部 ω 上迭代二叉分叉。每一层同时记录对于整个前缀的细化关系。 -/
theorem nv_binary_l (Z : M.Models ZFC) {ω κ T X D z o}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (mat : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X)
    (zo : z ≠ o) (letters : ∀ x, M.mem x D ↔ x = z ∨ x = o)
    (dw : M.CardinalLessOrEqual I D ω) : ∃ H, Nv_binary_d I ω X D T H := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  let φ : BinarySchema 4 := {code := closedₛ (nv_binary_next_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push X |>.push D |>.push T
  have sat H p : φ.denote ρ H p ↔ Nv_binary_next_d I ω X D T H p := readₛ nv_binary_next_sat_l I h.1 ..
  have read {H n k p} (hr : M.IsRecursiveSequence I (φ.denote ρ) H n) (kp : M.PairMember I k p H) :
      Nv_binary_row_d I ω X D T k p ∧
        ∀ l q, M.mem l k → M.PairMember I l q H → Nv_binary_refines_d I ω l q p := by
    have kn := (hr.1.2.2 k).mpr ⟨p, kp⟩
    obtain ⟨R, rr, next⟩ := hr.2 k kn p kp
    obtain ⟨l, ld, row, refines⟩ := (sat R p).mp next
    have eq := ld.eq h.1 (rr.isDomainOf hr.1.2.2 (hr.1.1.transitive k kn))
    exact ⟨eq ▸ row, fun l q lk lq => refines l q ((rr.2 l q).mpr ⟨lk, lq⟩)⟩
  obtain ⟨E, es, ew⟩ := ZF.fseq_countable_space_l I h hw dw
  obtain ⟨H, hr⟩ := ZFC.transfinite_dependent_choice_l I Z hw wo φ ρ (by
    intro n R nw hist
    obtain ⟨S, ss⟩ := ZF.exists_functionSpace h I n D
    rcases Internal.omega_cases_l K hw nw with empty | ⟨m, mw, nm⟩
    · have nk := reg.isCardinal.1.transitive ω wk n nw
      obtain ⟨A, na⟩ := (mat.sequence.2.2 n).mp nk
      obtain ⟨B, ba, xb⟩ := (mat.level n A na).2 X xi
      obtain ⟨f, ff, value⟩ := ZF.exists_constantFunction h I (source := S) ba
      have inj : M.IsSetInjectionFromTo I f S A := ⟨ff, fun s t C sc tc =>
        (((ss s).mp (ff.input_mem_of_pairMember sc)).1.1.eq_of_pairMember_iff h.1
          ((ss t).mp (ff.input_mem_of_pairMember tc)).1.1 (fun i b =>
            iff_of_false (fun e => empty i (((ss s).mp (ff.input_mem_of_pairMember sc)).input_mem_of_pairMember e))
              (fun e => empty i (((ss t).mp (ff.input_mem_of_pairMember tc)).input_mem_of_pairMember e))))⟩
      obtain ⟨p, pp⟩ := I.total n f
      refine ⟨p, (sat R p).mpr ⟨n, hist.1.2.2, ⟨n, f, A, S, pp, na, ss, inj, ?_⟩, ?_⟩⟩
      · intro s C sc
        exact (ff.1.2 s B C ((value s B).mpr ⟨ff.input_mem_of_pairMember sc, rfl⟩) sc) ▸ xb
      · exact fun k q kq => (empty k ((hist.1.2.2 k).mpr ⟨q, kq⟩)).elim
    · obtain ⟨p, mp⟩ := (hist.1.2.2 m).mp nm.predecessor_mem
      obtain ⟨i, f, A, P, pp, ia, ps, ff, hits⟩ := (read hist mp).1
      have pw : M.CardinalLessOrEqual I P ω := by
        obtain ⟨g, gg⟩ := ZF.exists_inclusionInjection h I (fun s sp => (es s).mpr ⟨m, mw, (ps s).mp sp⟩)
        obtain ⟨a, aa⟩ := ew
        balance [ZF.exists_compositionInjection]
      obtain ⟨j, L, g, ij, jl, gg, hit, sub⟩ := nv_binary_step_l I Z hw reg wk mat xi ia pw nm zo letters ps ss ff hits
      obtain ⟨q, qq⟩ := I.total j g
      refine ⟨q, (sat R q).mpr ⟨n, hist.1.2.2, ⟨j, g, L, S, qq, jl, ss, gg, hit⟩, ?_⟩⟩
      intro k r kr
      rcases (nm k).mp ((hist.1.2.2 k).mpr ⟨r, kr⟩) with km | ke
      · obtain ⟨a, f', b, g', ra, pb, ab, lower⟩ := (read hist mp).2 k r km kr
        obtain ⟨eq, eq'⟩ := I.injective pp pb
        subst b
        subst g'
        refine ⟨a, f', j, g, ra, qq, (mat.sequence.1.mem ((mat.sequence.2.2 j).mpr ⟨L, jl⟩)).transitive i ij a ab, ?_⟩
        intro s B t C sb tc st
        obtain ⟨u, ut⟩ := ZF.exists_restriction h I t m
        have uf := ut.isSetFunctionFromTo ((ss t).mp (gg.1.input_mem_of_pairMember tc))
          (fun x hx => (nm x).mpr (Or.inl hx))
        obtain ⟨U, _, uu⟩ := ff.1.2.2 u ((ps u).mpr uf)
        exact fe_subset_trans_l I h hw (sub u U t C uu tc ut)
          (lower s B u U sb uu (ut.trans st ((wo.mem mw).transitive k km)))
      · have eq := h.1.eq_of_same_members k m ke
        subst k
        have eq := hist.1.2.1.2 m r p kr mp
        subst r
        exact ⟨i, f, j, g, pp, qq, ij, sub⟩)
  exact ⟨H, hr.1, fun _ _ np => (read hr np).1, fun n _ p _ nm np mq => (read hr mq).2 n p nm np⟩

end YesMetaZFC.SetTheory.Topology
