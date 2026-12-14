import YesMetaZFC.SetTheory.Topology.NovakBranchStep
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 将同一层的分叉同步到一个更晚层 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Nv_child_d / nv_child_m (ω X B C) in M using I :=
  ⟪Fe_subset_d(ω, C, B) ∧ ¬ Fe_orth_d(ω, X, C)⟫

private set_predicate Nv_split_at_d / nv_split_at_m (ω X T i f s j) in M using I :=
  ⟪i ∈ j ∧ ∃ L B C D, Formula.satisfies_orderedPairMem_iff(j, L, T) ∧
    Formula.satisfies_orderedPairMem_iff(s, B, f) ∧ C ∈ L ∧ D ∈ L ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(C, D) ∧
    Nv_child_d(ω, X, B, C) ∧ Nv_child_d(ω, X, B, D)⟫

/-- 可数多个节点可在同一更晚层各取两个与种子相容的后继。 -/
theoremₛ nv_split_level_l (Z : M.Models ZFC) {ω κ T X i A S f}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (m : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X)
    (ia : M.PairMember I i A T) (sw : M.CardinalLessOrEqual I S ω)
    (ff : M.IsSetFunctionFromTo I f S A) (hits : ∀ s B, M.PairMember I s B f → ¬ Fe_orth_d I ω X B) :
    ∃ j L, M.mem i j ∧ M.PairMember I j L T ∧
      ∀ s B, M.PairMember I s B f → ∃ C D, M.mem C L ∧ M.mem D L ∧
        C ≠ D ∧ Nv_child_d I ω X B C ∧ Nv_child_d I ω X B D := by
  let h := ZFC.models_zf_l Z
  let ko := m.sequence.1
  let φ : BinarySchema 5 := {code := closedₛ (nv_split_at_m (𝒞 := 𝒞)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push X |>.push T |>.push i |>.push f
  have sat s j : φ.denote ρ s j ↔ Nv_split_at_d I ω X T i f s j := readₛ nv_split_at_sat_l I h.1 ..
  obtain ⟨g, gf, gg⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := S) (Y := κ) (fun s ss => by
    obtain ⟨B, ba, sb⟩ := ff.2.2 s ss
    obtain ⟨j, L, C, D, ij, jl, cl, dl, ne, cb, db, xc, xd⟩ :=
      nv_seed_split_l I h hw m xi ia ba (hits s B sb)
    exact ⟨j, (m.sequence.2.2 j).mpr ⟨L, jl⟩, (sat s j).mpr
      ⟨ij, L, B, C, D, jl, sb, cl, dl, ne, ⟨cb, xc⟩, ⟨db, xd⟩⟩⟩)
  obtain ⟨j, jk, gj⟩ := ZF.ord_range_bound_l I h reg wk sw gf
  have ik := (m.sequence.2.2 i).mpr ⟨A, ia⟩
  obtain ⟨k, kk, ik', jk'⟩ : ∃ k, M.mem k κ ∧ M.mem i k ∧ M.mem j k := by
    rcases ko.compare_eq_l h.1 ik jk with eq | ij | ji
    · obtain ⟨k, kk, jk'⟩ := reg.isLimitOrdinal.2.2 j jk
      exact ⟨k, kk, eq.symm ▸ jk', jk'⟩
    · obtain ⟨k, kk, jk'⟩ := reg.isLimitOrdinal.2.2 j jk
      exact ⟨k, kk, (ko.mem kk).transitive j jk' i ij, jk'⟩
    · obtain ⟨k, kk, ik'⟩ := reg.isLimitOrdinal.2.2 i ik
      exact ⟨k, kk, ik', (ko.mem kk).transitive i ik' j ji⟩
  obtain ⟨L, kl⟩ := (m.sequence.2.2 k).mp kk
  refine ⟨k, L, ik', kl, fun s B sb => ?_⟩
  obtain ⟨a, aj, sa⟩ := gj.2.2 s (ff.input_mem_of_pairMember sb)
  obtain ⟨_, A', B', C, D, aa, sb', ca, da, ne, c, d⟩ := (sat s a).mp (gg s a sa)
  have ab := ff.1.2 s B' B sb' sb
  have ak := (ko.mem kk).transitive j jk' a aj
  obtain ⟨E, el, ec, xe⟩ := nv_hit_refine_l I h hw m xi ak aa kl ca c.2
  obtain ⟨F, fl, fd, xf⟩ := nv_hit_refine_l I h hw m xi ak aa kl da d.2
  refine ⟨E, F, el, fl, ?_, ⟨fe_subset_trans_l I h hw ec (ab ▸ c.1), xe⟩,
    ⟨fe_subset_trans_l I h hw fd (ab ▸ d.1), xf⟩⟩
  intro eq
  subst F
  exact ne (nv_hit_unique_l I h hw (m.level a A' aa).1 ca da ec
    (nv_almost_hit_l I h hw ((m.level k L kl).1.1 E el) fd))

end YesMetaZFC.SetTheory.Topology
