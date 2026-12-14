import YesMetaZFC.SetTheory.FinitaryClub
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 以有限参数末项索引的运算切片

将阶段编号作为参数列的最后一项；一个共同有限元运算的闭集，自动对属于
该闭集的每个阶段切片闭合。切片是实际集合函数图，构造只需要 ZF。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fc_slice_d / fc_slice_m (ω G i k x) in M using I :=
  ⟪∃ l f F k', OrderedPairConvention.Interpretation.satisfies_code_iff(k, l, f) ∧
    fseq_end_sat_l(ω, F, f, i) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(k', l, F) ∧
    Formula.satisfies_orderedPairMem_iff(k', x, G)⟫

/-- 共同运算 G 在阶段 i 上的实际切片，同时保持所有含 i 的闭集。 -/
theoremₛ ZF.fc_slice_l (hZF : M.Models ZF) {ω X S T D G i} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hG : M.IsSetFunctionFromTo I G D X) (hi : M.mem i X) : ∃ K,
    M.IsSetFunctionFromTo I K D X ∧
    (∀ k x, M.PairMember I k x K ↔ M.mem k D ∧ Fc_slice_d I ω G i k x) ∧
    ∀ N, M.mem i N → Fc_closed_d I ω T G N → Fc_closed_d I ω T K N := by
  obtainₛ K, hK, edge := ⟪k ∈ D ↦ x ∈ X | Fc_slice_d(ω, G, i, k, x)⟫ using I
  case total =>
    intro k hk
    obtain_dep ⟨l, hl, f, hf, hlf⟩ := (hD k).mp hk
    obtain_dep ⟨n, hn, hf⟩ := (hS f).mp hf
    obtain_dep ⟨m, F, hm, hF, hEnd⟩ := ZF.fseq_end_exists_l I hZF hω hn hf hi
    obtain ⟨k', hk'⟩ := I.total l F
    obtain_dep ⟨x, _, hx⟩ := hG.2.2 k' ((hD k').mpr ⟨l, hl, F, (hS F).mpr ⟨m, hm, hF⟩, hk'⟩)
    exact ⟨x, ⟨l, f, F, k', hlf, hEnd, hk', hx⟩⟩
  case unique =>
    intro k _ x y hx hy
    obtain_dep ⟨l, f, F, k', hk, hF, hk', hx⟩ := hx
    obtain_dep ⟨l', f', F', k'', hk'', hF', hpair, hy⟩ := hy
    obtain ⟨rfl, rfl⟩ := I.injective hk hk''
    have hFF := fseq_end_rebuild_l I hZF.1 hF hF'
    subst F'
    have hkk := I.unique hk' hpair
    subst k''
    balance [hG.1.2]
  case bound =>
    intro k x _ hx
    obtain_dep ⟨_, _, _, k', _, _, _, hx⟩ := hx
    exact hG.output_mem_of_pairMember hx
  refine ⟨K, hK, edge, fun N hiN hN x hx => ?_⟩
  obtain_dep ⟨n, f, l, k, hn, hf, hl, hk, hx⟩ := hx
  obtain_dep ⟨l', f', F, k', hk', hEnd, hpair, hx⟩ := ((edge k x).mp hx).2
  obtain ⟨rfl, rfl⟩ := I.injective hk hk'
  obtain_dep ⟨m, F', hm, hF', hEnd'⟩ := ZF.fseq_end_exists_l I hZF hω hn hf hiN
  have hFF := fseq_end_rebuild_l I hZF.1 hEnd hEnd'
  subst F'
  exact hN x ⟨m, F, l, k', hm, hF', hl, hpair, hx⟩

end YesMetaZFC.SetTheory
