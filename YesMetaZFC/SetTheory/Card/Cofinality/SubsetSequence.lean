import YesMetaZFC.SetTheory.Card.Cofinality.Normal
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.Tactic.Witness.Let

/-! # 从无界子集抽出共尾度长的递增列 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 极限序数的后继位置仍组成一条以自身为长度的共尾列。 -/
theoremₛ ordinal_successor_cofinal_l (Z : M.Models ZF) {α} (lim : M.IsLimitOrdinal α) :
    ∃ F, M.IsCofinalOrdinalSequence I F α α ∧
      ∀ i j, M.PairMember I i j F ↔ M.mem i α ∧ M.SuccessorOf j i := by
  let K := ZF.modelsKP Z
  have sub {i j a} (ij : M.mem i j) (s : M.SuccessorOf a i)
      (jo : M.IsOrdinal j) : M.MemberSubset a j :=
    fun x hx => ((s x).mp hx).elim (jo.transitive i ij x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ij)
  letₛ (via [KP.exists_successor K]) F :=
    ⟪i ∈ α ↦ j ∈ α | Formula.satisfies_isSuccessor_iff(j, i)⟫ using I with ff, read
  case unique =>
    exact fun i _ a b ha hb => Z.1.eq_of_same_members a b (fun x =>
      (ha x).trans (hb x).symm)
  case bound =>
    intro i a hi ha
    obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i hi
    exact ordinal_down_l K (KP.successor_isOrdinal K (lim.1.mem hi) ha) lim.1
      (sub ij ha (lim.1.mem hj)) hj
  have ord : M.IsOrdinalValuedSequence I F α :=
    ⟨⟨lim.1, ff.1, ff.2.1⟩, fun _ _ _ edge => lim.1.mem (ff.output_mem_of_pairMember edge)⟩
  letₛ R := ⟪ranₛ(F)⟫ with rr
  refine ⟨F, ⟨lim, ⟨ord, ?_⟩, ⟨lim.1, ord, R, rr, ?_⟩, fun _ _ _ e => ff.output_mem_of_pairMember e⟩, read⟩
  · intro i hi j hj ij a b ia jb
    have sa := ((read i a).mp ia).2
    have sb := ((read j b).mp jb).2
    balance [ordinal_down_l, KP.successor_isOrdinal, lim.1.mem, sub, sb.predecessor_mem]
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ar, xa⟩ => ?_⟩
    · obtain_dep ⟨a, _, xa⟩ := ff.2.2 x hx
      exact ⟨a, (rr a).mpr ⟨x, xa⟩, ((read x a).mp xa).2.predecessor_mem⟩
    · balance [lim.1.transitive, ff.output_mem_of_pairMember] via [(rr a).mp ar]

/-- 在无界子集上使用连续共尾列的后继位置，得到值全在该子集中的严格递增列。 -/
theoremₛ cofinal_subset_sequence_l (Z) {κ α S}
    (cf : M.IsCofinality I κ α) (cof : M.IsCofinalSubset S α) :
    ∃ G, M.IsCofinalOrdinalSequence I G κ α ∧ ∀ i x, M.PairMember I i x G → M.mem x S := by
  obtain_dep ⟨f, ff, _, points⟩ := cf_normal_cofinal_l I Z cf cof.2.1 (fun x hx => (cof.2.2 x).mp hx)
  obtain_dep ⟨s, ss, sr⟩ := ordinal_successor_cofinal_l I Z (ff.length_isLimitOrdinal Z)
  letₛ G := ⟪f ∘ s⟫ via ss.isSetFunctionFromTo, ff.isSetFunctionFromTo with gg, read
  refine ⟨G, by balance [ff.isCofinal_composition_l], ?_⟩
  intro i x ix
  obtain_dep ⟨_, j, ij, jx⟩ := (read i x).mp ix
  have sj := ((sr i j).mp ij).2
  apply points j x jx
  intro lim
  obtain_dep ⟨k, kj, ik⟩ := lim.2.2 i sj.predecessor_mem
  exact ((sj k).mp kj).elim (fun ki => KP.mem_irrefl_d (ZF.modelsKP Z) i
    ((lim.1.mem sj.predecessor_mem).transitive k ki i ik))
    (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members k i e ▸ ik))

end YesMetaZFC.SetTheory.ZF
