import YesMetaZFC.SetTheory.Card.Cofinality.Normal
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! # 从无界子集抽出共尾度长的递增列 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 极限序数的后继位置仍组成一条以自身为长度的共尾列。 -/
theorem ordinal_successor_cofinal_l (Z : M.Models ZF) {α} (lim : M.IsLimitOrdinal α) :
    ∃ F, M.IsCofinalOrdinalSequence I F α α ∧
      ∀ i j, M.PairMember I i j F ↔ M.mem i α ∧ M.SuccessorOf j i := by
  let K := ZF.modelsKP Z
  let φ : BinarySchema 0 := {code := closedₛ Formula.isSuccessor .newest (.bound 1)}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => α⟩
  have sat i j : φ.denote ρ i j ↔ M.SuccessorOf j i := readₛ Formula.satisfies_isSuccessor_iff ..
  have sub {i j a} (ij : M.mem i j) (s : M.SuccessorOf a i)
      (jo : M.IsOrdinal j) : M.MemberSubset a j :=
    fun x hx => ((s x).mp hx).elim (jo.transitive i ij x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ij)
  obtain ⟨F, ff, fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := α) (target := α)
    (fun i _ => (KP.exists_successor K i).imp fun a s => (sat i a).mpr s)
    (fun i _ a b ha hb => Z.1.eq_of_same_members a b (fun x =>
      (((sat i a).mp ha) x).trans (((sat i b).mp hb) x).symm))
    (fun i a hi ha => by
      obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
      have s := (sat i a).mp ha
      exact ordinal_down_l K (KP.successor_isOrdinal K (lim.1.mem hi) s) lim.1
        (sub ij s (lim.1.mem hj)) hj)
  have read i a := (fr i a).trans (and_congr_right fun _ => sat i a)
  have ord : M.IsOrdinalValuedSequence I F α :=
    ⟨⟨lim.1, ff.1, ff.2.1⟩, fun _ _ _ edge => lim.1.mem (ff.output_mem_of_pairMember edge)⟩
  obtain ⟨R, rr⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  refine ⟨F, ⟨lim, ⟨ord, ?_⟩, ⟨lim.1, ord, R, rr, ?_⟩, fun _ _ _ e => ff.output_mem_of_pairMember e⟩, read⟩
  · intro i hi j hj ij a b ia jb
    have sa := ((read i a).mp ia).2
    have sb := ((read j b).mp jb).2
    balance [ordinal_down_l, KP.successor_isOrdinal, lim.1.mem, sub, sb.predecessor_mem]
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ar, xa⟩ => ?_⟩
    · obtain ⟨a, _, xa⟩ := ff.2.2 x hx
      exact ⟨a, (rr a).mpr ⟨x, xa⟩, ((read x a).mp xa).2.predecessor_mem⟩
    · obtain ⟨i, ia⟩ := (rr a).mp ar
      balance [lim.1.transitive, ff.output_mem_of_pairMember]

/-- 在无界子集上使用连续共尾列的后继位置，得到值全在该子集中的严格递增列。 -/
theorem cofinal_subset_sequence_l (Z : M.Models ZF) {κ α S}
    (cf : M.IsCofinality I κ α) (cof : M.IsCofinalSubset S α) :
    ∃ G, M.IsCofinalOrdinalSequence I G κ α ∧ ∀ i x, M.PairMember I i x G → M.mem x S := by
  obtain ⟨f, ff, _, points⟩ := cf_normal_cofinal_l I Z cf cof.2.1 (fun x hx => (cof.2.2 x).mp hx)
  obtain ⟨s, ss, sr⟩ := ordinal_successor_cofinal_l I Z (ff.length_isLimitOrdinal Z)
  obtain ⟨G, gg, read⟩ := ZF.exists_compositionFunction Z I ss.isSetFunctionFromTo ff.isSetFunctionFromTo
  refine ⟨G, ff.isCofinal_composition_l Z I ss gg read, ?_⟩
  intro i x ix
  obtain ⟨_, j, ij, jx⟩ := (read i x).mp ix
  have sj := ((sr i j).mp ij).2
  apply points j x jx
  intro lim
  obtain ⟨k, kj, ik⟩ := lim.2.2 i sj.predecessor_mem
  exact ((sj k).mp kj).elim (fun ki => KP.mem_irrefl_d (ZF.modelsKP Z) i
    ((lim.1.mem sj.predecessor_mem).transitive k ki i ik))
    (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members k i e ▸ ik))

end YesMetaZFC.SetTheory.ZF
