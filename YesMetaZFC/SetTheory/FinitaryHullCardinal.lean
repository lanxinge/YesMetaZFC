import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 内部有限元闭包的大小

自然数递归的每一行都由同一个无限基数控制。取实际行值的可数并得到最小壳的界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ZFC.fc_hull_bound_l (Z : M.Models ZFC) {ω κ X T D K A H : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (fn : M.IsSetFunctionFromTo I K D X) (tκ : M.CardinalLessOrEqual I T κ)
    (aκ : M.CardinalLessOrEqual I A κ) (h : Fc_hull_d I ω X T K A H) :
    M.CardinalLessOrEqual I H κ := by
  let z := ZFC.models_zf_l Z
  obtain_dep ⟨_, Q, N, _, fQ, zero, step, un, hull⟩ :=
    ZF.fc_hull_chain_l I z hw fn (fun x hx => h.2.1 x (h.1 x hx))
  have eq := fc_hull_unique_l I z.1 hull h
  subst N
  let ρ : Env M 2 := (⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push κ
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
    (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 2))) }
  have sat i : φ.denote ρ i ↔ ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B κ := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_cardinalLessOrEqual_iff I z.1]
    rfl
  have bound : ∀ i, M.mem i ω → ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B κ := by
    apply hw.induction (fun i => ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B κ)
    · obtain_dep ⟨U, hU⟩ := ZF.separation_exists_d z φ ρ ω
      exact ⟨U, fun i => (hU i).trans (and_congr_right fun _ => sat i)⟩
    · exact fun e he B hB => fQ.1.2 e A B (zero e he) hB ▸ aκ
    · intro i hi ih j ij E je
      obtain_dep ⟨B, _, ib⟩ := fQ.2.2 i hi
      balance [ZF.fc_step_partial_bound_l, ih, step]
  obtain_dep ⟨Y, hY⟩ := ZF.exists_range_of_setFunction z I fQ.1 fQ.2.1
  have fY : M.IsSetFunctionFromTo I Q ω Y := ⟨fQ.1, fQ.2.1, fun i hi => by
    obtain_dep ⟨B, _, ib⟩ := fQ.2.2 i hi
    exact ⟨B, (hY B).mpr ⟨i, ib⟩, ib⟩⟩
  exact ZFC.cc_union_bound_l I Z hw inf fY un fun B hB => by
    obtain_dep ⟨i, ib⟩ := (hY B).mp hB
    balance [bound, fQ.input_mem_of_pairMember]

end YesMetaZFC.SetTheory
