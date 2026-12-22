import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.FinitarySmall
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! # 递增链极限处的内部覆盖

并壳的每个可数子集均被某个属于壳的旧阶段包含。这里只要求该阶段
本身是并壳的子集，不要求它可数，也不要求可数子集本身属于壳。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω μ θ X A B T D K R i P H L F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

def Fc_internal_d (ω H : M.Domain) : Prop :=
  ∀ A, M.MemberSubset A H → M.CardinalLessOrEqual I A ω →
    ∃ B, M.mem B H ∧ M.MemberSubset A B ∧ M.MemberSubset B H

variable (hw : M.IsOmega ω) (lt : M.IsLimitOrdinal θ) (unc : ¬ M.IsCofinality I ω θ)
    (seq : M.IsSequenceOfLength I R θ) (seen : ∀ x, M.mem x H ↔ Fc_seen_d I R x)
include Z hw lt unc seq seen

theoremₛ fc_countable_prefix_l (ah : M.MemberSubset A H) (size : M.CardinalLessOrEqual I A ω) :
    ∃ i, M.mem i θ ∧ ∀ x, M.mem x A → ∃ j, M.mem j i ∧ Fc_enter_d I R x j := by
  let φ : BinarySchema 1 := {code := closedₛ (fc_enter_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  have sat x i : φ.denote ρ x i ↔ Fc_enter_d I R x i := readₛ fc_enter_sat_l I ..
  obtain_dep ⟨g,fg,sel⟩ := Ideal.zf_least_in_ordinal_l Z φ ρ (X := A) lt.1 (by
    intro x xa
    obtain_dep ⟨i,B,ib,xb⟩ := (seen x).mp (ah x xa)
    exact ⟨i,(seq.2.2 i).mpr ⟨B,ib⟩,(sat x i).mpr ⟨B,ib,xb⟩⟩)
  obtain_dep ⟨f,fn,read⟩ := Ideal.fn0_to_interp_l I Z fg
  obtainₛ P,ran := ⟪ranₛ(f)⟫ via fn
  have pw := ZF.range_size_l I Z (hw.isOrdinal k) size fn ran
  have sub : M.MemberSubset P θ := fun x h => ((ran x).mp h).elim fun _ a => fn.output_mem_of_pairMember a
  have bd := (Structure.bounded_or_cofinalSubset Z lt sub).resolve_right
    (fun co => unc ((ZF.cf_omega_countable_l I Z hw).mpr ⟨P,co,pw⟩))
  obtain_dep ⟨a,at',low⟩ := bd.exists_bound
  obtain_dep ⟨i,it,ai⟩ := lt.2.2 a at'
  refine ⟨i,it,fun x xa => ?_⟩
  obtain_dep ⟨j,_,xj⟩ := fn.2.2 x xa
  exact ⟨j,(low _ ((ran j).mpr ⟨x,xj⟩)).elim (fun e => e.symm ▸ ai)
    ((lt.1.mem it).transitive a ai _),(sat x j).mp (sel x j ((read x j).mp xj)).2.2⟩

theoremₛ fc_internal_limit_l
    (inc : ∀ ⦃i j B D⦄, M.mem i j → M.PairMember I i B R → M.PairMember I j D R → M.MemberSubset B D)
    (inside : ∀ ⦃i B⦄, M.PairMember I i B R → M.mem B H) : Fc_internal_d I ω H := by
  intro A ah size
  obtain_dep ⟨i,it,bound⟩ := fc_countable_prefix_l I Z hw lt unc seq seen ah size
  obtain_dep ⟨B,ib⟩ := (seq.2.2 i).mp it
  refine ⟨B,inside ib,?_,fun y yb => (seen y).mpr ⟨i,B,ib,yb⟩⟩
  intro x xa
  balance [inc] via [bound]

end YesMetaZFC.SetTheory
