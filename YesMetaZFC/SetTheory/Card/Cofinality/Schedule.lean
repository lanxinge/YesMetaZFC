import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 无限基数上的共尾重复列

对 κ×κ 编号并读取第一坐标。若某一行的编号有界，该行就把 κ
单射到一个更小的序数，与 κ 的基数性矛盾。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sched_left_d / sched_left_m (p a) in M using I :=
  ⟪∃ b, OrderedPairConvention.Interpretation.satisfies_code_iff(p, a, b)⟫

private set_predicate Sched_law_d / sched_law_m (α a b) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(b, α, a)⟫

theoremₛ ord_repeat_l (Z : M.Models ZF) {ω κ} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω κ) :
    ∃ F, M.IsSetFunctionFromTo I F κ κ ∧ ∀ α β, M.mem α κ → M.mem β κ →
      ∃ i, M.mem i κ ∧ M.mem β i ∧ M.PairMember I i α F := by
  let w := omega_cardinal_l I Z hw
  have lim := infiniteCardinal_isLimitOrdinal Z I hw w inf
  letₛ P := ⟪κ × κ⟫ using I with prod
  obtain_dep ⟨g, gi⟩ := cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨inf.1, Structure.Equinumerous.refl Z I κ⟩ prod (infiniteCardinal_selfMultiplication Z I hw w inf)
  obtain_dep ⟨o, hο⟩ := lim.2.1
  obtain_dep ⟨p, pair⟩ := I.total o o
  obtain_dep ⟨R, Rf, retract⟩ := injection_retract_l I Z gi (fun _ h => h) ((prod p).mpr ⟨o, hο, o, hο, pair⟩)
  letₛ (point via [prod, I.injective]) L := ⟪p ∈ P ↦ a ∈ κ | Sched_left_d(p, a)⟫ using I with Lf, left
  letₛ F := ⟪L ∘ R⟫ via Rf, Lf with Ff, comp
  refine ⟨F, Ff, fun α β hα hβ => ?_⟩
  letₛ H := ⟪a ∈ κ ↦ b ∈ P | Sched_law_d(α, a, b)⟫ using I with Hf, Hd
  case total => exact fun a _ => I.total α a
  case unique => exact fun a _ p q hp hq => I.unique hp hq
  case bound => exact fun a p ha hp => (prod p).mpr ⟨α, hα, a, ha, hp⟩
  have Hi : M.IsSetInjectionFromTo I H κ P := ⟨Hf, fun a b p ap bp =>
    (I.injective (((Hd a p).mp ap).2) (((Hd b p).mp bp).2)).2⟩
  letₛ J := ⟪g ∘ H⟫ via Hf, gi.1 with Jf, jrow
  have injective a b i (ai : M.PairMember I a i J) (bi : M.PairMember I b i J) : a = b := by
    obtain_dep ⟨_, p, hp, pi⟩ := (jrow a i).mp ai
    obtain_dep ⟨_, q, hq, qi⟩ := (jrow b i).mp bi
    obtain rfl := gi.2 p q i pi qi
    balance [Hi.2]
  have found : ∃ p i, M.PairMember I p i g ∧ (∃ a, I.Codes p α a) ∧ M.mem β i := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨b, bκ, bβ⟩ := lim.2.2 β hβ
    have sub : M.MemberSubset b κ := lim.1.transitive b bκ
    have into : M.IsSetFunctionFromTo I J κ b := ⟨Jf.1, Jf.2.1, fun a ha => by
      obtain_dep ⟨i, hi, ai⟩ := Jf.2.2 a ha
      obtain_dep ⟨_, p, hp, pi⟩ := (jrow a i).mp ai
      have nb : ¬ M.mem β i := fun h => no ⟨p, i, pi, ⟨a, ((Hd a p).mp hp).2⟩, h⟩
      rcases lim.1.compare_eq_l Z.1 hi hβ with eq | lt | gt
      · exact ⟨i, eq.symm ▸ bβ, ai⟩
      · exact ⟨i, (lim.1.mem bκ).transitive β bβ i lt, ai⟩
      · exact (nb gt).elim⟩
    exact (inf.1.2 b bκ (equinumerous_of_cardinalLessOrEqual Z I (exists_inclusionInjection Z I sub)
      ⟨J, into, injective⟩)).elim
  obtain_dep ⟨p, i, pi, ⟨a, code⟩, bi⟩ := found
  have hi := gi.1.output_mem_of_pairMember pi
  exact ⟨i, hi, bi, (comp i α).mpr
    ⟨hi, p, retract p i pi, (left p α).mpr ⟨gi.1.input_mem_of_pairMember pi, ⟨a, code⟩⟩⟩⟩

end YesMetaZFC.SetTheory.ZF
