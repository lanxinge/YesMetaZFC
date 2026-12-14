import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部有限元运算族的闭包公式

运算族是实际图 K，输入为 (规则编号,有限参数列)。闭包条件量化地模型的全部
有限参数列；不把运算族或闭包解释为宿主函数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fc_value_d / fc_value_m (ω T K A x) in M using I :=
  ⟪∃ n s t p, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, A) ∧ t ∈ T ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, t, s) ∧
    Formula.satisfies_orderedPairMem_iff(p, x, K)⟫

set_predicate Fc_closed_d / fc_closed_m (ω T K N) in M using I :=
  ⟪∀ x, Fc_value_d(ω, T, K, N, x) → x ∈ N⟫

set_predicate Fc_step_d / fc_step_m (ω T K A B) in M using I :=
  ⟪∀ x, x ∈ B ↔ x ∈ A ∨ Fc_value_d(ω, T, K, A, x)⟫

set_predicate Fc_hull_d / fc_hull_m (ω X T K A N) in M using I :=
  ⟪A ⊆ N ∧ N ⊆ X ∧ Fc_closed_d(ω, T, K, N) ∧ ∀ B, A ⊆ B → Fc_closed_d(ω, T, K, B) → N ⊆ B⟫

theoremₛ fc_value_mono_l {ω T K A B x} (h : M.MemberSubset A B) (hx : Fc_value_d I ω T K A x) :
    Fc_value_d I ω T K B x := by
  obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, hx⟩ := hx
  exact_pack ⟨n, s, t, p, hn, hs.mono_target_l I h, ht, hp, hx⟩

theoremₛ fc_hull_unique_l (hE : Extensional M) {ω X T K A N L}
    (hN : Fc_hull_d I ω X T K A N) (hL : Fc_hull_d I ω X T K A L) : N = L :=
  hE.eq_of_same_members N L (fun x => ⟨hN.2.2.2 L hL.1 hL.2.2.1 x, hL.2.2.2 N hN.1 hN.2.2.1 x⟩)

end YesMetaZFC.SetTheory
