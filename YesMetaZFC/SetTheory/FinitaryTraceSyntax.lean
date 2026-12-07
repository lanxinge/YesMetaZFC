import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 带固定种子的最小闭包与交集见证

固定参数集合 A 与变化的种子 Y 一起生成最小有限元闭包 N。交集见证记录
Y=N∩X 及 N 的内部可数性，后续 club 闭性使用最小性同步提升整条内部链。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fc_seed_d / fc_seed_m (ω H T K A Y N) in M using I :=
  ⟪A ⊆ N ∧ Y ⊆ N ∧ N ⊆ H ∧ Fc_closed_d(ω, T, K, N) ∧ ∀ B, A ⊆ B → Y ⊆ B → Fc_closed_d(ω, T, K, B) → N ⊆ B⟫

theorem fc_seed_mono_l {ω H T K A Y Z N L} (hN : Fc_seed_d I ω H T K A Y N)
    (hL : Fc_seed_d I ω H T K A Z L) (hYZ : M.MemberSubset Y Z) : M.MemberSubset N L :=
  hN.2.2.2.2 L hL.1 (fun x hx => hL.2.1 x (hYZ x hx)) hL.2.2.2.1

theorem fc_seed_unique_l (hE : Extensional M) {ω H T K A Y N L}
    (hN : Fc_seed_d I ω H T K A Y N) (hL : Fc_seed_d I ω H T K A Y L) : N = L :=
  hE.eq_of_same_members N L (fun x => ⟨fc_seed_mono_l I hN hL (fun _ h => h) x,
    fc_seed_mono_l I hL hN (fun _ h => h) x⟩)

theorem ZF.fc_seed_exists_l (hZF : M.Models ZF) {ω H T D K A Y} (hω : M.IsOmega ω)
    (hK : M.IsSetFunctionFromTo I K D H) (hA : M.MemberSubset A H) (hY : M.MemberSubset Y H) :
    ∃ N, Fc_seed_d I ω H T K A Y N := by
  obtain ⟨B, hB⟩ := KP.exists_unionOfTwo (modelsKP hZF) A Y
  obtain_dep ⟨_, _, N, _, _, _, _, _, hn⟩ := fc_hull_chain_l I hZF hω hK
    (fun x hx => ((hB x).mp hx).elim (hA x) (hY x))
  exact_pack ⟨N, (fun x hx => hn.1 x ((hB x).mpr (Or.inl hx))),
    (fun x hx => hn.1 x ((hB x).mpr (Or.inr hx))), hn.2.1, hn.2.2.1,
    fun C hAC hYC hc => hn.2.2.2 C (fun x hx => ((hB x).mp hx).elim (hAC x) (hYC x)) hc⟩

set_predicate Fc_trace_d / fc_trace_m (ω H T K A X Y N) in M using I :=
  ⟪Fc_seed_d(ω, H, T, K, A, Y, N) ∧ Formula.satisfies_cardinalLessOrEqual_iff(N, ω) ∧ ∀ x, x ∈ Y ↔ x ∈ N ∧ x ∈ X⟫

end YesMetaZFC.SetTheory
