import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.Tactic.Witness.Standard

/-! # 内部有限测度约束的共同细化

对模型自身的有限长度作原公式归纳；只用滤子基的二元细化，不要求可数完备。
-/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mt_d / mt_m (n U F C) in M :=
  ⟪C ∈ U ∧ ∀ i B, i ∈ n → rd_entry_sat_l(i, B, F) → C ⊆ B⟫

theoremₛ finite_meet_l (hZF : M.Models ZF) {ω D U} (hω : M.IsOmega ω) (hU : Base_d D U) :
    ∀ n, M.mem n ω → ∀ F, Fn0_d n U F → ∃ C, Mt_d n U F C := by
  apply hω.induction (fun n => ∀ F, Fn0_d n U F → ∃ C, Mt_d n U F C)
  · obtainₛ A, hA := ⟪n ∈ ω | ∀ F, Fn0_d(n, U, F) → ∃ C, Mt_d(n, U, F, C)⟫
    exact ⟨A, hA⟩
  · intro z hz F _
    exact ⟨D, hU.top, fun i _ hi _ => (hz i hi).elim⟩
  · intro n _ ih s hs F hf
    let I := kp_pair_l (ZF.modelsKP hZF)
    obtainₛ G, hg := ⟪F ↾ n⟫ using I
    have gn := hg.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP hZF) hf)
      (fun i hi => (hs i).mpr (Or.inl hi))
    obtain_dep ⟨C, hCU, hC⟩ := ih G (fn0_of_function_l (ZF.modelsKP hZF) gn)
    obtain_dep ⟨B, hBU, hnB⟩ := hf.2.1 n hs.predecessor_mem
    obtain_dep ⟨E, hEU, hEC, hEB⟩ := hU.meet C B hCU hBU
    refine ⟨E, hEU, fun i A hi hiA x hx => ?_⟩
    rcases (hs i).mp hi with hin | hin
    · exact hC i A hin ((hg.2 i A).mpr ⟨hin, hiA⟩) x (hEC x hx)
    · have e := hZF.1.eq_of_same_members i n hin
      have e' := (fn0_function_l (ZF.modelsKP hZF) hf).1.2 n B A hnB (e ▸ hiA)
      exact e' ▸ hEB x hx

end YesMetaZFC.SetTheory.FilterZF
