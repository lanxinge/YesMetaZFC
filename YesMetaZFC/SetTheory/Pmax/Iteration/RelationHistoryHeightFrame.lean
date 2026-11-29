import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightProgram
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryRankBudget
import YesMetaZFC.Model.SetTheory.Relations.NumericKeyBound

/-! # 对固定语法和原参数选择实际小坍缩框架 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

def il_height_depth_m : Nat := 23 + il_height_query_m.height_l

theorem il_height_depth_l : 23 + il_height_query_m.height_l ≤ il_height_depth_m :=
  Nat.le_refl il_height_depth_m

attribute [irreducible] il_height_depth_m

structure Il_height_frame_d {n : Nat} (d : Nat) (ω : M.Domain) (v : Fin n → M.Domain)
    (A ν μ θ X : M.Domain) : Prop where
  transitive : M.TransitiveSet A
  omega_mem : M.mem ω A
  params : ∀ i, M.mem (v i) A
  tower : Nr_pair_tower_d ω (d + 2) A
  budget : Il_archive_budget_d A ν μ θ
  target : M.IsUnionOfTwo X θ A

/-- 有限参数先取传递闭包，再加上查读所需的有限层有序对。
    三个秩界从该锚的实际秩图选出，坍缩只作用于最高秩指标与传递锚的并。 -/
theorem il_height_frame_l (Z : M.Models ZF) (d : Nat) {ω : M.Domain} (hw : M.IsOmega ω)
    {n : Nat} (v : Fin n → M.Domain) : ∃ A ν μ θ X, Il_height_frame_d d ω v A ν μ θ X := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨F,_,hf⟩ := ZF.finite_params_l I Z hw (Fin.cases ω v)
  obtain ⟨B,hB⟩ := ZF.tc_exists_l I Z F
  obtain ⟨A,tr,inc,tower⟩ := nr_pair_tower_exists_l K (ZF.exists_powerSet Z) hB.1
    (hw.isOrdinal K).transitive (d + 2)
  have wp := inc ω (hB.1 F hB.2.1 ω ((hf ω).mpr ⟨0,rfl⟩))
  have vp i := inc (v i) (hB.1 F hB.2.1 (v i) ((hf (v i)).mpr ⟨i.succ,rfl⟩))
  obtain ⟨ν,μ,θ,budget⟩ := il_archive_budget_exists_l K (ZF.separates_l Z) (fun a => by
    obtain ⟨S,hS⟩ := ZF.tc_exists_l I Z a
    obtain ⟨β,f,oβ,fn,_,read⟩ := ZF.rk_image_l I Z hS.1
    refine ⟨S,β,f,hS.2.1,hS.1,oβ,fn0_of_function_l K fn,?_⟩
    intro x _ y _ i _ j _ xy xi yj
    exact ZF.rk_member_l I Z ((read x i).mp xi).2 ((read y j).mp yj).2 xy) hw A
  obtain ⟨X,union⟩ := KP.exists_unionOfTwo K θ A
  exact ⟨A,ν,μ,θ,X,tr,wp,vp,tower,budget,union⟩

end YesMetaZFC.SetTheory.Pmax
