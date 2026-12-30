import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 平稳集的二分 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {ω S x A h H B L T θ C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 按与指定集合的隶属关系把平稳集分成两部分，至少一部分仍平稳。 -/
theoremₛ Oc_stationary_d.partition_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (stat : Oc_stationary_d θ S) (D : M.Domain) :
    ∃ T, Oc_stationary_d θ T ∧ M.MemberSubset T S ∧
      (M.MemberSubset T D ∨ ∀ x, M.mem x T → ¬ M.mem x D) := by
  obtainₛ A,hit := ⟪x ∈ S | x ∈ D⟫
  have sub : M.MemberSubset A S := fun _ h => ((hit _).mp h).1
  by_cases yes : Oc_stationary_d θ A
  · exact ⟨A,yes,sub,.inl (fun _ h => ((hit _).mp h).2)⟩
  have no : ¬ ∀ C, Oc_club_d θ C → ∃ x, M.mem x A ∧ M.mem x C :=
    fun all => yes ⟨fun x h => stat.1 x (sub x h),all⟩
  obtain ⟨C,bad⟩ := Classical.not_forall.mp no
  obtain ⟨club,empty⟩ := Classical.not_imp.mp bad
  obtainₛ B,miss := ⟪x ∈ S | x ∉ D⟫
  have bs : M.MemberSubset B S := fun _ h => ((miss _).mp h).1
  refine ⟨B,⟨fun _ h => stat.1 _ (bs _ h),?_⟩,bs,.inr (fun _ h => ((miss _).mp h).2)⟩
  intro L lc
  haveₛ⟨H,hc,both⟩ := oc_inter_club_l I Z hw wt reg club lc
  haveₛ⟨x,xs,xh⟩ := stat.2 H hc
  have ⟨xc,xl⟩ := (both x).mp xh
  exact ⟨x,(miss x).mpr ⟨xs,fun xd => empty ⟨x,(hit x).mpr ⟨xs,xd⟩,xc⟩⟩,xl⟩

end YesMetaZFC.SetTheory.Ideal
