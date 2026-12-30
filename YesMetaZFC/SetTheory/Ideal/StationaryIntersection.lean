import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 平稳集与闭无界集的交 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {ω S x h H F E J θ : M.Domain}

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
include Z

/-- 在正则不可数基数上，把给定平稳集限制到任意一个 club 后仍平稳。 -/
theoremₛ Oc_stationary_d.inter_club_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (stat : Oc_stationary_d θ S) (club : Oc_club_d θ H) :
    ∃ E, Oc_stationary_d θ E ∧ ∀ x, M.mem x E ↔ M.mem x S ∧ M.mem x H := by
  obtainₛ E,cut := ⟪x ∈ S | x ∈ H⟫
  refine ⟨E,⟨fun _ h => stat.1 _ ((cut _).mp h).1,?_⟩,cut⟩
  intro J jc
  haveₛ⟨F,cf,part⟩ := oc_inter_club_l I Z hw wt reg club jc
  haveₛ⟨x,xs,xf⟩ := stat.2 F cf
  exact ⟨x,(cut x).mpr ⟨xs,((part x).mp xf).1⟩,((part x).mp xf).2⟩

theoremₛ Oc_club_d.stationary_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (club : Oc_club_d θ H) :
    Oc_stationary_d θ H := by
  haveₛ⟨E,stat,cut⟩ := (oc_stationary_self_l reg.isLimitOrdinal).inter_club_l I Z hw wt reg club
  have eq := Z.1.eq_of_same_members E H fun x =>
    (cut x).trans (show M.mem x θ ∧ M.mem x H ↔ M.mem x H from ⟨And.right,fun h => ⟨club.1.1 x h,h⟩⟩)
  exact eq ▸ stat

end YesMetaZFC.SetTheory.Ideal
