import YesMetaZFC.SetTheory.Descriptive.Game.GameStrategyProjection
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定偶数时序的策略

统一处理显式时序的对局与按内部奇偶数定义的回合。 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ cg_follows_gm_l {b} {ω J σ f}
    (turns : ∀ n, M.mem n J ↔ M.mem n ω ∧ Gm_even_d I ω n) :
    Cg_follows_d I b ω J σ f ↔ Gm_follows_d I b ω σ f := by
  constructor
  · intro h i hi own s hs a ha
    have turn : (if b then M.mem i J else ¬ M.mem i J) := by
      cases b with
      | false =>
          intro hj
          exact own ((turns i).mp hj).2
      | true =>
          exact (turns i).mpr ⟨hi, own⟩
    balance [h]
  · intro h i hi turn s hs a ha
    have own : Gm_turn_d I b ω i := by
      cases b with
      | false =>
          intro even
          exact turn ((turns i).mpr ⟨hi, even⟩)
      | true =>
          exact (turns i).mp turn |>.2
    balance [h]

theoremₛ cg_win_gm_l {b} {ω F J B W σ}
    (turns)
    (win : Cg_win_d I b ω ω F J B W σ) :
    Gm_win_d I b ω B F W σ := by
  exact ⟨by balance [fn0_function_l, win.1] , fun f hf follows => win.2 f hf
    ((cg_follows_gm_l hZF turns).mpr follows)⟩

end YesMetaZFC.SetTheory.Descriptive
