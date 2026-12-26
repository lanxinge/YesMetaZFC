import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseReading
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
open scoped YesMetaZFC.Tactic.Slim

/-! # 从同一坍缩的任意实际泛型取得逐坐标强迫证书 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 条件集由有限列空间唯一决定。序关系只在条件之间被读取，
因而验证一次选定的条件序足以覆盖所有相同的表示。 -/
theoremₛ tc_force_generic_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω δ P Q Y F T S} (space : Fseq_space_d I ω δ P)
    (order : ∀ r t, Entry_d M r t Q ↔ M.mem r P ∧ M.mem t P ∧ M.MemberSubset t r)
    (cover : ∀ {G} (g : Generic_d M P Q P G)
      (e : M.Domain → (extension_l M Z P Q P G).Domain), Function.Injective e →
      (∀ a y, (extension_l M Z P Q P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
      (∀ a, Gval_d M P Q P G a (e a)) →
      Td_cover_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (td_cond_order_l CM order) Z g)))
        (e ω) (e ω) (e Y) (e F) (e T) (e Y) (e F) (e S)) :
    Tc_forced_d I ω δ Y F T S := by
  intro P' Q' p space' order' hp ne
  have eq := Z.1.eq_of_same_members P' P fun x => (space' x).trans (space x).symm
  subst P'
  have O := td_cond_order_l CM order
  let args : Fin 8 → M.Domain := [ω,ω,Y,F,T,Y,F,S].get
  obtain ⟨ρ,checks,names⟩ := check_env_l (B := P) Z hp args
  refine ⟨ρ,checks,(forces_order_l (z := P) (fun r t _ _ => (order r t).trans (order' r t).symm)
    Z td_cover0_m ρ names p hp).mp ?_⟩
  refine forces_countable_l O Z s onto td_cover0_m td_cover0_closed_l ρ
    (fun i => names (.bound i)) hp ne ?_
  intro G gen gp η vals
  obtain ⟨e,base,ef,ei⟩ := check_map_l O Z gen gp
  have ground a := (gval_check_map_l O Z gen gp e base a (e a)).mpr rfl
  let E := extension_l M Z P Q P G
  let ξ : Env E 8 := ⟨fun i => e (args i),η.free⟩
  have same i : η.bound i = ξ.bound i := qval_unique_l (vals i) (base _ _ (checks i))
  apply (Formula.closed_env_l _ td_cover0_closed_l (funext same)).mpr
  exact (td_cover_sat_l (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (preserves_zf_l O Z gen).1 ξ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
      (cover gen e ei ef ground)

end YesMetaZFC.SetTheory.LargeCardinal
