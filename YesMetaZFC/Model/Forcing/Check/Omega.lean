import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部 ω 的规范名称力迫

规范嵌入保留内部 ω，有限参数反射将该语义对应转成每个适用正条件上的原公式证书。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

private set_predicate Check_omega_raw_d / check_omega_raw_m (B R z b ω w p) bound in M :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ b ∈ B ∧ check_sat_l(b, ω, w) ∧ below_sat_l(B, R, z, p, b)⟫

theoremₛ check_omega_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b ω w p}
    (hω : M.IsOmega ω) (hb : M.mem b B) (hw : Check_d M b ω w) (hp : Below_d M B R z p b) :
    Forces_d M B R z (Formula.isOmega .newest) (⟨fun _ => w, fun _ => w⟩ : Env M 1) p := by
  let ρ : Env M 7 := ⟨fun i => [B, R, z, b, ω, w, p].get i, fun _ => B⟩
  have hh := forces_of_generics_l (Formula.isOmega .newest) (Formula.isOmega_freeClosed _ rfl)
    check_omega_raw_m check_omega_raw_m_freeClosed (fun _ : Fin 1 => (.bound 5 : Term 7))
    (.bound 0) (.bound 1) (.bound 2) (.bound 6) (fun _ => rfl) rfl rfl rfl rfl
    (fun N hN η L _ _ _ ha U hU hpU ξ hξ => by
      obtain_dep ⟨hω', hb', hw', hp'⟩ := (check_omega_raw_sat_l hN.1 η).mp ha
      obtain_dep ⟨e, hv, he, hi⟩ := check_map_l L hN hU (hU.upward _ _ hpU hb' hp'.2.2)
      have hE := preserves_zf_l L hN hU
      have hwE := image_omega_kp_l e hi he hN (ZF.modelsKP hE) hω'
      have ht := qval_unique_l (hv _ _ hw') (hξ 0)
      rw [ht] at hwE
      balance [Iff.mpr, Formula.satisfies_isOmega_iff])
    hZF ρ O (fun _ => check_name_l M (check_range_l M hZF) hb hw) hp.1 hp.2.1
    ((check_omega_raw_sat_l hZF.1 ρ).mpr ⟨hω, hb, hw, hp⟩)
  exact (forces_env_l hZF.1 (Formula.isOmega .newest) (Formula.isOmega_freeClosed _ rfl)
    (⟨fun _ => (Term.bound 5 : Term 7).eval ρ, ρ.free⟩ : Env M 1)
    (⟨fun _ => w, fun _ => w⟩ : Env M 1) (fun _ => rfl) p).mp hh

end YesMetaZFC.Model.Forcing.Internal
