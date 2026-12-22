import YesMetaZFC.SetTheory.Collapse.Mostowski

/-! # 传递坍塌的规范性与唯一性

任意传递值域上的隶属同构都满足已构造的同一递归，因此其值域和集合图
均唯一。这里不要求调用者另给“与规范坍塌一致”的证明。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ Mc_map_d.canonical_l (hM : M.Models KPi) {X B F a y}
    (h : Mc_map_d X B F) (hb : M.TransitiveSet B) (hp : Rd_entry_d a y F) : Mc_value_d X a y := by
  let hE := (KPi.models_iff_l.mp hM).1.1
  let ρ := (mc_env_l X).push F
  let φ : UnarySchema 2 := { code := closedₛ (.forallE <| .imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (mc_value_m (.bound 3) (.bound 1) .newest)) }
  have sat a : φ.denote ρ a ↔ (∀ y, Rd_entry_d a y F → Mc_value_d X a y) := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l hE, mc_value_sat_l hE]; rfl
  apply (sat a).mp ((KPi.models_iff_l.mp hM).2 φ ρ ?_ a) y hp
  intro a ih
  apply (sat a).mpr
  intro y hy
  obtainₛ v from mc_value_exists_l hM X a
  have eq : y = v := by
    apply hE.eq_of_same_members; intro z
    rw [mc_value_equation_l hM hv z]
    constructor
    · intro hz
      obtain ⟨b, hbf⟩ := h.onto z (hb y (h.function.bound_l hy).2 z hz)
      chaseₛ [h]
    · rintro ⟨b, hba, hbx, hval⟩
      chaseₛ [h.function] at b as ⟨w, _, hbf⟩
      have eq := mc_value_unique_l hM hval ((sat b).mp (ih b hba) w hbf)
      balance [eq.symm, h.member]
  subst v
  exact hv

theoremₛ mc_map_unique_l (hM) {X B D F G}
    (h) (g : Mc_map_d X D G) (hb) (hd : M.TransitiveSet D) : B = D ∧ F = G := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have entry a y : Rd_entry_d a y F ↔ Rd_entry_d a y G := by
    constructor
    · intro hy
      chaseₛ [g.function, (h.function.bound_l hy).1] at a as ⟨z, _, hz⟩
      have eq := mc_value_unique_l hM (h.canonical_l hM hb hy) (g.canonical_l hM hd hz)
      subst z; exact hz
    · intro hy
      chaseₛ [h.function, (g.function.bound_l hy).1] at a as ⟨z, _, hz⟩
      have eq := mc_value_unique_l hM (g.canonical_l hM hd hy) (h.canonical_l hM hb hz)
      subst z; exact hz
  refine ⟨hKP.1.eq_of_same_members B D (fun y => ?_),
    (fn0_function_l hKP h.function).1.1.eq_of_pairMember_iff hKP.1 (fn0_function_l hKP g.function).1.1 entry⟩
  chaseₛ [g, h]

end YesMetaZFC.SetTheory
