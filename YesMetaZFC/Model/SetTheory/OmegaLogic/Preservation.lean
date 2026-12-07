import YesMetaZFC.Model.SetTheory.OmegaLogic.Generic
import YesMetaZFC.Model.Forcing.TwoStep.ComposeExtension

/-! # Ω 有效性的力迫保持

在可数地模型中，第二次扩张所检验的秩指标来自地模型。将两次扩张合成后，
沿保留规范参数的同构转移秩层满足，再在合成扩张中应用原 Ω 后承。
最后把力迫断言反射到具有相同参数理论的可数模型，并由该模型转回。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def ol_valid_body_m : Formula 1 3 := ol_valid_m (.bound 2) (.bound 1) .newest

theorem ol_valid_body_closed_l : ol_valid_body_m.FreeClosed := ol_valid_m_freeClosed _ _ _ rfl rfl rfl

private theorem ol_valid_extension_countable_l (Z : M.Models ZF) (d : Nat → M.Domain)
    (onto : Function.Surjective d) {ω T a : M.Domain}
    (valid : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G) {b} (gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M B R z G t (j x))
    (full : ∀ x y, (extension_l M Z B R z G).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y)
    (inj : Function.Injective j) :
    Ol_valid_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j ω) (j T) (j a) := by
  let ZE := preserves_zf_l O Z g
  obtain ⟨dE, ontoE⟩ := extension_countable_l Z (B := B) (R := R) (z := z) (G := G) d onto
  apply ol_generic_valid_l ZE dE ontoE
  intro P D w L H h c hc N J k kc β ord rank
  obtain_dep ⟨α, oa, eq⟩ := no_new_ordinals_l O Z g (g.proper b gb).1 j checks full inj ord
  subst β
  obtain_dep ⟨C, S, V, order, gen, iso⟩ := two_step_extension_over_l Z O g gb j checks L h
  let I := kp_pair_l (ZF.modelsKP (preserves_zf_l order Z gen))
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain_dep ⟨i, ic, _, _⟩ := check_map_l order Z gen hp
  have transfer (φ : Formula 1 3) (x : M.Domain) :
      Formula.satisfies ⟨fun n => i ([x, α, ω].get n), fun _ => i x⟩ φ ↔
      Formula.satisfies ⟨fun n => k (j ([x, α, ω].get n)), fun _ => k (j x)⟩ φ :=
    iso.formula_l i (k ∘ j)
      (fun y => (gval_check_map_l order Z gen hp i ic y (i y)).mpr rfl)
      (fun y => (gval_check_map_l L ZE h hc k kc (j y) (k (j y))).mpr rfl)
      (fun _ _ _ h₁ h₂ => h₁.unique_l L ZE h h₂) φ _ x
  have rankF : Ol_rank_d I (i ω) (i α) (i T) :=
    (ol_rank_sat_l I (extension_ext_l order Z gen) _ (.bound 2) (.bound 1) .newest).mp
      ((transfer ol_rank_body_m T).mpr ((ol_rank_sat_l J (extension_ext_l L ZE h) _ (.bound 2) (.bound 1) .newest).mpr rank))
  have truth := ol_valid_generic_l Z d onto valid order gen hp i ic α oa rankF
  exact (ol_sentence_sat_l J (extension_ext_l L ZE h) _ (.bound 2) (.bound 1) .newest).mp
    ((transfer ol_sentence_body_m a).mp
      ((ol_sentence_sat_l I (extension_ext_l order Z gen) _ (.bound 2) (.bound 1) .newest).mpr truth))

private theorem ol_valid_forces_countable_l (Z : M.Models ZF) (d : Nat → M.Domain) (onto : Function.Surjective d)
    {ω T a : M.Domain} (valid : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {p} (hp : M.mem p B) (nz : p ≠ z) :
    Ol_force_d ol_valid_body_m B R z p ω T a := by
  obtain_dep ⟨ρ, hρ, names⟩ := check_env_l Z hp (fun i : Fin 3 => [a, T, ω].get i)
  apply (ol_force_env_l Z ol_valid_body_m ol_valid_body_closed_l ρ hρ).mpr
  refine forces_countable_l O Z d onto ol_valid_body_m ol_valid_body_closed_l ρ
    (fun i => names (.bound i)) hp nz (fun G g gp η vals => ?_)
  let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
  obtain_dep ⟨j, checks, full, inj⟩ := check_map_l O Z g gp
  have validE := ol_valid_extension_countable_l Z d onto valid O g gp j checks full inj
  have eq (i : Fin 3) : η.bound i = j ([a, T, ω].get i) := qval_unique_l (vals i) (checks _ _ (hρ i))
  apply (ol_valid_sat_l J (extension_ext_l O Z g) η (.bound 2) (.bound 1) .newest).mpr
  change Ol_valid_d J (η.bound 2) (η.bound 1) (η.bound 0)
  rw [eq 2, eq 1, eq 0]
  exact validE

/-- 地模型的 Ω 后承由任意集合偏序的每个正条件力迫保持。 -/
theorem ol_valid_forces_l (Z : M.Models ZF) {ω T a : M.Domain}
    (valid : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {p} (hp : M.mem p B) (nz : p ≠ z) :
    Ol_force_d ol_valid_body_m B R z p ω T a := by
  let ρ : Env M 7 := ⟨fun i => [a, T, ω, p, z, R, B].get i, fun _ => p⟩
  obtain_dep ⟨N, ext, theory, η, transfer, d, onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have ZN := (theory ZF).mpr Z
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := kp_pair_l (ZF.modelsKP ZN)
  have VN := (ol_valid_sat_l J ext η (.bound 2) (.bound 1) .newest).mp
    ((transfer _ (ol_valid_m_freeClosed _ _ _ rfl rfl rfl)).mp
      ((ol_valid_sat_l I Z.1 ρ (.bound 2) (.bound 1) .newest).mpr valid))
  have L := (cond_order_sat_l ext η (.bound 6) (.bound 5) (.bound 4)).mp
    ((transfer _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl)).mp
      ((cond_order_sat_l Z.1 ρ (.bound 6) (.bound 5) (.bound 4)).mpr O))
  have member := (Formula.satisfies_mem_iff η (.bound 3) (.bound 6)).mp
    ((transfer _ (show (.mem (.bound 3) (.bound 6) : Formula 1 7).FreeClosed from ⟨rfl, rfl⟩)).mp
      ((Formula.satisfies_mem_iff ρ (.bound 3) (.bound 6)).mpr hp))
  have ne : η.bound 3 ≠ η.bound 4 := fun eq => nz
    ((Formula.satisfies_extensionalEq_iff_eq Z.1 ρ (.bound 3) (.bound 4)).mp
      ((transfer _ ((Formula.extensionalEq_freeClosed_iff (.bound 3) (.bound 4)).mpr ⟨rfl, rfl⟩)).mpr
        ((Formula.satisfies_extensionalEq_iff_eq ext η (.bound 3) (.bound 4)).mpr eq)))
  have fc : (ol_force_m ol_valid_body_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) (.newest : Term 7)).FreeClosed := by
    apply ol_force_m_freeClosed <;> first | exact ol_valid_body_closed_l | rfl
  exact (ol_force_sat_l ol_valid_body_m ol_valid_body_closed_l Z.1 ρ
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((transfer _ fc).mpr ((ol_force_sat_l ol_valid_body_m ol_valid_body_closed_l ext η
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
        (ol_valid_forces_countable_l ZN d onto VN L member ne)))

/-- 任意实际泛型扩张都满足地模型的同一个 Ω 后承。 -/
theorem ol_valid_extension_l (Z : M.Models ZF) {ω T a : M.Domain}
    (valid : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G) {b} (gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain)
    (check : ∀ x t, Check_d M b x t → Qval_d M B R z G t (j x)) :
    Ol_valid_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j ω) (j T) (j a) :=
  (ol_valid_sat_l _ (extension_ext_l O Z g) _ (.bound 2) (.bound 1) .newest).mp
    ((ol_force_truth_l O Z g gb j check ol_valid_body_m ol_valid_body_closed_l ω T a).mp
      ⟨b, gb, ol_valid_forces_l Z valid O (g.proper b gb).1 (g.proper b gb).2⟩)

end YesMetaZFC.SetTheory.OmegaLogic
