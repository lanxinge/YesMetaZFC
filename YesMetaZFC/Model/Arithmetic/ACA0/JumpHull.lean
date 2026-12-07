import YesMetaZFC.Logic.Arithmetic.Recursive.JumpHull
import YesMetaZFC.Model.Arithmetic.ACA0.OmegaClassification

/-! # 一个实数在 ACA₀ 的 ω 模型中生成的最小子模型 -/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.Recursive.Oracle RCA0
set_option autoImplicit false

noncomputable abbrev generated_l (X : Nat → Bool) := ideal_l (Jump.ideal_m X)

theorem generated_iff_stages_m (X : Nat → Bool) :
    Theory.Models (generated_l X) theory_m ↔ ∀ n, ∃ J, Jump.Iter_d X n J := by
  apply (omega_aca_iff_jump_m (Jump.ideal_m X).inhabited_m).trans
  exact (and_iff_right (Jump.ideal_m X)).trans (Jump.hull_jump_iff_m X)

variable {F : (Nat → Bool) → Prop} {X Y : Nat → Bool}

/-- 在任何已给定的 ACA₀ ω 模型中，每个有限跳跃可逐次取出。 -/
theorem generated_models_m (hF : ∃ X, F X) (h : Theory.Models (omega_l hF) theory_m) (hx : F X) :
    Theory.Models (generated_l X) theory_m := by
  apply (generated_iff_stages_m X).mpr
  intro n
  obtain_dep ⟨J, e, _⟩ := Jump.stages_m ((omega_aca_iff_jump_m hF).mp h).2 hx n
  exact ⟨J, e⟩

theorem generated_least_m (hF : ∃ X, F X) (h : Theory.Models (omega_l hF) theory_m) (hx : F X)
    (hy : Jump.Hull_d X Y) : F Y := by
  obtain ⟨ideal, jumps⟩ := (omega_aca_iff_jump_m hF).mp h
  exact Jump.least_m ideal.down_m jumps hx hy

/-- 只需各有限层分别存在，有限跳跃所支配的实数恰是所有含 X 的 ACA₀ ω 模型的公共部分。 -/
theorem generated_intersection_m (stages : ∀ n, ∃ J, Jump.Iter_d X n J) :
    Jump.Hull_d X Y ↔ ∀ (G : (Nat → Bool) → Prop) (hG : ∃ Z, G Z), Theory.Models (omega_l hG) theory_m → G X → G Y :=
  ⟨fun hy _ hG hg gx => generated_least_m hG hg gx hy,
    fun all => all _ (Jump.ideal_m X).inhabited_m ((generated_iff_stages_m X).mpr stages) (Jump.base_m X)⟩

theorem strictly_above_m (hF : ∃ X, F X) (h : Theory.Models (omega_l hF) theory_m) (hx : F X) :
    ∃ J, F J ∧ Rec_d J (bit_l X) ∧ ¬ Rec_d X (bit_l J) := by
  obtain_dep ⟨J, hj, e⟩ := ((omega_aca_iff_jump_m hF).mp h).2 X hx
  exact ⟨J, hj, Jump.below_m e, Jump.strict_m e⟩

end YesMetaZFC.Model.Arithmetic.ACA0
