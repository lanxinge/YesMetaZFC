import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.KP.Sigma1

/-! # 内部 Σ₁ 证书沿传递嵌入保持 -/

namespace YesMetaZFC.SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem S1_binary.denote_image_l (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {n} (φ : S1_binary n) (ρ : Env M n) {a Y : M.Domain} (h : φ.schema.denote ρ a Y) :
    φ.schema.denote (image_env_l e ρ) (e a) (e Y) := by
  obtain_dep ⟨W, hw⟩ := (φ.sat_l ρ a Y).mp h
  apply (φ.sat_l (image_env_l e ρ) (e a) (e Y)).mpr
  refine ⟨e W, (UnarySchema.denote_iff φ.matrix.toUnarySchema _ _).mpr ?_⟩
  have matrix := (UnarySchema.denote_iff φ.matrix.toUnarySchema _ W).mp hw
  have image := (delta0_image_l e inj full φ.matrix.delta0 (((ρ.push a).push Y).push W)).mp matrix
  simpa only [image_env_push_l] using image

end YesMetaZFC.SetTheory.Definitional.Project
