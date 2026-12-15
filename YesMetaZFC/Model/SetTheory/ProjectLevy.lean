import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Levy

/-! # 成员满嵌入下的原生 Σ₁ 向上与 Π₁ 向下绝对性 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theoremₛ levy_zero_delta_l {p k n} {φ : Formula 1 n} (h : φ.IsLevy p k) (hk : k = 0) : φ.IsDelta0 := by
  induction h with
  | base h => exact h
  | lift => contradiction
  | neg _ ih => exact .neg (ih hk)
  | conj _ _ ih jh => exact .conj (ih hk) (jh hk)
  | disj _ _ ih jh => exact .disj (ih hk) (jh hk)
  | existsE => contradiction
  | forallE => contradiction
  | existsMem t _ ih => exact .existsMem t (ih hk)
  | forallMem t _ ih => exact .forallMem t (ih hk)

private noncomputable def levy_dir_d (p : Bool) (A B : Prop) : Prop := if p then A → B else B → A

private theoremₛ levy1_image_dir_l (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    .. (h) (hk : k = 1) (ρ : Env M n) :
    levy_dir_d p (Formula.satisfies ρ φ) (Formula.satisfies (image_env_l e ρ) φ) := by
  have push x a (h : M.mem x a) := (ef a (e x)).mpr ⟨x,h,rfl⟩
  induction h with
  | base => contradiction
  | @lift p k _ φ h _ =>
    have abs := delta0_image_l e ei ef (levy_zero_delta_l h (by omega)) ρ
    cases p
    · exact abs.mpr
    · exact abs.mp
  | @neg p _ _ _ _ ih =>
    cases p <;> simp only [levy_dir_d, Formula.satisfies_neg_iff] at * <;>
      exact fun h k => h (ih hk ρ k)
  | @conj p _ _ _ _ _ _ ih jh =>
    cases p <;> simp only [levy_dir_d, Formula.satisfies_conj_iff] at * <;>
      exact fun h => ⟨ih hk ρ h.1,jh hk ρ h.2⟩
  | @disj p _ _ _ _ _ _ ih jh =>
    cases p <;> simp only [levy_dir_d, Formula.satisfies_disj_iff] at * <;>
      exact Or.imp (ih hk ρ) (jh hk ρ)
  | existsE _ ih =>
    simp only [levy_dir_d, Formula.satisfies_exists_iff]
    rintro ⟨x,h⟩
    exact ⟨e x,by simpa only [image_env_push_l] using ih hk (ρ.push x) h⟩
  | forallE _ ih =>
    simp only [levy_dir_d, Formula.satisfies_forall_iff]
    intro h x
    apply ih hk (ρ.push x)
    simpa only [image_env_push_l] using h (e x)
  | @existsMem p _ _ t _ _ ih =>
    cases p <;> simp only [levy_dir_d, Formula.satisfies_existsMem_iff, eval_image_env_l] at *
    · rintro ⟨y,hy,h⟩
      obtain ⟨x,hx,rfl⟩ := (ef (t.eval ρ) y).mp hy
      exact ⟨x,hx,ih hk (ρ.push x) (by simpa only [image_env_push_l] using h)⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨e x,push x _ hx,by simpa only [image_env_push_l] using ih hk (ρ.push x) h⟩
  | @forallMem p _ _ t _ _ ih =>
    cases p <;> simp only [levy_dir_d, Formula.satisfies_forallMem_iff, eval_image_env_l] at *
    · intro h x hx
      apply ih hk (ρ.push x)
      simpa only [image_env_push_l] using h (e x) (push x _ hx)
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := (ef (t.eval ρ) y).mp hy
      simpa only [image_env_push_l] using ih hk (ρ.push x) (h x hx)

/-- 包括有界全称量词在内的原始 Σ₁ 分类整体向上保持。 -/
theoremₛ sigma1_image_up_l (e ei ef)
    .. {φ} (h : φ.IsSigma1) (ρ) :
    Formula.satisfies ρ φ → Formula.satisfies (image_env_l e ρ) φ :=
  levy1_image_dir_l e ei ef h rfl ρ

/-- 对否定用 Σ₁ 向上绝对性，在命题中反证即可。 -/
theoremₛ pi1_image_down_l (e ei ef)
    .. {φ} (h : φ.IsPi1) (ρ) :
    Formula.satisfies (image_env_l e ρ) φ → Formula.satisfies ρ φ := by
  intro hv
  apply Classical.byContradiction
  intro ha
  have hn : Formula.IsSigma1 (.neg φ) := Formula.IsLevy.neg (p := true) h
  exact (Formula.satisfies_neg_iff _ _).mp
    (sigma1_image_up_l e ei ef hn ρ ((Formula.satisfies_neg_iff _ _).mpr ha)) hv

end YesMetaZFC.SetTheory
