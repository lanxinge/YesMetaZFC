import YesMetaZFC.Model.Forcing.Extension.Isomorphism
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 带参数对应的扩张同构保持原公式 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v w

theorem Miso_over_d.formula_l {A : Type w} {M : Structure.{u}} {N : Structure.{v}}
    {l : A → M.Domain → Prop} {r : A → N.Domain → Prop} (iso : Miso_over_d M N l r)
    (j : A → M.Domain) (k : A → N.Domain) (hj : ∀ a, l a (j a)) (hk : ∀ a, r a (k a))
    (unique : ∀ a x y, r a x → r a y → x = y) {n} (φ : Formula 1 n) (v : Fin n → A) (a : A) :
    Formula.satisfies ⟨fun i => j (v i), fun _ => j a⟩ φ ↔
      Formula.satisfies ⟨fun i => k (v i), fun _ => k a⟩ φ := by
  obtain_dep ⟨f, mem, _, onto, over⟩ := iso
  have same x : f (j x) = k x := unique x _ _ ((over x (j x)).mp (hj x)) (hk x)
  have e : image_env_l f (⟨fun i => j (v i), fun _ => j a⟩ : Env M n) =
      (⟨fun i => k (v i), fun _ => k a⟩ : Env N n) := by
    rw [image_env_l, Env.mk.injEq]
    exact ⟨funext (fun i => same (v i)), funext (fun _ => same a)⟩
  rw [← e]
  exact formula_image_l f onto mem φ _

end YesMetaZFC.Model.Forcing.Internal
