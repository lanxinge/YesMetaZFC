import YesMetaZFC.Tactic.Transfer
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Syntax
import YesMetaZFC.SetTheory.Definitional.Project

/-! # 成员满嵌入下原有界公式的绝对性

直接消费现有 Project 的 Δ₀ 分类。实际嵌入覆盖像集合的全部成员，所以有界
量词的见证可双向传递；不要求两边满足集合论公理，甚至不要求外延性。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

noncomputable defₛ image_env_l (e : M.Domain → N.Domain) {n} (ρ : Env M n) : Env N n :=
  ⟨fun i => e (ρ.bound i), fun i => e (ρ.free i)⟩

theoremₛ image_env_push_l (e) .. (ρ) (x : M.Domain) :
    image_env_l e (ρ.push x) = (image_env_l e ρ).push (e x) := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩

theoremₛ eval_image_env_l (e) .. (ρ) (t : Term n) :
    t.eval (image_env_l e ρ) = e (t.eval ρ) := by cases t <;> rfl

/-- 任意成员满单射保持并反射原 Δ₀ 公式，包含自由参数和非标准地模型。 -/
theoremₛ delta0_image_l (e) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    .. {φ} (hφ : φ.IsDelta0) (ρ) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ := by
  have mem x a : M.mem x a ↔ N.mem (e x) (e a) :=
    ⟨fun h => (he a (e x)).mpr ⟨x, h, rfl⟩, fun h =>
      (he a (e x)).mp h |>.elim fun y hy => hi hy.2 ▸ hy.1⟩
  have sub a b : (∀ x, M.mem x a → M.mem x b) ↔ ∀ y, N.mem y (e a) → N.mem y (e b) := by
    constructor
    · intro h y hy
      balance via [(he a y).mp hy]
    · balance via []
  have ext a b : (∀ x, M.mem x a ↔ M.mem x b) ↔ ∀ y, N.mem y (e a) ↔ N.mem y (e b) := by
    constructor
    · intro h y
      balance via []
    · intro h x
      balance via []
  induction hφ with
  | falsum => deep_rfl
  | truth => deep_rfl
  | mem s t => simp only [Formula.satisfies_mem_iff, eval_image_env_l]; exact mem _ _
  | atom r hr ts =>
    cases r with
    | extensionalEq => simp only [Formula.satisfies_atom_extensionalEq_iff, eval_image_env_l]; exact ext _ _
    | subset => simp only [Formula.satisfies_atom_subset_iff, eval_image_env_l]; exact sub _ _
  | neg h ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih ρ)
  | conj h k ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih ρ) (jh ρ)
  | disj h k ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih ρ) (jh ρ)
  | imp h k ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih ρ) (jh ρ)
  | iff h k ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih ρ) (jh ρ)
  | forallMem t h ih =>
    simp only [Formula.satisfies_forallMem_iff, eval_image_env_l]
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := (he (t.eval ρ) y).mp hy
      simpa only [image_env_push_l] using (ih (ρ.push x)).mp (h x hx)
    · intro h x hx
      apply (ih (ρ.push x)).mpr
      simpa only [image_env_push_l] using h (e x) ((mem x (t.eval ρ)).mp hx)
  | existsMem t h ih =>
    simp only [Formula.satisfies_existsMem_iff, eval_image_env_l]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨e x, (mem x (t.eval ρ)).mp hx, by simpa only [image_env_push_l] using (ih (ρ.push x)).mp h⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨x, hx, rfl⟩ := (he (t.eval ρ) y).mp hy
      exact ⟨x, hx, (ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h)⟩

/-- 保持并反映成员关系的满射保持全部原公式；定义等同不要求代表元唯一。 -/
theoremₛ formula_image_l (e)
    (onto : Function.Surjective e) (mem : ∀ x y, M.mem x y ↔ N.mem (e x) (e y))
    .. (φ : Formula 1 n) (ρ) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ := by
  have equal a b : (∀ x, M.mem x a ↔ M.mem x b) ↔
      ∀ y, N.mem y (e a) ↔ N.mem y (e b) := by
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      balance [mem]
    · balance via []
  have subset a b : (∀ x, M.mem x a → M.mem x b) ↔
      ∀ y, N.mem y (e a) → N.mem y (e b) := by
    constructor
    · intro h y hy
      obtain ⟨x,rfl⟩ := onto y
      balance [mem]
    · balance via []
  induction φ with
  | falsum => rfl
  | truth => rfl
  | mem s t => simpa only [Formula.satisfies_mem_iff,eval_image_env_l] using mem (s.eval ρ) (t.eval ρ)
  | atom r hr ts =>
    cases r
    · simpa only [Formula.satisfies_atom_extensionalEq_iff,eval_image_env_l] using equal ((ts.get 0).eval ρ) ((ts.get 1).eval ρ)
    · simpa only [Formula.satisfies_atom_subset_iff,eval_image_env_l] using subset ((ts.get 0).eval ρ) ((ts.get 1).eval ρ)
  | neg φ ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih ρ)
  | conj φ ψ ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih ρ) (jh ρ)
  | disj φ ψ ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih ρ) (jh ρ)
  | imp φ ψ ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih ρ) (jh ρ)
  | iff φ ψ ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih ρ) (jh ρ)
  | existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨e x, by simpa only [image_env_push_l] using (ih (ρ.push x)).mp h⟩
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨x, (ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h)⟩
  | forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := onto y
      simpa only [image_env_push_l] using (ih (ρ.push x)).mp (h x)
    · intro h x
      exact (ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h (e x))

end YesMetaZFC.SetTheory
