import YesMetaZFC.Model.Arithmetic.ACA0.Elimination
import YesMetaZFC.Logic.Arithmetic.ACA0.Induction

/-! # PA 的可定义集扩张是 ACA₀ 模型

数域同构是恒等映射。算术理解来自集参数消去；集合归纳仅对集合自身的
定义公式使用 PA 的归纳模式，因而适用于外部非标准的数域。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m

theorem models_m {ℳ : Structure.{0,0,0,u} σ} (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m) :
    Theory.Models (expansion_l ℳ) theory_m := by
  intro φ h
  cases h with
  | number k =>
    rw [← Logic.Arithmetic.PA.Translation.number_image_m]
    exact (Z2.set_image_true_m ℳ _).mpr (hPA _ (.robinson (.base k)))
  | extensionality =>
    intro X Y h
    exact Subtype.ext (funext (fun n => propext (h n)))
  | set_induction =>
    rw [Formula.TrueIn, Logic.Arithmetic.Z2.set_induction_m, Formula.satisfies_forallFreeTop]
    intro X
    apply (Z2.induction_sat_m _ _).mpr
    obtain ⟨P, θ, η, hθ⟩ := X.property
    intro h
    exact induct_m hPA θ η X.val (fun n => (hθ n).symm) h.1 h.2
  | comprehension φ h =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro ν
    apply (Z2.comprehension_sat_m φ ν).mpr
    exact ⟨⟨_, section_def_m φ h ν⟩, fun _ => Iff.rfl⟩

theorem reduct_models_m {𝒩 : Structure.{0,0,0,u} τ} (h : Theory.Models 𝒩 theory_m) :
    Theory.Models (Z2.reduct_m 𝒩) Logic.Arithmetic.PA.theory_m := by
  intro φ hφ
  have p : Derives theory_m [] (Logic.Arithmetic.PA.Translation.formula_m φ) := axiom_derives_m hφ
  exact (Z2.sentence_sat_m φ).mp (p.sound h Env.empty (by intro ψ hψ; cases hψ))

end YesMetaZFC.Model.Arithmetic.ACA0
