import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification
import YesMetaZFC.Model.Arithmetic.ACA0.GeneratedSets
import YesMetaZFC.Model.Arithmetic.PA.Scott.Cover

/-! # 可数 WKL₀ 扩张与 Π¹₁ 闭句的 ω 模型有效性

一列实数可同时放入可数 Scott 集。即使原集域不可数，反驳算术矩阵也只用到
有限个集参数；在新模型中重赋这些参数，算术公式的真值保持。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle PA.Scott
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {F : (Nat → Bool) → Prop} {Δ : SortContext τ}

/-- 任意可数实数族可扩张为同一标准数域上的可数 WKL₀ 模型。 -/
theorem countable_extension_m (hc : countable_d F) :
    ∃ (G : (Nat → Bool) → Prop) (hG : ∃ X, G X), countable_d G ∧ Theory.Models (omega_l hG) Logic.Arithmetic.WKL0.theory_m ∧
      ∀ X, F X → G X := by
  obtain ⟨E, enum⟩ := hc
  obtain_dep ⟨G, hg, count, cover⟩ := countable_cover_m (fun n => (E n).val)
  refine ⟨G, hg.inhabited_m, count, (omega_wkl_iff_m _).mpr hg, fun X hx => ?_⟩
  obtain ⟨n, en⟩ := enum ⟨X, hx⟩
  have same : (E n).val = X := congrArg Subtype.val en
  exact same ▸ cover n

private theorem parameter_codes_m (hF : ∃ X, F X) (v : Assignment (omega_l hF) Δ) :
    ∃ R : Nat → Nat → Bool, ∀ i : Variable Δ S, ∃ k, ∀ n, (v i).val n ↔ R k n = true := by
  induction Δ with
  | nil => exact ⟨fun _ _ => false, fun i => nomatch i⟩
  | cons s Δ ih =>
    obtain ⟨R, e⟩ := ih (fun i => v (.there i))
    cases s with
    | num =>
      refine ⟨R, fun i => ?_⟩
      cases i with | there i => exact e i
    | set =>
      obtain_dep ⟨X, _, ex⟩ := (v .here).property
      let T : Nat → Nat → Bool | 0 => X | k+1 => R k
      refine ⟨T, fun i => ?_⟩
      cases i with
      | here => exact ⟨0, ex⟩
      | there i => obtain ⟨k, hk⟩ := e i; exact ⟨k+1, hk⟩

/-- 只转移一个有限环境就可同时保留该环境下全部算术公式。 -/
theorem countable_parameters_m (hF : ∃ X, F X) (η : Env (omega_l hF) [] Δ) :
    ∃ (G : (Nat → Bool) → Prop) (hG : ∃ X, G X), countable_d G ∧ Theory.Models (omega_l hG) Logic.Arithmetic.WKL0.theory_m ∧
      ∃ ν : Env (omega_l hG) [] Δ, ∀ φ : OpenFormula τ Δ, Logic.Arithmetic.ACA0.arith_m φ →
        (φ.satisfies η ↔ φ.satisfies ν) := by
  obtain ⟨R, e⟩ := parameter_codes_m hF η.freeVal
  obtain_dep ⟨G, hg, count, cover⟩ := countable_cover_m R
  have ok (i : Variable Δ S) : Family_d G (η.freeVal i).val := by
    obtain ⟨k, ek⟩ := e i
    exact ⟨R k, cover k, ek⟩
  exact_pack ⟨G, hg.inhabited_m, count, (omega_wkl_iff_m _).mpr hg,
    Z2.reassign_l standard_m (hD := hg.toIdeal_d.nonempty_m) η ok,
    fun φ hφ => ACA0.Generated.reassign_iff_m (hD := hg.toIdeal_d.nonempty_m) η ok φ hφ⟩

/-- 有限混合参数的算术矩阵取全称闭包后，在 RCA₀ 全部 ω 模型和 WKL₀ 可数 ω 模型上等效。 -/
theorem pi11_omega_iff_m (φ : OpenFormula τ Δ) (hφ : Logic.Arithmetic.ACA0.arith_m φ) :
    (∀ (F : (Nat → Bool) → Prop) (hF : ∃ X, F X), Theory.Models (omega_l hF) Logic.Arithmetic.RCA0.theory_m →
      (Metatheory.Formula.forall_close φ).TrueIn (omega_l hF)) ↔
    (∀ (G : (Nat → Bool) → Prop) (hG : ∃ X, G X), countable_d G → Theory.Models (omega_l hG) Logic.Arithmetic.WKL0.theory_m →
      (Metatheory.Formula.forall_close φ).TrueIn (omega_l hG)) := by
  refine ⟨fun all G hG _ hw => all G hG (fun θ hθ => hw θ (.inr hθ)), ?_⟩
  intro all F hF _
  apply (Automation.ModelClosure.forall_close_iff _).mpr
  intro η
  obtain_dep ⟨G, hG, hc, hw, ν, eq⟩ := countable_parameters_m hF η
  exact (eq φ hφ).mpr ((Automation.ModelClosure.forall_close_iff _).mp (all G hG hc hw) ν)

end YesMetaZFC.Model.Arithmetic.RCA0
