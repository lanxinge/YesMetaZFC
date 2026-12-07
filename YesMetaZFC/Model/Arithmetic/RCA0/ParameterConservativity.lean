import YesMetaZFC.Model.Arithmetic.RCA0.DeltaMinimality
import YesMetaZFC.Model.Arithmetic.Z2.ExtensionalDomain
import YesMetaZFC.Model.Arithmetic.Z2.Completeness

/-! # RCA₀ 对带集参数的算术矩阵的保守性

弱理论含 Robinson 数公理、带混合参数的 Σ⁰₁ 归纳及集合外延性。
其任意模型可嵌入同数域的 RCA₀ 模型；这使含集参数及集合相等的算术公式保真。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Parameters
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.ACA0 (arith_m)
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "Ext" => Logic.Arithmetic.Z2.extensionality_m

noncomputable abbrev theory_m : Theory τ := Theory.insert Ext ParamInd.theory_m

theorem rca_extends_m : Theory.Extends Logic.Arithmetic.RCA0.theory_m theory_m := by
  rintro θ (rfl | h)
  · exact .extensionality
  · exact ParamInd.rca_extends_m h

theorem extension_m {L : Structure.{0,0,0,u} τ} (h : Theory.Models L theory_m) :
    ∃ (A : Structure.{0,0,0,u} τ) (e : Str_emb L A), Function.Surjective (e.map N) ∧ Theory.Models A Logic.Arithmetic.RCA0.theory_m := by
  obtain ⟨hex, hi⟩ := Theory.models_insert.mp h
  let i := Z2.ExtensionalDomain.embedding_l L hex
  have old := (i.models_iff (Z2.ExtensionalDomain.surjective_m L hex) ParamInd.theory_m).mp hi
  let j := Z2.set_inclusion_l (Z2.reduct_m L) (hC := Z2.ExtensionalDomain.inhabited_m L)
    (hD := Delta.inhabited_m (Z2.ExtensionalDomain.structure_l L)) (fun _ hx => Delta.includes_m hx)
  exact ⟨_, j.comp i, (fun n => ⟨n, rfl⟩), Delta.models_m old⟩

private theorem discharge_m {Δ : SortContext τ} {Γ : Context τ Δ} {φ : OpenFormula τ Δ}
    (hyp : ∀ ψ ∈ Γ, arith_m ψ) (hφ : arith_m φ) : arith_m (Context.discharge Γ φ) := by
  induction Γ generalizing φ with
  | nil => exact hφ
  | cons ψ Γ ih =>
    exact ih (fun χ hc => hyp χ (List.mem_cons_of_mem _ hc)) (Bool.and_eq_true_iff.mpr ⟨hyp ψ (by simp), hφ⟩)

/-- 有限的局部算术假设与结论均可含自由集参数。 -/
theorem conservative_m {Δ : SortContext τ} {Γ : Context τ Δ} {φ : OpenFormula τ Δ}
    (hyp : ∀ ψ ∈ Γ, arith_m ψ) (hφ : arith_m φ) :
    Derives Logic.Arithmetic.RCA0.theory_m Γ φ ↔ Derives theory_m Γ φ := by
  refine ⟨fun h => ?_, fun h => h.theory_weaken rca_extends_m⟩
  let ψ := Context.discharge Γ φ
  have hp : Derives Logic.Arithmetic.RCA0.theory_m [] ψ := h
  change Derives theory_m [] ψ
  apply Automation.SemanticTransfer.derives_open_m (Automation.SyntaxNatCoding.schedule Z2.Completeness.coding_m)
  intro L hL η
  obtain_dep ⟨A, e, num, ha⟩ := extension_m hL
  exact (ACA0.absolute_m e num ψ (discharge_m hyp hφ) η).mpr (hp.sound ha _ (by intro χ hc; cases hc))

/-- Π¹₁ 闭句以带任意有限数、集自由槽的算术矩阵作全称闭合。 -/
theorem universal_m {Δ : SortContext τ} {φ : OpenFormula τ Δ} (hφ : arith_m φ) :
    Derives Logic.Arithmetic.RCA0.theory_m [] (Metatheory.Formula.forall_close φ) ↔
      Derives theory_m [] (Metatheory.Formula.forall_close φ) := by
  refine ⟨fun h => ?_, fun h => h.theory_weaken rca_extends_m⟩
  exact Metatheory.Derives.forall_close_of_derives
    ((conservative_m (fun _ hc => by cases hc) hφ).mp (Metatheory.Derives.forall_close_open φ h))

end YesMetaZFC.Model.Arithmetic.RCA0.Parameters
