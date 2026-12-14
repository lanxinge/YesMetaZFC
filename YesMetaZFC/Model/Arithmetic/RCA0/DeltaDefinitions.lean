import YesMetaZFC.Model.Arithmetic.RCA0.DeltaMinimality
import YesMetaZFC.Model.Arithmetic.Z2.NumberParameters

/-! # 最小模型的集域正好是一阶 Δ₁ 可定义集

纯数 Σ₁ 定义允许任意有限参数。集合及其补集可分别用不同的参数和公式定义；
在模型内用自由上下文合并它们。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
local_alias "N₂" => Logic.Arithmetic.Z2.sort_m.num

noncomputable def Sigma_d (M : Structure.{0,0,0,u} σ) (X : num_l M → Prop) : Prop :=
  ∃ (P : SortContext σ) (p : OpenFormula σ (N :: P)) (ν : Env M [] P),
    Logic.Arithmetic.ISigma1.Sigma1_m p ∧ ∀ n, p.satisfies (ν.pushFree n) ↔ X n

private noncomputable def Side_d (L : Structure.{0,0,0,u} τ) (X : Z2.num_l L → Prop) : Prop :=
  ∃ (P : SortContext τ) (p : OpenFormula τ (N₂ :: P)) (ν : Env L [] P), Positive_m p ∧ ∀ n, p.satisfies (ν.pushFree n) ↔ X n

private theoremₛ sides_m {L : Structure.{0,0,0,u} τ} {X : Z2.num_l L → Prop} :
    Def_d L X ↔ Side_d L X ∧ Side_d L (fun n => ¬ X n) := by
  constructor
  · rintro ⟨P, c, η, hc⟩
    exact ⟨⟨P, c.pos, η, c.pos_m, fun n => (hc n).1⟩, ⟨P, c.neg, η, c.neg_m, fun n => (hc n).2⟩⟩
  · rintro ⟨⟨P, p, η, hp, ep⟩, ⟨Q, q, ν, hq, eq⟩⟩
    obtain_dep ⟨R, a, i, j, hi, hj⟩ := Env.merge_m η ν
    refine ⟨R, ⟨p.renameFree (VariableRenaming.lift i), q.renameFree (VariableRenaming.lift j),
      hp.rename_free_m _, hq.rename_free_m _⟩, a, fun n => ?_⟩
    exact ⟨(Env.predicate_rename_m i η a hi p n).trans (ep n), (Env.predicate_rename_m j ν a hj q n).trans (eq n)⟩

variable {M : Structure.{0,0,0,u} σ} {X : num_l M → Prop}
local_alias "L" => ISigma1.EmptySets.structure_l M

private theoremₛ image_m {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}} (h : Sigma_d M X) :
    Side_d (Z2.set_structure_l M C hC) X := by
  obtain_dep ⟨P, p, η, hp, ep⟩ := h
  obtain ⟨ν, eq⟩ := Z2.set_section_m (hC := hC) p η
  exact ⟨_, _, ν, sigma_positive_m hp, fun n => (eq n).trans (ep n)⟩

private theoremₛ erase_m (h : Theory.Models M Logic.Arithmetic.ISigma1.theory_m) (d : Side_d L X) : Sigma_d M X := by
  obtain_dep ⟨P, p, η, hp, ep⟩ := d
  obtain_dep ⟨q, _, hq, _, eq⟩ := internal_normal_forms_m.{u} hp
  obtain_dep ⟨a, ν, ha, ea⟩ := ISigma1.EmptySets.section_m hq η
  exact ⟨_, a, ν, ha, fun n => (ea n).trans (((eq L (ISigma1.EmptySets.models_m h) _).1).trans (ep n))⟩

theoremₛ first_order_iff_m (h : Theory.Models M Logic.Arithmetic.ISigma1.theory_m) :
    Def_d L X ↔ Sigma_d M X ∧ Sigma_d M (fun n => ¬ X n) :=
  sides_m.trans ⟨fun d => ⟨erase_m h d.1, erase_m h d.2⟩, fun d => ⟨image_m d.1, image_m d.2⟩⟩

/-- 任何同数域 RCA₀ 集族含有每个带有限纯数参数的 Δ₁ 定义集。 -/
theoremₛ first_order_least_m {C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}
    (h : Theory.Models (Z2.set_structure_l M C hC) theory_m) (pos : Sigma_d M X) (neg : Sigma_d M (fun n => ¬ X n)) : C X :=
  closed_m h (sides_m.mpr ⟨image_m pos, image_m neg⟩)

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
