import YesMetaZFC.Model.Arithmetic.ACA0.GeneratedSets
import YesMetaZFC.Model.Arithmetic.ACA0.Minimality
import YesMetaZFC.Model.Arithmetic.Z2.Standard
import YesMetaZFC.Model.Arithmetic.Standard

/-! # ACA₀ 的最小带参扩张

在任意数域上，只要指定集合已能共存于某个 ACA₀ 扩张，逐公式生成的集域便是
其中最小的扩张。在标准数域上任意谓词族都可作种子；空种子恢复原有 PA 可定义集。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Generated
open Logic FirstOrder Logic.Arithmetic.ACA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {M : Structure.{0,0,0,u} σ} {A C : (num_l M → Prop) → Prop} {hC : Nonempty {P // C P}}

theorem models_of_m (host : Theory.Models (Z2.set_structure_l M C hC) theory_m) (inc : ∀ P, A P → C P) :
    Theory.Models (structure_l M A) theory_m := by
  intro θ h
  cases h with
  | number k =>
    have hn := host _ (.number k)
    rw [← Logic.Arithmetic.PA.Translation.number_image_m, Z2.set_image_true_m] at hn
    rw [← Logic.Arithmetic.PA.Translation.number_image_m]
    exact (Z2.set_image_true_m M _).mpr hn
  | extensionality =>
    intro X Y e
    exact Subtype.ext (funext (fun n => propext (e n)))
  | set_induction =>
    have large := host _ .set_induction
    rw [Formula.TrueIn, Logic.Arithmetic.Z2.set_induction_m, Formula.satisfies_forallFreeTop] at large ⊢
    intro X
    let Y : Z2.set_l (Z2.set_structure_l M C hC) := ⟨X.val, least_m (collect_of_model_m host) inc X.property⟩
    apply (Z2.induction_sat_m _ _).mpr
    exact (Z2.induction_sat_m _ _).mp (large Y)
  | comprehension φ hp =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    apply (Z2.comprehension_sat_m φ η).mpr
    exact ⟨⟨_, closed_m M A φ hp η⟩, fun _ => Iff.rfl⟩

/-- 指定集族可扩张的充要条件由生成结构本身给出。 -/
theorem models_iff_m (M : Structure.{0,0,0,u} σ) (A : (num_l M → Prop) → Prop) :
    Theory.Models (structure_l M A) theory_m ↔
    ∃ (C : (num_l M → Prop) → Prop) (hC : Nonempty {P // C P}),
      (∀ P, A P → C P) ∧ Theory.Models (Z2.set_structure_l M C hC) theory_m :=
  ⟨fun h => ⟨Gen_d M A, nonempty_m M A, fun _ hp => .seed hp, h⟩, fun ⟨_, _, inc, host⟩ => models_of_m host inc⟩

/-- 全谓词集族的额外真值证明在标准模型中只构成一个子类型包装。 -/
private noncomputable def full_iso_l : Str_iso (full_l standard_m) Z2.standard_m where
  map | .num, n => n | .set, P => P.val
  inverse | .num, n => n | .set, P => ⟨P, trivial⟩
  map_injective | .num => fun _ _ h => h | .set => fun _ _ h => Subtype.ext h
  left_inv | .num, _ | .set, _ => rfl
  right_inv | .num, _ | .set, _ => rfl
  relation_iff | .mem, .cons _ (.cons _ .nil) => Iff.rfl
  function_eq
    | .zero, .nil | .succ, .cons _ .nil
    | .add, .cons _ (.cons _ .nil) | .mul, .cons _ (.cons _ .nil) => rfl

/-- 任意大小的指定数集族在标准自然数上都具有最小 ACA₀ 扩张。 -/
theorem omega_models_m (A : (Nat → Prop) → Prop) : Theory.Models (structure_l standard_m A) theory_m := by
  have host : Theory.Models (full_l standard_m) theory_m :=
    (full_iso_l.toStr_emb.models_iff full_iso_l.surjective _).mpr (fun φ h => Z2.models_m φ (z2_extends_m h))
  exact models_of_m host (fun _ _ => trivial)

theorem definable_in_m (host : Theory.Models (Z2.set_structure_l M C hC) theory_m) {P : num_l M → Prop}
    (hp : Def_d M P) : C P := by
  let L := Z2.set_structure_l M C hC
  let e : Str_iso M (Z2.reduct_m L) := Z2.set_reduct_iso_l M
  obtain_dep ⟨Δ, φ, η, ep⟩ := hp
  have hd : Def_d (Z2.reduct_m L) P := by
    refine ⟨Δ, φ, η.map e.map, fun n => (ep n).trans ?_⟩
    apply (e.toStr_emb.formula_iff e.surjective φ (η.pushFree n)).trans
    exact Iff.of_eq (congrArg (fun ρ => φ.satisfies ρ) (Env.map_pushFree e.map η n))
  obtain_dep ⟨Y, hy, _⟩ := ACA0.least_m host (show Z2.set_l (expansion_l (Z2.reduct_m L)) from ⟨P, hd⟩)
  have same : Y.val = P := funext (fun n => propext (hy n))
  exact same ▸ Y.property

theorem empty_seed_iff_m (hPA : Theory.Models M Logic.Arithmetic.PA.theory_m) (P : num_l M → Prop) :
    Gen_d M (fun _ => False) P ↔ Def_d M P := by
  have cov : ∀ p, False → Def_d M p := fun _ => False.elim
  have host := ACA0.models_m hPA
  exact ⟨least_m (collect_of_model_m host) cov, definable_in_m (models_of_m host cov)⟩

end YesMetaZFC.Model.Arithmetic.ACA0.Generated
