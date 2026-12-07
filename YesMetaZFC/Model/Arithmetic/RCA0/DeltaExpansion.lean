import YesMetaZFC.Model.Arithmetic.RCA0.DeltaElimination
import YesMetaZFC.Model.Arithmetic.ISigma1.EmptySets

/-! # Δ₁ 可定义集扩张

在满足带参数 Σ⁰₁ 归纳的原集域中，分别用正存在公式定义成员与非成员。
扩张只加入这样得到的集合，因而保留数域和原集参数，并满足 RCA₀。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {M : Structure.{0,0,0,u} σ} {C : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}}
local_alias "B" => Z2.set_structure_l M C hC

noncomputable abbrev expansion_l (M : Structure.{0,0,0,u} σ) (C : (num_l M → Prop) → Prop) (hC : Nonempty {X // C X}) :=
  Z2.set_structure_l M (Def_d (Z2.set_structure_l M C hC)) (inhabited_m (Z2.set_structure_l M C hC))

local_alias "A" => expansion_l M C hC

theorem includes_m {X : num_l M → Prop} (hX : C X) : Def_d B X := by
  let p : OpenFormula τ [N,S] := Logic.Arithmetic.Z2.mem_m (.fvar .here) (.fvar (.there .here))
  let η : Env B [] [S] := Env.empty.pushFree (show (B).Carrier S from ⟨X, hX⟩)
  exact ⟨S :: List.nil, ⟨p, .neg p, .bounded (.mem _ _), .bounded (.neg (.mem _ _))⟩, η, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

private theorem section_m {Δ : SortContext τ} (η : Env A [] Δ) :
    ∃ (P : SortContext τ) (ν : Env B [] P) (b : Params_m [] (N::P)) (f : Params_m (N::Δ) (N::P)),
      ∀ n : num_l M, Env_d (η.pushFree (show (A).Carrier N from n)) (ν.pushFree (show (B).Carrier N from n)) b f := by
  obtain_dep ⟨P, ν, f, hf⟩ := names_m (hC := hC) η.freeVal (fun i => (η.freeVal i).property)
  refine ⟨P, ν, (fun i => nomatch i), lift_m f, fun n => ⟨(fun i => nomatch i), ?_⟩⟩
  intro s i; cases i with | here => rfl | there i => exact wk_holds_m i (hf i) n

theorem models_m (h : Theory.Models B ParamInd.theory_m) : Theory.Models A theory_m := by
  intro θ ha
  cases ha with
  | number k =>
    have hk := h _ (.number k)
    rw [←Logic.Arithmetic.PA.Translation.number_image_m] at hk ⊢
    exact (Z2.set_image_true_m M _).mpr ((Z2.set_image_true_m M _).mp hk)
  | extensionality =>
    intro X Y e
    exact Subtype.ext (funext (fun n => propext (e n)))
  | induction φ hφ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    apply (Z2.induction_sat_m φ η).mpr
    intro step
    obtain_dep ⟨P, ν, b, f, ev⟩ := section_m η
    obtain_dep ⟨p, hp, ep⟩ := prefix_m (hC := hC) (hF := inhabited_m B) hφ b f
    obtain_dep ⟨q, _, hq, _, eq⟩ := internal_normal_forms_m.{u} hp
    apply Internal.induct_m h q hq ν _ _ step.1 step.2
    intro n
    exact ((eq B h _).1).trans (ep _ _ (ev n))
  | comprehension φ ψ hp hq =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η he
    have same := (Formula.satisfies_forallFreeTop η (Formula.iff φ ψ)).mp he
    obtain_dep ⟨P, ν, b, f, ev⟩ := section_m η
    obtain_dep ⟨p, hpos, ep⟩ := prefix_m (hC := hC) (hF := inhabited_m B) hp b f
    obtain_dep ⟨q, hneg, eq⟩ := prefix_m (hC := hC) (hF := inhabited_m B) hq b f
    apply (Z2.comprehension_sat_m φ η).mpr
    let X (n : num_l M) := φ.satisfies (η.pushFree (show (A).Carrier N from n))
    have hx : Def_d B X := ⟨P, ⟨p, q, hpos, hneg⟩, ν, fun n => ⟨ep _ _ (ev n),
      (eq _ _ (ev n)).trans (not_congr (same n).symm)⟩⟩
    refine ⟨⟨X, hx⟩, fun n => ?_⟩
    change X n ↔ _
    rfl

/-- 对任意一阶 IΣ₁ 模型，从唯一空集出发即得到同数域的 RCA₀ 模型。 -/
theorem of_isigma_m (h : Theory.Models M Logic.Arithmetic.ISigma1.theory_m) :
    Theory.Models (Z2.set_structure_l M (Def_d (ISigma1.EmptySets.structure_l M)) (inhabited_m (ISigma1.EmptySets.structure_l M))) theory_m :=
  models_m (ISigma1.EmptySets.models_m h)

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
