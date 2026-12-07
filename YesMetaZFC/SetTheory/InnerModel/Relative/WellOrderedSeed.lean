import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.HOD.BracketChoice
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters

/-! # 以内部可良序传递集生成的模型满足选择公理 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 若整个模型由可良序的传递种子生成，则每个集合遗传地由序数和同一个固定参数定义。 -/
theorem la_wellordered_seed_choice_l {S μ f : M.Domain} (hS : M.TransitiveSet S)
    (oμ : M.IsOrdinal μ) (inj : M.IsSetInjectionFromTo I f S μ)
    (all : ∀ x, La_d S x) : M.SatisfiesSentence Axioms.choice := by
  obtain_dep ⟨A,pair⟩ := (I).total S f
  obtain_dep ⟨oS,ofn⟩ := ob_pair_components_l Z A (ob_parameter_l Z A) pair
  have member y (hy : M.mem y S) : Ob_d A y := by
    obtain_dep ⟨α,aμ,ya⟩ := inj.1.2.2 y hy
    let ρ : Env M 2 := ⟨Fin.cases α (fun _ => f),fun _ => f⟩
    let φ : UnarySchema 2 := {code := closedₛ Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2)}
    exact ob_closed_l Z A φ ρ (Fin.cases (ob_ordinal_l Z A (oμ.mem aμ)) (fun _ => ofn)) (fun x => by
      simp only [schema_eval, φ, Formula.satisfies_orderedPairMem_iff I]
      exact ⟨fun xa => inj.2 x y α xa ya,fun eq => eq.symm ▸ ya⟩)
  obtain_dep ⟨T,insert⟩ := KP.exists_insert K S S
  have seed : Hb_d A S := ⟨T,fun x hx y hy => (insert y).mpr (Or.inl
    (((insert x).mp hx).elim (fun xS => hS x xS y hy) (fun eq => eq ▸ hy))),
    (insert S).mpr (Or.inr rfl),fun x hx =>
      oa_bracket_l.mpr (((insert x).mp hx).elim (member x) (fun eq => eq.symm ▸ oS))⟩
  let H := hb_model_l Z A
  let v : H.Domain → M.Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf a y : M.mem y (v a) ↔ ∃ b, H.mem b a ∧ v b = y :=
    ⟨fun hy => ⟨⟨y,ha_trans_l a.property hy⟩,hy,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  have native : H.Models KPi := ZF.models_kpi_l (hb_model_zf_l Z A)
  have hered x : Hb_d A x := by
    obtain_dep ⟨α,Y,lev,hx⟩ := all x
    let t : H.Domain := ⟨S,seed⟩
    let a : H.Domain := ⟨α,ha_ordinal_l Z false A lev.1⟩
    obtain ⟨Y₀,hY₀⟩ := ja_value_exists_l (M := H) t native a
    have out := ja_value_image_l (M := H) (N := M) Subtype.val vi vf (S := t) (α := a) (Y := Y₀) hY₀
    have eq : Y₀.val = Y := ja_value_unique_l (M := M) S (ZF.models_kpi_l Z)
      (a := α) (X := Y₀.val) (Y := Y) out lev.2
    exact ha_trans_l Y₀.property (eq.symm ▸ hx)
  rw [Structure.satisfiesSentence_iff]
  intro g
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff,
    Formula.extensionalNe, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq Z.1, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  intro X hX
  obtain_dep ⟨C,_,choose⟩ := hb_choice_set_l Z (hered X) hX.1 hX.2
  exact ⟨C,choose⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
