import YesMetaZFC.Model.SetTheory.Multiverse.ObserverCertificate

/-! # 保持有限参数的饱和观察者

先取自然数超幂，再取包含指定对角像的可数可计算饱和初等壳。
标记参数的公式在小图背景及观察者中有同一真值。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project FirstOrderSemantics Internal Model.SmallGraph
open Logic FirstOrder
universe u v

def Gh_points_d (H : SetTheory.Structure.{u}) (N : SetTheory.Structure.{v}) {n}
    (a : Fin n → H.Domain) (b : Fin n → N.Domain) : Prop :=
  ∀ (φ : Definitional.Project.Formula 1 n), φ.FreeClosed → ∀ x y,
    φ.satisfies (⟨a,x⟩ : SetTheory.Env H n) ↔ φ.satisfies (⟨b,y⟩ : SetTheory.Env N n)

private theorem gh_reduct_pe_l {M : FirstOrder.Structure.{0,0,0,u} ℒ}
    {N : FirstOrder.Structure.{0,0,0,v} ℒ} (j : Str_emb M N) (elem : j.Elementary_m)
    (hM : Extensional (reduct M)) (hN : Extensional (reduct N)) :
    Pe_d (M := reduct M) (N := reduct N) (j.map .set) := by
  intro n φ cl ρ
  let ν := native_env_l (ℳ := M) ρ
  let f := fun i => j.map .set (ρ.free i)
  have a := formula_correct hM φ cl ν ρ.free
  have b := formula_correct hN φ cl (ν.map j.map) f
  have h : projectEnv (ν.map j.map) f = image_env_l (N := reduct N) (j.map .set) ρ := by
    exact congrArg (fun g => (⟨g,f⟩ : SetTheory.Env (reduct N) n)) (funext fun i =>
      congrArg (j.map .set) (native_bound_l (ℳ := M) ρ.bound i))
  rw [show projectEnv ν ρ.free = ρ from project_native_l ρ] at a
  rw [h] at b
  exact a.symm.trans ((elem (fo_formula φ cl) ν).trans b)

theorem gh_sg_pointed_observer_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {n : Nat} (a : Fin n → SG_set.{u}) :
    ∃ N : (gh_sg_m hw).world_m, Gh_family_d (gh_sg_m hw) N.code ∧
      ∃ b : Fin n → N.native_l.Domain, Gh_points_d sg_structure N.native_l a b := by
  let H := sg_structure.{u}
  let M := model_l H
  have Z : Theory.Models M (fo_theory ZFC) := model_models_l sg_project_zfc
  obtain ⟨U,hU,tail⟩ := Ultrapower.tail_ultrafilter_l
  let P := Ultrapower.structure_m M U
  let j := Ultrapower.diagonal_m M U hU.1
  have e : j.Elementary_m := Ultrapower.diagonal_elementary_m M U hU (Ultrapower.choice_witness_l M U)
  have PZ := (j.elementary_models_iff_m e (fo_theory ZFC)).mp Z
  let f (k : Nat) : P.Carrier .set := if h : k < n then j.map .set (a ⟨k,h⟩) else j.map .set w
  obtain ⟨A,elem,seed,sat,cnt⟩ := gh_countable_hull_l P (gh_power_saturated_l M hU tail) f
  let A₀ := A.structure_m
  have AZ := gh_reduct_zfc_l A₀ ((A.models_iff_m elem (fo_theory ZFC)).mpr PZ)
  obtain ⟨N,g,gi,go,gm,_⟩ := gh_sg_encode_l hw (reduct A₀) cnt
  have NZ := gh_mem_models_l g go gm AZ
  have h : Gh_family_d (gh_sg_m hw) N.code := ⟨N,rfl,gh_zfc_wf_l SG_set.mem_wf N NZ,
    gh_mem_sat_l g gi go gm (gh_reduct_sat_l A₀ sat),by
      obtain ⟨c,hc⟩ := cnt
      exact ⟨g ∘ c,go.comp hc⟩⟩
  let b (i : Fin n) : (reduct A₀).Domain := ⟨j.map .set (a i),by
    simpa only [f,dite_eq_left i.isLt] using seed i.val⟩
  refine ⟨N,h,g ∘ b,fun φ cl x y => ?_⟩
  let ρ : SetTheory.Env H n := ⟨a,x⟩
  obtain ⟨v⟩ := (reduct A₀).nonempty
  let τ : SetTheory.Env (reduct A₀) n := ⟨b,fun _ => v⟩
  have Pext := (gh_reduct_zfc_l P PZ).1
  have E₁ := gh_reduct_pe_l j e sg_project_zfc.1 Pext φ cl ρ
  have E₂ := gh_reduct_pe_l A.incl_m elem AZ.1 Pext φ cl τ
  have E₃ := formula_image_l g go gm φ τ
  have E₄ := Formula.closed_env_l φ cl
    (ρ := image_env_l (N := reduct P) (j.map .set) ρ)
    (η := image_env_l (N := reduct P) (A.incl_m.map .set) τ) rfl
  have E₅ := Formula.closed_env_l φ cl (ρ := image_env_l (N := N.native_l) g τ)
    (η := ⟨g ∘ b,y⟩) rfl
  exact E₁.trans (E₄.trans (E₂.symm.trans (E₃.trans E₅)))

end YesMetaZFC.SetTheory.Multiverse
