import YesMetaZFC.Model.SetTheory.Multiverse.Saturation
import YesMetaZFC.Model.SetTheory.ProjectSoundness
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.FirstOrder.Morphism
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.SetTheory.Choice

/-! # 隶属同构下的可计算饱和、模型性及可数性 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project FirstOrderSemantics
open Logic FirstOrder
universe u v
attribute [local implicit_reducible] SetTheory.signature
local_alias "s" => SetSort.set

theorem gh_sat_image_l {M : FirstOrder.Structure.{0,0,0,u} ℒ} {N : FirstOrder.Structure.{0,0,0,v} ℒ}
    (e : Str_emb M N) (onto : ∀ t, Function.Surjective (e.map t)) (S : Mv_saturated_d M) :
    Mv_saturated_d N := by
  intro Δ η p rec finite
  obtain_dep ⟨r, er⟩ := Classical.axiomOfChoice (onto s)
  let ρ : FirstOrder.Env M [] Δ := {
    boundVal := fun i => nomatch i
    freeVal := fun {t} i => by
      cases t
      exact r (η.freeVal i)
  }
  have map : ρ.map e.map = η := by
    change FirstOrder.Env.mk (fun i => e.map _ (ρ.boundVal i)) (fun i => e.map _ (ρ.freeVal i)) =
      FirstOrder.Env.mk η.boundVal η.freeVal
    rw [FirstOrder.Env.mk.injEq]
    refine ⟨?_,?_⟩
    · funext t i
      exact nomatch i
    · funext t i
      cases t
      exact er _
  have read (φ : OpenFormula ℒ (s :: Δ)) (x : M.Carrier s) :
      φ.satisfies (ρ.pushFree x) ↔ φ.satisfies (η.pushFree (e.map s x)) := by
    simpa only [FirstOrder.Env.map_pushFree, map] using e.formula_iff onto φ (ρ.pushFree x)
  obtain ⟨x, hx⟩ := S Δ ρ p rec (fun l hl => by
    obtain_dep ⟨y,hy⟩ := finite l hl
    exact ⟨r y, fun φ hm => (read φ (r y)).mpr (by rw [er y]; exact hy φ hm)⟩)
  exact ⟨e.map s x, fun φ hp => (read φ x).mp (hx φ hp)⟩

noncomputable def gh_mem_emb_m {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (e : M.Domain → N.Domain) (i : Function.Injective e) (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) :
    Str_emb (model_l M) (model_l N) where
  map _ := e
  function_eq f := nomatch f
  map_injective _ := i
  relation_iff r a := by
    cases r
    match a with
    | .cons x (.cons y .nil) => exact m x y

theorem gh_mem_sat_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (e : M.Domain → N.Domain) (i : Function.Injective e) (o : Function.Surjective e)
    (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) (S : Mv_saturated_d (model_l M)) :
    Mv_saturated_d (model_l N) :=
  gh_sat_image_l (gh_mem_emb_m e i m) (fun _ => o) S

theorem gh_mem_models_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (e : M.Domain → N.Domain) (o : Function.Surjective e)
    (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) {T : SetTheory.Theory} (Z : M.Models T) :
    N.Models T := by
  refine ⟨⟨?_⟩, fun φ hp => ?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := o x
    obtain ⟨b,rfl⟩ := o y
    exact congrArg e (Z.1.eq_of_same_members a b (fun c => (m c a).trans ((h (e c)).trans (m c b).symm)))
  · apply (SetTheory.Structure.satisfiesSentence_iff N φ).mpr
    intro f
    obtain ⟨a⟩ := M.nonempty
    let ρ : SetTheory.Env M 0 := ⟨Fin.elim0, fun _ => a⟩
    exact (Formula.closed_env_l φ.formula φ.freeClosed (funext (fun i => Fin.elim0 i))).mp
      ((formula_image_l e o m φ.formula ρ).mp ((SetTheory.Structure.satisfiesSentence_iff M φ).mp (Z.2 φ hp) ρ.free))

theorem gh_mem_inv_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (e : M.Domain → N.Domain) (i : Function.Injective e) (o : Function.Surjective e)
    (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) :
    ∃ r : N.Domain → M.Domain, Function.Injective r ∧ Function.Surjective r ∧
      ∀ x y, N.mem x y ↔ M.mem (r x) (r y) := by
  obtain_dep ⟨r,hr⟩ := Classical.axiomOfChoice o
  exact ⟨r,fun x y h => (hr x).symm.trans ((congrArg e h).trans (hr y)),
    fun x => ⟨e x,i (hr (e x))⟩,fun x y => by rw [m (r x) (r y),hr x,hr y]⟩

theorem gh_mem_models_inv_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (e : M.Domain → N.Domain) (i : Function.Injective e) (o : Function.Surjective e)
    (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) {T : SetTheory.Theory} (Z : N.Models T) :
    M.Models T := by
  obtain_dep ⟨r,_,o,m⟩ := gh_mem_inv_l e i o m
  exact gh_mem_models_l r o m Z

theorem gh_reduct_zfc_l (M : FirstOrder.Structure.{0,0,0,u} ℒ) (Z : Theory.Models M (fo_theory ZFC)) :
    (reduct M).Models ZFC := by
  have ax := Z (fo_sentence Axioms.extensionality) ⟨_, .zf .extensionality, rfl⟩
  exact (models_iff (ℳ := M) ⟨ax⟩ ZFC).mp Z

theorem gh_reduct_sat_l (M : FirstOrder.Structure.{0,0,0,u} ℒ) (S : Mv_saturated_d M) :
    Mv_saturated_d (model_l (reduct M)) := by
  let e (t : (ℒ).SortSymbol) : M.Carrier t → (model_l (reduct M)).Carrier t := by cases t; exact id
  let j : Str_emb M (model_l (reduct M)) :=
    ⟨⟨e,fun f => nomatch f⟩, fun t => by cases t; exact fun _ _ h => h, fun r a => by
      cases r
      match a with | .cons x (.cons y .nil) => exact Iff.rfl⟩
  exact gh_sat_image_l j (fun t => by cases t; exact fun x => ⟨x,rfl⟩) S

theorem gh_enum_of_inj_l {A : Type u} {B : Type v} (a : Nonempty A) (e : A → B)
    (inj : Function.Injective e) (cnt : ∃ f : Nat → B, Function.Surjective f) :
    ∃ f : Nat → A, Function.Surjective f := by
  obtain ⟨a⟩ := a
  obtain_dep ⟨f,hf⟩ := cnt
  have choose n : ∃ b : A, ∀ c, e c = f n → b = c := by
    by_cases h : ∃ c, e c = f n
    · obtain_dep ⟨c,hc⟩ := h
      exact ⟨c, fun x hx => inj (hc.trans hx.symm)⟩
    · exact ⟨a, fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain_dep ⟨g,hg⟩ := Classical.axiomOfChoice choose
  exact ⟨g, fun x => (hf (e x)).elim fun n hn => ⟨n,hg n x hn.symm⟩⟩

end YesMetaZFC.SetTheory.Multiverse
