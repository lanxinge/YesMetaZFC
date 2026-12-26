import YesMetaZFC.Model.SetTheory.ProjectElementary
import YesMetaZFC.Model.ReducedProduct.Los
import YesMetaZFC.SetTheory.Filter.Tarski
open scoped YesMetaZFC.Tactic.Slim

/-! # 带固定有限赋值的紧致性

以全部有限要求列表为指标，取包含各条要求所在锥的超滤。逐坐标赋值
由同一商映射送到约化积，故保留同一组参数上的全部公式。这里的选择
发生在 Lean 的模型元理论中，不向任何因子模型添加选择公理。
-/
namespace YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
open Logic.FirstOrder
universe u

theoremₛ list_cone_ultra_l (A : Type) :
    ∃ U : Filter (List A), U.IsUltrafilter ∧ ∀ a, U.sets (fun s => a ∈ s) := by
  let F : Filter (List A) := {
    sets := fun P => ∃ t : List A, ∀ s, (∀ a ∈ t, a ∈ s) → P s
    univ_mem := ⟨[],fun _ _ => trivial⟩
    upward := by
      rintro p q ⟨t,h⟩ sub
      exact ⟨t,fun s ts => sub (h s ts)⟩
    inter_mem := by
      rintro p q ⟨t,h⟩ ⟨v,k⟩
      exact ⟨t ++ v,fun s inc => ⟨h s (fun a ha => inc a (List.mem_append.mpr (Or.inl ha))),
        k s (fun a ha => inc a (List.mem_append.mpr (Or.inr ha)))⟩⟩ }
  have proper : F.Proper := fun ⟨t,h⟩ => h t (fun _ hx => hx)
  obtain ⟨U,hu,ext⟩ := Filter.tarski_filter_extension_l F proper
  exact ⟨U,hu,fun a => ext _ ⟨[a],fun _ h => h a (by simp)⟩⟩

/-- 项目语言的变因子 Łoś 传输。赋值不必为空，输出与因子在同一 universe。 -/
theoremₛ project_product_l {I : Type} (U : Filter I) (hu : U.IsUltrafilter)
    {T : SetTheory.Theory} {n} (M : I → SetTheory.Structure.{u}) (h : ∀ i, (M i).Models T)
    (ρ : ∀ i, SetTheory.Env (M i) n) :
    ∃ N : SetTheory.Structure.{u}, N.Models T ∧ ∃ η : SetTheory.Env N n,
      ∀ φ : Project.Formula 1 n, φ.FreeClosed →
        (Project.Formula.satisfies η φ ↔ U.sets (fun i => Project.Formula.satisfies (ρ i) φ)) := by
  let F := fun i => model_l (M i)
  have ne : ReducedProduct.Nonempty_m F := fun _ =>
    ⟨fun i => Classical.choice (M i).nonempty⟩
  have wit : ReducedProduct.Witness_m F U ne := ReducedProduct.witness_of_choice_m F U (fun _ _ k => Classical.axiomOfChoice k) ne
  let D := ReducedProduct.structure_m F U ne
  have closed (σ : Logic.FirstOrder.Sentence ℒ) (hs : ∀ i, σ.TrueIn (F i)) : σ.TrueIn D := by
    have los := ReducedProduct.los_m F U ne hu wit σ Env.empty
    simp only [Env.map_empty] at los
    exact los.mpr (U.upward U.univ_mem (fun i _ => hs i))
  have ext : Extensional (reduct D) := extensional_iff_l.mp
    (closed _ fun i => (extensional_iff_l (M := F i)).mpr (h i).1)
  have theory : (reduct D).Models T := (models_iff ext T).mp fun σ hs =>
    closed σ (fun i => model_models_l (h i) σ hs)
  let q : SetTheory.Env (reduct (ReducedProduct.product_m F ne)) n :=
    ⟨fun a i => (ρ i).bound a,fun a i => (ρ i).free a⟩
  let r := native_env_l q
  let k := ReducedProduct.quotient_m F U ne
  let η := projectEnv (r.map k.map) (fun a => k.map _ (q.free a))
  refine ⟨reduct D,theory,η,fun φ hc => ?_⟩
  have los := ReducedProduct.los_m F U ne hu wit (fo_formula φ hc) r
  refine (formula_correct ext φ hc (r.map k.map) _).symm.trans (los.trans (U.pointwise_l ?_))
  intro i
  let p := ReducedProduct.projection_m F ne i
  have eq : projectEnv (r.map p.map) (ρ i).free = ρ i := by
    exact congrArg (fun b => (⟨b,(ρ i).free⟩ : SetTheory.Env (M i) n))
      (funext fun a => congrArg (fun v => v i) (native_bound_l (ℳ := ReducedProduct.product_m F ne) q.bound a))
  have corr := formula_correct (ℳ := F i) (h i).1 φ hc (r.map p.map) (ρ i).free
  rw [eq] at corr
  exact corr

theoremₛ finite_omit_l {A : Type} {T : SetTheory.Theory} {n}
    (φ : A → Project.Formula 1 n) (hc : ∀ a, (φ a).FreeClosed)
    (omitAll : ∀ M : SetTheory.Structure.{u}, M.Models T →
      ∀ ρ : SetTheory.Env M n, (∀ a, Project.Formula.satisfies ρ (φ a)) → False) :
    ∃ t : List A, ∀ M : SetTheory.Structure.{u}, M.Models T →
      ∀ ρ : SetTheory.Env M n, (∀ a ∈ t, Project.Formula.satisfies ρ (φ a)) → False := by
  apply Classical.byContradiction
  intro fail
  have sat (s : List A) : ∃ v : Σ M : SetTheory.Structure.{u}, SetTheory.Env M n,
      v.1.Models T ∧ ∀ a ∈ s, Project.Formula.satisfies v.2 (φ a) := by
    apply Classical.byContradiction
    intro no
    exact fail ⟨s,fun M h ρ all => no ⟨⟨M,ρ⟩,h,all⟩⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice sat
  obtain ⟨U,ultra,cone⟩ := list_cone_ultra_l A
  obtain ⟨N,z,η,los⟩ := project_product_l U ultra (fun i => (v i).1) (fun i => (hv i).1) (fun i => (v i).2)
  exact omitAll N z η fun a => (los (φ a) (hc a)).mpr (U.upward (cone a) fun i hi => (hv i).2 a hi)

end YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
