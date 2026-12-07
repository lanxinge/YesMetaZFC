import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.PA
import YesMetaZFC.Model.Henkin.StrongCompleteness

/-! # ZFC 的算术后果与内部算术的初等等价 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
set_option autoImplicit false
universe u
local_alias "σ₀" => Logic.Arithmetic.signature_m
variable {A : Structure.{0,0,0,u} σ₀}

/-- 这里的算术后果是纯 ZFC 对真正相对化公式的推导。 -/
noncomputable def consequences_m : Theory σ₀ := fun φ => Derives PureModel.theory [] (pure_form_m φ)

theorem pure_models_consequences_m {M : Structure.{0,0,0,u} ℒ}
    (h : Theory.Models M PureModel.theory) :
    Theory.Models (reduct_m (PureZFCModels.models h)) consequences_m :=
  fun φ d => (pure_sentence_sat_m h φ).mp (d.semantically_entails M h)

/-- 固定算术模型中为真的一句算术句子可以在某个纯 ZFC 模型的数域上实现。 -/
theorem exists_true_m (hA : Theory.Models A consequences_m) {φ : Sentence σ₀}
    (hφ : φ.TrueIn A) : ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
    φ.TrueIn (reduct_m (PureZFCModels.models h)) := by
  apply Classical.byContradiction
  intro hn
  have d : consequences_m (.neg φ) := by
    apply Completeness.strong_completeness PureRosserSchedule.target
    intro M h
    exact (pure_sentence_sat_m h (.neg φ)).mpr (fun p => hn ⟨M, h, p⟩)
  exact (hA _ d) hφ

private noncomputable def truth_image_m (A : Structure.{0,0,0,u} σ₀) : Theory ℒ :=
  fun ψ => ∃ φ : Sentence σ₀, φ.TrueIn A ∧ ψ = pure_form_m φ

private theorem finite_image_m (Γ : List (Sentence ℒ))
    (hΓ : ∀ ψ ∈ Γ, Theory.union PureModel.theory (truth_image_m A) ψ) :
    ∃ Δ : List (Sentence σ₀), (∀ φ ∈ Δ, φ.TrueIn A) ∧
      ∀ ψ ∈ Γ, PureModel.theory ψ ∨ ∃ φ ∈ Δ, ψ = pure_form_m φ := by
  induction Γ with
  | nil => exact ⟨.nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons ψ Γ ih =>
    obtain_dep ⟨Δ, hΔ, hs⟩ := ih (fun ρ hr => hΓ ρ (List.mem_cons_of_mem ψ hr))
    rcases hΓ ψ List.mem_cons_self with h | ⟨φ, ht, e⟩
    · exact ⟨Δ, hΔ, fun ρ hr => (List.mem_cons.mp hr).elim
        (fun e => .inl (e.symm ▸ h)) (hs ρ)⟩
    · refine ⟨φ :: Δ, fun χ hc => (List.mem_cons.mp hc).elim (fun e => e.symm ▸ ht) (hΔ χ), ?_⟩
      intro ρ hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr ⟨φ, List.mem_cons_self, e⟩
      · exact (hs ρ hr).imp_right (fun ⟨χ, hm, e⟩ => ⟨χ, List.mem_cons_of_mem φ hm, e⟩)

/-- 用完备性同时实现原模型的整个闭句理论。 -/
theorem exists_elem_equiv_m (hA : Theory.Models A consequences_m) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
      ∀ φ : Sentence σ₀, φ.TrueIn A ↔ φ.TrueIn (reduct_m (PureZFCModels.models h)) := by
  let T := Theory.union PureModel.theory (truth_image_m A)
  have hc : Derives.Consistent T (free := []) [] := by
    intro d
    obtain ⟨p⟩ := Derives.finiteTheorySupport d
    obtain_dep ⟨Δ, hΔ, hs⟩ := finite_image_m p.sentences p.subset
    let φ := Formula.conjunctionList Δ
    have hφ : φ.TrueIn A := (Formula.satisfies_conjunctionList_iff Env.empty Δ).mpr hΔ
    obtain_dep ⟨M, hM, hφ⟩ := exists_true_m hA hφ
    have hΔ' := (Formula.satisfies_conjunctionList_iff Env.empty Δ).mp hφ
    exact p.derivation.semantically_entails M (fun ψ hp => (hs ψ hp).elim (hM ψ)
      (fun ⟨χ, hm, e⟩ => e.symm ▸ (pure_sentence_sat_m hM χ).mpr (hΔ' χ hm)))
  obtain ⟨M, hM⟩ := (Completeness.consistent_iff_exists_model PureRosserSchedule.target).mp hc
  let h : Theory.Models M PureModel.theory := fun ψ hp => hM ψ (Or.inl hp)
  have transfer (φ : Sentence σ₀) (t : φ.TrueIn A) :
      φ.TrueIn (reduct_m (PureZFCModels.models h)) :=
    (pure_sentence_sat_m h φ).mp (hM _ (.inr ⟨φ, t, rfl⟩))
  exact ⟨M, h, fun φ => ⟨transfer φ, fun t => Classical.byContradiction
    (fun hn => transfer (.neg φ) hn t)⟩⟩

theorem models_consequences_iff_m :
    Theory.Models A consequences_m ↔
      ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
        ∀ φ : Sentence σ₀, φ.TrueIn A ↔ φ.TrueIn (reduct_m (PureZFCModels.models h)) :=
  ⟨exists_elem_equiv_m, fun ⟨_, h, e⟩ φ d => (e φ).mpr (pure_models_consequences_m h φ d)⟩

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
