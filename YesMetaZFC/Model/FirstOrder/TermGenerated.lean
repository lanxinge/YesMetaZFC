import YesMetaZFC.Model.FirstOrder.Elementary

/-! # 闭项生成结构上的初等嵌入

每个参数若有闭项名称，有限参数环境即可同时以闭项代入。此时已有的结构嵌入
为初等嵌入，当且仅当两侧有相同的闭句真理论；无需为整个载体选择命名函数。
-/
namespace YesMetaZFC.Logic.FirstOrder.Str_emb
universe u v w x y
variable {σ : Signature.{u,v,w}} {M : Structure.{u,v,w,x} σ} {B : Structure.{u,v,w,y} σ}
set_option autoImplicit false

private theorem name_assignment_m (names : ∀ s (a : M.Carrier s), ∃ t : OpenTerm σ [] s, t.eval Env.empty = a)
    {Γ : SortContext σ} (v : Assignment M Γ) :
    ∃ k : VariableSubstitution σ Γ [] [], ∀ {s} (i : Variable Γ s), (k i).eval (Env.empty (M := M)) = v i := by
  induction Γ with
  | nil => exact ⟨VariableSubstitution.empty, fun i => nomatch i⟩
  | cons s Γ ih =>
    obtain ⟨t, ht⟩ := names s (v .here)
    obtain ⟨k, hk⟩ := ih (fun i => v (.there i))
    refine ⟨VariableSubstitution.cons t k, ?_⟩
    intro r i; cases i with | here => exact ht | there i => exact hk i

theorem elementary_iff_sentences_m (e : Str_emb M B)
    (names : ∀ s (a : M.Carrier s), ∃ t : OpenTerm σ [] s, t.eval Env.empty = a) :
    e.Elementary_m ↔ ∀ θ : Sentence σ, θ.TrueIn M ↔ θ.TrueIn B := by
  refine ⟨fun h θ => by simpa only [Formula.TrueIn, Env.map_empty] using h θ Env.empty, ?_⟩
  intro truth Γ Δ φ η
  obtain ⟨b, hb⟩ := name_assignment_m names η.boundVal
  obtain ⟨f, hf⟩ := name_assignment_m names η.freeVal
  let sub : Substitution σ Γ Δ [] [] := .map b f
  have l : (Env.empty (M := M)).pullback sub = η := Env.ext hb hf
  have ev {s} (t : OpenTerm σ [] s) : t.eval (Env.empty (M := B)) = e.map s (t.eval Env.empty) := by
    simpa only [Env.map_empty] using (e.toFn_map.term_eval_eq Env.empty t).symm
  have r : (Env.empty (M := B)).pullback sub = η.map e.map := Env.ext
    (fun i => (ev _).trans (congrArg (e.map _) (hb i))) (fun i => (ev _).trans (congrArg (e.map _) (hf i)))
  have left := Formula.satisfies_substitute (Env.empty (M := M)) sub φ
  have right := Formula.satisfies_substitute (Env.empty (M := B)) sub φ
  rw [l] at left
  rw [r] at right
  exact left.symm.trans ((truth _).trans right)

end YesMetaZFC.Logic.FirstOrder.Str_emb
