import YesMetaZFC.Model.Arithmetic.PA.Scott.Language
import YesMetaZFC.Model.Arithmetic.Numeral

/-! # 一元算术类型的可数实现

给变量加入一个新常量。扩张理论同时保留原结构的一阶真理论和该常量应满足
的公式；每个有限片段都能用原结构中的一个数解释该常量。Henkin 见证给出可数模型。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Types
open Logic FirstOrder Logic.Arithmetic Scott
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
noncomputable abbrev Unary_m := OpenFormula σ [N]

private noncomputable def named_m (p : Unary_m) : Sentence (fin_l 1) :=
  (base_l.fm p).instantiateFreeTop (const_tm (0 : Fin 1))

private theorem named_sat_m (B : Structure.{0,0,0,u} (fin_l 1)) (p : Unary_m) :
    (named_m p).TrueIn B ↔ p.satisfies ((Env.empty (M := base_l.red B)).pushFree (const_val B (0 : Fin 1))) := by
  rw [Formula.TrueIn, named_m, Formula.satisfies_instantiateFreeTop]
  let a : num_l (base_l.red B) := const_val B (0 : Fin 1)
  let ρ : Env (base_l.red B) [] [N] := Env.empty.pushFree a
  have eq : base_l.env (M := B) ρ = (Env.empty (M := B)).pushFree (show B.Carrier N from a) := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases v with | here => rfl | there v => cases v
  change (base_l.fm p).satisfies ((Env.empty (M := B)).pushFree (show B.Carrier N from a)) ↔ p.satisfies ρ
  rw [←eq]
  exact (base_l (K := Fin 1)).sat_m ρ p

private theorem named_expand_m (M : Structure.{0,0,0,u} σ) (a : num_l M) (p : Unary_m) :
    (named_m p).TrueIn (base_expand_l M (fun _ : Fin 1 => a)) ↔ p.satisfies (Env.empty.pushFree a) := by
  apply (named_sat_m _ _).trans
  let B := base_expand_l M (fun _ : Fin 1 => a)
  let e : Str_emb M (base_l.red B) := {
    map := fun _ x => x
    map_injective := fun _ _ _ h => h
    relation_iff := fun r => nomatch r
    function_eq := fun f ts => (congrArg (M.funcInterp f) (Values.map_id ts)).symm }
  exact (e.formula_iff (fun _ y => ⟨y, rfl⟩) p ((Env.empty (M := M)).pushFree a)).symm

variable (M : Structure.{0,0,0,u} σ) (P : Unary_m → Prop)

noncomputable def Finite_d : Prop :=
  ∀ l : List Unary_m, (∀ p ∈ l, P p) → ∃ a : num_l M, ∀ p ∈ l, p.satisfies (Env.empty.pushFree a)

/-- 自然数编号的类型只需实现每个有限初段。 -/
theorem finite_instances_m (p : Nat → Unary_m) (hit : ∀ k, ∃ a : num_l M,
    ∀ i < k, (p i).satisfies (Env.empty.pushFree a)) : Finite_d M (fun φ => ∃ i, φ = p i) := by
  intro l hl
  have bound : ∃ k, ∀ φ ∈ l, ∃ i < k, φ = p i := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons φ l ih =>
      obtain_dep ⟨j, ej⟩ := hl φ List.mem_cons_self
      obtain_dep ⟨k, hk⟩ := ih (fun θ h => hl θ (List.mem_cons_of_mem _ h))
      refine ⟨max (j+1) k, fun θ h => ?_⟩
      rcases List.mem_cons.mp h with rfl | ht
      · exact ⟨j, Nat.le_max_left _ _, ej⟩
      · obtain_dep ⟨i, hi, ei⟩ := hk θ ht
        exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _), ei⟩
  obtain_dep ⟨k, hk⟩ := bound
  obtain_dep ⟨a, ha⟩ := hit k
  exact ⟨a, fun θ ht => by obtain ⟨i, hi, rfl⟩ := hk θ ht; exact ha i hi⟩

private noncomputable def base_d (θ : Sentence (fin_l 1)) : Prop :=
  ∃ φ : Sentence σ, φ.TrueIn M ∧ base_l.fm φ = θ

private noncomputable def theory_d (θ : Sentence (fin_l 1)) : Prop := base_d M θ ∨ ∃ p, P p ∧ named_m p = θ

/-- 从有限公理支撑中分离有限多个类型要求，保留原语言真句。 -/
private theorem requests_m (l : List (Sentence (fin_l 1))) (h : ∀ θ ∈ l, theory_d M P θ) :
    ∃ q : List Unary_m, (∀ p ∈ q, P p) ∧ ∀ θ ∈ l, base_d M θ ∨ ∃ p ∈ q, named_m p = θ := by
  induction l with
  | nil => exact ⟨([] : List Unary_m), by simp, by simp⟩
  | cons θ l ih =>
    obtain_dep ⟨q, hq, cover⟩ := ih (fun φ hφ => h φ (List.mem_cons_of_mem _ hφ))
    rcases h θ List.mem_cons_self with ground | ⟨p, hp, ep⟩
    · refine ⟨q, hq, fun φ hφ => ?_⟩
      rcases List.mem_cons.mp hφ with rfl | e
      · exact .inl ground
      · exact cover φ e
    · refine ⟨p::q, fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ hp) (hq t), fun φ hφ => ?_⟩
      rcases List.mem_cons.mp hφ with rfl | e
      · exact .inr ⟨p, List.mem_cons_self, ep⟩
      · exact (cover φ e).imp_right (fun ⟨t, ht, et⟩ => ⟨t, List.mem_cons_of_mem _ ht, et⟩)

theorem realize_m (hf : Finite_d M P) :
    ∃ B : Structure.{0,0,0,0} σ, (∃ E : Nat → num_l B, Function.Surjective E) ∧
      (∀ φ : Sentence σ, φ.TrueIn B ↔ φ.TrueIn M) ∧
      ∃ b : num_l B, ∀ p, P p → p.satisfies (Env.empty.pushFree b) := by
  have con : Derives.Consistent (theory_d M P) (free := []) [] := by
    intro bad
    obtain ⟨s⟩ := Derives.finiteTheorySupport bad
    obtain_dep ⟨q, hq, cover⟩ := requests_m M P s.sentences s.subset
    obtain_dep ⟨a, hit⟩ := hf q hq
    let L := base_expand_l M (fun _ : Fin 1 => a)
    have model : Theory.Models L (fun θ => θ ∈ s.sentences) := by
      intro θ hθ
      rcases cover θ hθ with ⟨φ, truth, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [base_l.true_m, base_expand_red_m]
        exact truth
      · exact (named_expand_m M a p).mpr (hit p hp)
    exact s.derivation.sound model Env.empty (by intro χ hχ; cases hχ)
  obtain_dep ⟨B, hb, E, enum⟩ := enumerated_model_m (Logic.Arithmetic.Effective.const_m 1) con
  have transfer (φ : Sentence σ) (h : φ.TrueIn M) : φ.TrueIn (base_l.red B) :=
    (base_l.true_m B φ).mp (hb _ (.inl ⟨φ, h, rfl⟩))
  refine ⟨base_l.red B, ⟨E, enum⟩, fun φ => ⟨fun h => ?_, transfer φ⟩, const_val B 0,
    fun p hp => (named_sat_m B p).mp (hb _ (.inr ⟨p, hp, rfl⟩))⟩
  by_cases truth : φ.TrueIn M
  · exact truth
  · exact False.elim (transfer (.neg φ) truth h)

end YesMetaZFC.Model.Arithmetic.PA.Types
