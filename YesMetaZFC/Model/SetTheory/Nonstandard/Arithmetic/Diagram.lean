import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Consequences
import YesMetaZFC.Model.FirstOrder.Elementary
import YesMetaZFC.Model.Henkin.DenseCompletion
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.NamedForm
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.TypeSyntax
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.ReducedProofTree
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.NatPairing
import YesMetaZFC.Model.ZFC.Pure.PureSentenceTransfer

/-! # 有名算术参数的初等图与内部数域的同构

有限组算术约束由同一个存在闭包实现，Henkin 完备性据此实现整个初等图。
要得到满射，逐项决定新名字是否属于 ω，属于 ω 的名字须与一个源模型名字相等。
反证类型的实现保证每个有限阶段均能作出这样的决定。
-/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open HenkinSignature
open Automation.ModelClosure (valuesOfAssignment)
open Automation.RelationalTranslation (templateEnv mapValues openFormula openFormula_correct)
open Arithmetic (num_l zero_l)
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
  Automation.RelationalTranslation.Expansion.model
universe u v
local notation "σ₀" => Logic.Arithmetic.signature_m
local notation "Hℒ" => HSignature ℒ

private noncomputable def ctx_n : Nat → SortContext σ₀
  | 0 => []
  | n + 1 => .num :: ctx_n n

private noncomputable def num_v {n : Nat} (i : Nat) (h : i < n) :
    Variable (ctx_n n) Logic.Arithmetic.sort_m.num :=
  match n, i with
  | 0, _ => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0 => .here
  | _n + 1, i + 1 => .there (num_v i (Nat.lt_of_succ_lt_succ h))

private theorem index_num_v {n i : Nat} (h : i < n) :
    (num_v i h).index = i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ h))

private theorem idx_lt {α : Type} {Γ : List α} {s : α} (v : Variable Γ s) :
    v.index < Γ.length := by
  induction v with
  | here => exact Nat.zero_lt_succ _
  | there v ih => exact Nat.succ_lt_succ ih

private theorem ctx_n_length (n : Nat) : (ctx_n n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private noncomputable def ar_val {A : Structure.{0,0,0,u} σ₀} {Γ : SortContext σ₀}
    (p : Nat → num_l A) {s : Logic.Arithmetic.sort_m} (v : Variable Γ s) : A.Carrier s :=
  match s with | .num => p v.index

private noncomputable def ar_env {A : Structure.{0,0,0,u} σ₀} {Γ : SortContext σ₀}
    (p : Nat → num_l A) : Env A [] Γ :=
  ⟨Assignment.empty, ar_val p⟩

private noncomputable def ps_env {M : Structure.{0,0,0,u} ℒ} {Γ : SortContext ℒ}
    (p : Nat → PureModel.Carrier M) : Env M [] Γ :=
  ⟨Assignment.empty, fun {s} v => match s with | .set => p v.index⟩

private theorem ps_env_one {M : Structure.{0,0,0,u} ℒ} (a : PureModel.Carrier M) :
    ps_env (M := M) (fun _ => a) = templateEnv (.cons a .nil) := by
  apply Env.ext
  · intro s v; cases v
  · intro s v; cases v with | here => rfl | there v => cases v

private noncomputable def ext_v {n m : Nat} (h : n ≤ m) {s : Logic.Arithmetic.sort_m}
    (v : Variable (ctx_n n) s) : Variable (ctx_n m) s := by
  cases s
  have hv : v.index < n := (congrArg (fun k => v.index < k) (ctx_n_length n)).mp (idx_lt v)
  exact num_v v.index (Nat.lt_of_lt_of_le hv h)

private theorem ext_sat {A : Structure.{0,0,0,u} σ₀} {n m : Nat} (h : n ≤ m)
    (p : Nat → num_l A) (φ : OpenFormula σ₀ (ctx_n n)) :
    (φ.renameFree (ext_v h)).satisfies (ar_env p) ↔ φ.satisfies (ar_env p) := by
  change (φ.rename (.map VariableRenaming.id (ext_v h))).satisfies (ar_env p) ↔ _
  rw [Formula.satisfies_rename]
  have e : (ar_env p).pullbackRenaming (.map VariableRenaming.id (ext_v h)) = ar_env p := by
    apply Env.ext
    · intro s v; cases v
    · intro s v
      cases s
      change p (num_v v.index _).index = p v.index
      exact congrArg p (index_num_v _)
  rw [e]

private noncomputable def close_ex : {n : Nat} → OpenFormula σ₀ (ctx_n n) → Sentence σ₀
  | 0, φ => φ
  | _ + 1, φ => close_ex (φ.existsFreeTop .num)

private theorem close_ex_sat {A : Structure.{0,0,0,u} σ₀} {n : Nat}
    (φ : OpenFormula σ₀ (ctx_n n)) :
    (close_ex φ).TrueIn A ↔ ∃ p : Nat → num_l A, φ.satisfies (ar_env p) := by
  induction n with
  | zero =>
    have e (p : Nat → num_l A) : (ar_env p : Env A [] []) = Env.empty := by
      apply Env.ext <;> intro s v <;> cases v
    change φ.satisfies Env.empty ↔ _
    exact ⟨fun h => ⟨fun _ => zero_l A, (congrArg (fun η => φ.satisfies η) (e _)).mpr h⟩,
      fun ⟨p, h⟩ => (congrArg (fun η => φ.satisfies η) (e p)).mp h⟩
  | succ n ih =>
    rw [close_ex, ih]
    constructor
    · rintro ⟨p, h⟩
      obtain_dep ⟨x, hx⟩ := (Formula.satisfies_existsFreeTop (ar_env p) φ).mp h
      refine ⟨(fun | 0 => x | i + 1 => p i), ?_⟩
      have e : (ar_env p : Env A [] (ctx_n n)).pushFree x =
          ar_env (fun | 0 => x | i + 1 => p i) := by
        apply Env.ext
        · intro s v; cases v
        · intro s v; cases v with | here => rfl | there v => cases s; rfl
      exact e ▸ hx
    · rintro ⟨p, h⟩
      refine ⟨fun i => p (i + 1), (Formula.satisfies_existsFreeTop _ φ).mpr ⟨p 0, ?_⟩⟩
      have e : (ar_env (fun i => p (i + 1)) : Env A [] (ctx_n n)).pushFree (p 0) =
          ar_env p := by
        apply Env.ext
        · intro s v; cases v
        · intro s v; cases v with | here => rfl | there v => cases s; rfl
      exact e.symm ▸ h

private noncomputable def src_nat : OpenFormula Nonlogical.BasicSetTheory.signature [.set] :=
  omega_guard_m (.fvar .here)

private noncomputable def ps_nat : OpenFormula ℒ [_root_.YesMetaZFC.SetTheory.SetSort.set] :=
  openFormula PureCompletedStage.interpretation src_nat

private theorem ps_nat_sat {M : Structure.{0,0,0,u} ℒ}
    (h : Theory.Models M PureModel.theory) (a : PureModel.Carrier M) :
    ps_nat.satisfies (templateEnv (.cons a .nil)) ↔
      PureFinalArithmetic.mem (PureFinalTransfer.E h).model a
        (PureFinalArithmetic.w (PureFinalTransfer.E h).model) :=
  openFormula_correct (PureCompletedStage.expansion h) (PureCompletedStage.realizes h) src_nat (.cons a .nil)

private theorem ps_ar_env {M : Structure.{0,0,0,u} ℒ}
    (h : Theory.Models M PureModel.theory) (n : Nat)
    (p : Nat → num_l (reduct_m (PureZFCModels.models h))) :
    templateEnv (mapValues PureCompletedStage.interpretation
      (vals_m (valuesOfAssignment (ar_env (Γ := ctx_n n) p).freeVal))) =
      ps_env (fun i => (p i).val) := by
  induction n generalizing p with
  | zero => apply Env.ext <;> intro s v <;> cases v
  | succ n ih =>
    have e := ih (fun i => p (i + 1))
    apply Env.ext
    · intro s v; cases v
    · intro s v
      cases v with
      | here => rfl
      | there v => exact congrArg (fun a => a.freeVal v) e

private noncomputable def name_tm (i : Nat) : Term Hℒ [] [] _root_.YesMetaZFC.SetTheory.SetSort.set :=
  Term.app (σ := Hℒ) (.witness .set i) .nil

private noncomputable def named_m {Γ : SortContext ℒ} (k : Nat → Nat) (φ : OpenFormula ℒ Γ) : Sentence Hℒ :=
  (liftFormula φ).substituteFree (fun {s} v => match s with | .set => name_tm (k v.index))

private noncomputable def name_val (M : Structure.{0,0,0,u} Hℒ) (i : Nat) : PureModel.Carrier (henkinReduct M) :=
  M.funcInterp (.witness .set i) .nil

private theorem named_sat {M : Structure.{0,0,0,u} Hℒ} {Γ : SortContext ℒ}
    (k : Nat → Nat) (φ : OpenFormula ℒ Γ) :
    (named_m k φ).TrueIn M ↔ φ.satisfies (ps_env (fun i => name_val M (k i))) := by
  change (Formula.satisfies Env.empty (_ : Sentence Hℒ)) ↔ _
  unfold named_m
  rw [Formula.satisfies_substituteFree, satisfies_liftFormula]
  apply Iff.of_eq
  congr 1
  apply Env.ext
  · intro s v; cases v
  · intro s v; cases s; rfl

private noncomputable def named_exp (M : Structure.{0,0,0,u} ℒ) (p : Nat → PureModel.Carrier M) :
    Structure.{0,0,0,u} Hℒ where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp f := match f with
    | .base f => nomatch f
    | .witness s i => match s with | .set => fun _ => p i
  relInterp := M.relInterp

private noncomputable def named_emb (M : Structure.{0,0,0,u} ℒ) (p : Nat → PureModel.Carrier M) :
    Str_emb M (henkinReduct (named_exp M p)) where
  map _ a := a
  function_eq f := nomatch f
  relation_iff r a := by
    change M.relInterp r a ↔ M.relInterp r (a.map (fun _ x => x))
    rw [Values.map_id]
  map_injective _ _ _ h := h

private theorem named_exp_sat {M : Structure.{0,0,0,u} ℒ} {Γ : SortContext ℒ}
    (p : Nat → PureModel.Carrier M) (k : Nat → Nat) (φ : OpenFormula ℒ Γ) :
    (named_m k φ).TrueIn (named_exp M p) ↔ φ.satisfies (ps_env (fun i => p (k i))) := by
  apply (named_sat k φ).trans
  have e := (named_emb M p).formula_iff (fun _ a => ⟨a, rfl⟩) φ
    (ps_env (fun i => p (k i)))
  have eq : (ps_env (Γ := Γ) (fun i => p (k i))).map (named_emb M p).map =
      ps_env (fun i => name_val (named_exp M p) (k i)) := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases s; rfl
  exact (eq ▸ e).symm

private theorem named_nat {M : Structure.{0,0,0,u} Hℒ}
    (h : Theory.Models (henkinReduct M) PureModel.theory) (i : Nat) :
    (named_m (fun _ => i) ps_nat).TrueIn M ↔
      PureFinalArithmetic.mem (PureFinalTransfer.E h).model (name_val M i)
        (PureFinalArithmetic.w (PureFinalTransfer.E h).model) := by
  apply (named_sat (fun _ => i) ps_nat).trans
  rw [ps_env_one]
  exact ps_nat_sat h _

private structure Fact {A : Structure.{0,0,0,u} σ₀} (p : Nat → num_l A) where
  n : Nat
  body : OpenFormula σ₀ (ctx_n n)
  holds : body.satisfies (ar_env p)

private theorem bound_facts {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A}
    (F : List (Fact p)) : ∃ n, ∀ f ∈ F, f.n ≤ n := by
  induction F with
  | nil => exact ⟨0, (fun _ h => nomatch h)⟩
  | cons f F ih =>
    obtain_dep ⟨n, h⟩ := ih
    refine ⟨max f.n n, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h g hg) (Nat.le_max_right _ _)

private noncomputable def facts_m {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A} {n : Nat}
    (F : List (Fact p)) (hn : ∀ f ∈ F, f.n ≤ n) : OpenFormula σ₀ (ctx_n n) :=
  Formula.conjunctionList (F.attach.map (fun f => f.val.body.renameFree (ext_v (hn f.val f.property))))

private theorem facts_sat_m {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A} {n : Nat}
    (F : List (Fact p)) (hn : ∀ f ∈ F, f.n ≤ n) {D : Structure.{0,0,0,v} σ₀} (q : Nat → num_l D) :
    (facts_m F hn).satisfies (ar_env q) ↔ ∀ f ∈ F, f.body.satisfies (ar_env q) := by
  apply (Formula.satisfies_conjunctionList_iff _ _).trans
  constructor
  · intro t f hf
    exact (ext_sat (hn f hf) q f.body).mp
      (t _ (List.mem_map.mpr ⟨⟨f,hf⟩, List.mem_attach _ _,rfl⟩))
  · intro t ψ hψ
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hψ
    exact (ext_sat (hn f.val f.property) q f.val.body).mpr (t f.val f.property)

/-- 有限组有名约束共用一组见证，包括同一个名字的重复出现。 -/
private theorem realize_facts {A : Structure.{0,0,0,u} σ₀} (hA : Theory.Models A consequences_m)
    {p : Nat → num_l A} (F : List (Fact p)) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory)
      (q : Nat → num_l (reduct_m (PureZFCModels.models h))),
      ∀ f ∈ F, f.body.satisfies (ar_env q) := by
  obtain_dep ⟨n, hn⟩ := bound_facts F
  have sat := (facts_sat_m F hn p).mpr (fun f _ => f.holds)
  obtain_dep ⟨M, h, hφ⟩ := exists_true_m hA ((close_ex_sat _).mpr ⟨p, sat⟩)
  obtain_dep ⟨q, hq⟩ := (close_ex_sat (facts_m F hn)).mp hφ
  exact ⟨M, h, q, (facts_sat_m F hn q).mp hq⟩

private noncomputable def diagram_m {A : Structure.{0,0,0,u} σ₀} (p : Nat → num_l A) : Theory Hℒ :=
  fun ψ => liftTheory PureModel.theory ψ ∨ (∃ i, ψ = named_m (fun _ => i) ps_nat) ∨
    ∃ f : Fact p, ψ = named_m id (pure_form_m f.body)

private theorem diagram_finite {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A}
    (Γ : List (Sentence Hℒ)) (hΓ : ∀ ψ ∈ Γ, diagram_m p ψ) :
    ∃ F : List (Fact p), ∀ ψ ∈ Γ, liftTheory PureModel.theory ψ ∨
       (∃ i, ψ = named_m (fun _ => i) ps_nat) ∨
       ∃ f ∈ F, ψ = named_m id (pure_form_m f.body) := by
  induction Γ with
  | nil => exact ⟨.nil, (fun _ h => nomatch h)⟩
  | cons ψ Γ ih =>
    obtain_dep ⟨F, hF⟩ := ih (fun χ h => hΓ χ (List.mem_cons_of_mem ψ h))
    rcases hΓ ψ List.mem_cons_self with hp | ht | ⟨f, e⟩
    · exact ⟨F, fun χ h => (List.mem_cons.mp h).elim (fun e => .inl (e.symm ▸ hp)) (hF χ)⟩
    · exact ⟨F, fun χ h => (List.mem_cons.mp h).elim (fun e => .inr (.inl (e.symm ▸ ht))) (hF χ)⟩
    · refine ⟨f :: F, ?_⟩
      intro χ h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.inr ⟨f, List.mem_cons_self, e⟩)
      · exact (hF χ h).imp_right (fun t => t.imp_right
          (fun ⟨g, h, e⟩ => ⟨g, List.mem_cons_of_mem f h, e⟩))

private theorem fragment_true_m {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A}
    {M : Structure.{0,0,0,0} ℒ} (h : Theory.Models M PureModel.theory)
    (q : Nat → num_l (reduct_m (PureZFCModels.models h))) {F : List (Fact p)}
    (hq : ∀ f ∈ F, f.body.satisfies (ar_env q)) {χ : Sentence Hℒ}
    (hs : liftTheory PureModel.theory χ ∨ (∃ i, χ = named_m (fun _ => i) ps_nat) ∨
      ∃ f ∈ F, χ = named_m id (pure_form_m f.body)) :
    χ.TrueIn (named_exp M (fun i => (q i).val)) := by
  let r (i : Nat) : PureModel.Carrier M := (q i).val
  rcases hs with ht | ⟨i, rfl⟩ | ⟨f, hf, rfl⟩
  · obtain ⟨ψ, hψ, rfl⟩ := ht
    exact (trueIn_liftFormula ψ).mpr
      (((named_emb M r).models_iff (fun _ a => ⟨a, rfl⟩) _).mp h ψ hψ)
  · apply (named_exp_sat r (fun _ => i) ps_nat).mpr
    exact (congrArg (fun ρ => ps_nat.satisfies ρ) (ps_env_one (r i))).mpr
      ((ps_nat_sat h _).mpr (q i).property)
  · apply (named_exp_sat r id (pure_form_m f.body)).mpr
    exact ps_ar_env h f.n q ▸ (pure_form_sat_m h f.body _).mpr (hq f hf)

private theorem diagram_consistent {A : Structure.{0,0,0,u} σ₀}
    (hA : Theory.Models A consequences_m) (p : Nat → num_l A) :
    Derives.Consistent (diagram_m p) (free := []) [] := by
  intro d
  obtain ⟨s⟩ := Derives.finiteTheorySupport d
  obtain_dep ⟨F, hF⟩ := diagram_finite s.sentences s.subset
  obtain_dep ⟨M, h, q, hq⟩ := realize_facts hA F
  exact s.derivation.semantically_entails _ (fun χ hc => fragment_true_m h q hq (hF χ hc))

private theorem from_diagram_m {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A}
    {B : Structure.{0,0,0,0} Hℒ} (hB : Theory.Models B (diagram_m p)) :
    ∃ (h : Theory.Models (henkinReduct B) PureModel.theory)
      (q : Nat → num_l (reduct_m (PureZFCModels.models h))),
        (∀ i, (q i).val = name_val B i) ∧
        ∀ n (φ : OpenFormula σ₀ (ctx_n n)), φ.satisfies (ar_env p) ↔ φ.satisfies (ar_env q) := by
  let h : Theory.Models (henkinReduct B) PureModel.theory :=
    models_henkinReduct (fun χ hc => hB χ (.inl hc))
  let q (i : Nat) : num_l (reduct_m (PureZFCModels.models h)) :=
    ⟨name_val B i, (named_nat h i).mp (hB _ (.inr (.inl ⟨i, rfl⟩)))⟩
  have read (n : Nat) (φ : OpenFormula σ₀ (ctx_n n)) (t : φ.satisfies (ar_env p)) :
      φ.satisfies (ar_env q) := by
    apply (pure_form_sat_m h φ _).mp
    rw [ps_ar_env h n q]
    exact (named_sat id (pure_form_m φ)).mp (hB _ (.inr (.inr ⟨⟨n, φ, t⟩, rfl⟩)))
  exact ⟨h, q, fun _ => rfl, fun n φ => ⟨read n φ, fun t => Classical.byContradiction
    (fun hn => read n (.neg φ) hn t)⟩⟩

/-- 保持有名参数的全部算术公式，参数序列可以枚举整个给定模型。 -/
private theorem realize_diagram {A : Structure.{0,0,0,u} σ₀}
    (hA : Theory.Models A consequences_m) (p : Nat → num_l A) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory)
      (q : Nat → num_l (reduct_m (PureZFCModels.models h))),
        ∀ n (φ : OpenFormula σ₀ (ctx_n n)), φ.satisfies (ar_env p) ↔ φ.satisfies (ar_env q) := by
  classical
  obtain_dep ⟨B, hB⟩ := (Completeness.consistent_iff_exists_model
    (Automation.SyntaxNatCoding.schedule PureRosserSchedule.targetSymbols.henkin)).mp
      (diagram_consistent hA p)
  obtain_dep ⟨h, q, _, hq⟩ := from_diagram_m hB
  exact ⟨henkinReduct B, h, q, hq⟩

private theorem bound_indices {Γ : SortContext σ₀}
    (f : ∀ {s}, Variable Γ s → Nat) : ∃ n, ∀ {s} (v : Variable Γ s), f v < n := by
  induction Γ with
  | nil => exact ⟨0, fun v => nomatch v⟩
  | cons s Γ ih =>
    obtain_dep ⟨n, hn⟩ := ih (fun v => f (.there v))
    refine ⟨max (f .here + 1) n, ?_⟩
    intro t v
    cases v with
    | here => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    | there v => exact Nat.lt_of_lt_of_le (hn v) (Nat.le_max_right _ _)

private noncomputable def index_val {A : Structure.{0,0,0,u} σ₀} (i : num_l A → Nat)
    {s : Logic.Arithmetic.sort_m} (a : A.Carrier s) : Nat :=
  match s with | .num => i a

private noncomputable def indexed_map {A : Structure.{0,0,0,u} σ₀} {B : Structure.{0,0,0,0} σ₀}
    (i : num_l A → Nat) (q : Nat → num_l B) (s : Logic.Arithmetic.sort_m)
    (a : A.Carrier s) : B.Carrier s :=
  match s with | .num => q (i a)

private theorem indexed_sat {A : Structure.{0,0,0,u} σ₀} {B : Structure.{0,0,0,0} σ₀}
    {p : Nat → num_l A} {q : Nat → num_l B} (i : num_l A → Nat) (hi : ∀ a, p (i a) = a)
    (h : ∀ n (ψ : OpenFormula σ₀ (ctx_n n)), ψ.satisfies (ar_env p) ↔ ψ.satisfies (ar_env q))
    {Γ Δ : SortContext σ₀} (φ : Formula σ₀ Γ Δ) (ρ : Env A Γ Δ) :
    φ.satisfies ρ ↔ φ.satisfies (ρ.map (indexed_map i q)) := by
  let b {s} (v : Variable Γ s) := index_val i (ρ.boundVal v)
  let f {s} (v : Variable Δ s) := index_val i (ρ.freeVal v)
  obtain_dep ⟨j, hj⟩ := bound_indices @b
  obtain_dep ⟨k, hk⟩ := bound_indices @f
  let n := max j k
  let u {s} (v : Variable Γ s) : Term σ₀ [] (ctx_n n) s := by
    cases s
    exact .fvar (num_v (b v) (Nat.lt_of_lt_of_le (hj v) (Nat.le_max_left _ _)))
  let v {s} (a : Variable Δ s) : Term σ₀ [] (ctx_n n) s := by
    cases s
    exact .fvar (num_v (f a) (Nat.lt_of_lt_of_le (hk a) (Nat.le_max_right _ _)))
  let S : Substitution σ₀ Γ Δ [] (ctx_n n) := .map @u @v
  have h₁ : (ar_env p).pullback S = ρ := by
    apply Env.ext
    · intro s a
      cases s
      change p (num_v (b a) _).index = ρ.boundVal a
      rw [index_num_v]; exact hi _
    · intro s a
      cases s
      change p (num_v (f a) _).index = ρ.freeVal a
      rw [index_num_v]; exact hi _
  have h₂ : (ar_env q).pullback S = ρ.map (indexed_map i q) := by
    apply Env.ext
    · intro s a
      cases s
      change q (num_v (b a) _).index = q (b a)
      rw [index_num_v]
    · intro s a
      cases s
      change q (num_v (f a) _).index = q (f a)
      rw [index_num_v]
  have s₁ := Formula.satisfies_substitute (ar_env p) S φ
  have s₂ := Formula.satisfies_substitute (ar_env q) S φ
  rw [h₁] at s₁
  rw [h₂] at s₂
  exact s₁.symm.trans ((h n (φ.substitute S)).trans s₂)

private noncomputable def embedding_of_sat {A : Structure.{0,0,0,u} σ₀} {B : Structure.{0,0,0,0} σ₀}
    (g : ∀ s, A.Carrier s → B.Carrier s)
    (h : ∀ {Γ Δ} (φ : Formula σ₀ Γ Δ) (ρ : Env A Γ Δ),
      φ.satisfies ρ ↔ φ.satisfies (ρ.map g)) : Str_emb A B where
  map := g
  function_eq f a := by
    open Logic.Arithmetic in
    cases f with
    | zero =>
      cases a
      exact (h (.equal (.fvar .here) zero_m) (Env.empty.pushFree (zero_l A))).mp rfl
    | succ =>
      cases a with | cons a t =>
        cases t
        exact (h (.equal (.fvar .here) (succ_m (.fvar (.there .here))))
          ((Env.empty.pushFree a).pushFree (Arithmetic.succ_l a))).mp rfl
    | add =>
      cases a with | cons a t => cases t with | cons b t =>
        cases t
        exact (h (.equal (.fvar .here) (add_m (.fvar (.there .here)) (.fvar (.there (.there .here)))))
          (((Env.empty.pushFree b).pushFree a).pushFree (Arithmetic.add_l a b))).mp rfl
    | mul =>
      cases a with | cons a t => cases t with | cons b t =>
        cases t
        exact (h (.equal (.fvar .here) (mul_m (.fvar (.there .here)) (.fvar (.there (.there .here)))))
          (((Env.empty.pushFree b).pushFree a).pushFree (Arithmetic.mul_l a b))).mp rfl
  map_injective s a b e :=
    (h (.equal (.fvar .here) (.fvar (.there .here))) ((Env.empty.pushFree b).pushFree a)).mpr e
  relation_iff r := nomatch r

/-- 可数表示的逆索引只负责选定名字，初等嵌入直接读出模型中这些名字的值。 -/
theorem exists_elem_emb_m {A : Structure.{0,0,0,u} σ₀} (hA : Theory.Models A consequences_m)
    (p : Nat → num_l A) (i : num_l A → Nat) (hi : ∀ a, p (i a) = a) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory)
      (e : Str_emb A (reduct_m (PureZFCModels.models h))), e.Elementary_m := by
  obtain_dep ⟨M, h, q, hq⟩ := realize_diagram hA p
  have hs {Γ Δ} (φ : Formula σ₀ Γ Δ) (ρ : Env A Γ Δ) :
      φ.satisfies ρ ↔ φ.satisfies (ρ.map (indexed_map i q)) := indexed_sat i hi hq φ ρ
  exact ⟨M, h, embedding_of_sat (indexed_map i q) hs, hs⟩

/-! ## 保数域的 Henkin 候选 -/
open Completeness.Henkin
local notation "Kℒ" => HSignature Hℒ

private noncomputable abbrev setS := _root_.YesMetaZFC.SetTheory.SetSort.set
private noncomputable abbrev NamedTerm := Term Kℒ [] [] setS

private noncomputable def omega_tm_m (t : NamedTerm) : Sentence Kℒ :=
  (liftFormula (liftFormula ps_nat)).instantiateFreeTop t

private noncomputable def old_tm_m (i : Nat) : NamedTerm := liftTerm (name_tm i)
private noncomputable def new_tm_m (i : Nat) : NamedTerm := witnessTerm (σ := Hℒ) setS i

private theorem named_term_cases {s : (Kℒ).SortSymbol} (t : Term Kℒ [] [] s) :
    (∃ i, t = liftTerm (witnessTerm (σ := ℒ) s i)) ∨
      ∃ i, t = witnessTerm (σ := Hℒ) s i := by
  match t with
  | .bvar v | .fvar v => exact nomatch v
  | .app f v =>
    cases f with
    | base f =>
      cases f with
      | base f => cases f
      | witness s i => cases s; cases v; exact .inl ⟨i, rfl⟩
    | witness s i => cases s; cases v; exact .inr ⟨i, rfl⟩

private theorem omega_tm_sat_m {C : Structure.{0,0,0,0} Kℒ}
    (h : Theory.Models (henkinReduct (henkinReduct C)) PureModel.theory) (t : NamedTerm) :
    (omega_tm_m t).TrueIn C ↔
      PureFinalArithmetic.mem (PureFinalTransfer.E h).model (t.eval (Env.empty : Env C [] []))
        (PureFinalArithmetic.w (PureFinalTransfer.E h).model) := by
  change (omega_tm_m t).satisfies (Env.empty : Env C [] []) ↔ _
  unfold omega_tm_m
  rw [Formula.satisfies_instantiateFreeTop, satisfies_liftFormula, satisfies_liftFormula]
  let a := t.eval (Env.empty : Env C [] [])
  have e : henkinReductEnv (henkinReductEnv ((Env.empty : Env C [] []).pushFree a)) =
      templateEnv (.cons (Carrier := (henkinReduct (henkinReduct C)).Carrier) a .nil) := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases v with | here => rfl | there v => cases v
  rw [e]
  exact ps_nat_sat h a

private noncomputable def omega_choice_m (j : Nat) : Option Nat → Sentence Kℒ
  | none => .neg (omega_tm_m (new_tm_m j))
  | some i => .equal (new_tm_m j) (old_tm_m i)

private noncomputable def name_idx_m (w : Nat → Option Nat) {s : (Kℒ).SortSymbol} :
    Term Kℒ [] [] s → Option Nat
  | .bvar v | .fvar v => nomatch v
  | .app f _ => (NamedForm.key_m f).elim some w

private noncomputable abbrev ps_ctx (n : Nat) : SortContext ℒ :=
  (ctx_m (ctx_n n)).map PureCompletedStage.interpretation.sort

private noncomputable def consSeq {X : Type u} (a : X) (q : Nat → X) : Nat → X
  | 0 => a
  | n + 1 => q n

private theorem ps_push {M : Structure.{0,0,0,u} ℒ} {Γ : SortContext ℒ}
    (a : PureModel.Carrier M) (q : Nat → PureModel.Carrier M) :
    (ps_env (Γ := Γ) q).pushFree a = ps_env (consSeq a q) := by
  apply Env.ext
  · intro s v; cases v
  · intro s v
    cases v with
    | here => rfl
    | there v => cases s; rfl

private noncomputable def nat_here_m {Γ : SortContext ℒ} : OpenFormula ℒ (setS :: Γ) :=
  ps_nat.renameFree (fun {_} v => by
    cases v with
    | here => exact .here
    | there v => cases v)

private theorem nat_here_sat_m {M : Structure.{0,0,0,u} ℒ} {Γ : SortContext ℒ}
    (h : Theory.Models M PureModel.theory) (ρ : Env M [] Γ) (a : PureModel.Carrier M) :
    nat_here_m.satisfies (ρ.pushFree a) ↔
      PureFinalArithmetic.mem (PureFinalTransfer.E h).model a
        (PureFinalArithmetic.w (PureFinalTransfer.E h).model) := by
  unfold nat_here_m Formula.renameFree
  rw [Formula.satisfies_rename]
  refine Iff.trans ?_ (ps_nat_sat h a)
  apply Iff.of_eq
  congr 1
  apply Env.ext
  · intro s v; cases v
  · intro s v; cases v with | here => rfl | there v => cases v

private noncomputable def omega_all_m : {n : Nat} → OpenFormula ℒ (ps_ctx n) → Sentence ℒ
  | 0, φ => φ
  | _ + 1, φ => omega_all_m ((Formula.imp nat_here_m φ).forallFreeTop setS)

private theorem omega_all_sat_m {M : Structure.{0,0,0,u} ℒ} (h : Theory.Models M PureModel.theory)
    {n : Nat} (φ : OpenFormula ℒ (ps_ctx n)) :
    (omega_all_m φ).TrueIn M ↔
      ∀ q : Nat → omega_l (PureFinalTransfer.E h).model,
        φ.satisfies (ps_env (fun i => (q i).val)) := by
  induction n with
  | zero =>
    have e (r : Nat → PureModel.Carrier M) : (ps_env r : Env M [] []) = Env.empty := by
      apply Env.ext <;> intro s v <;> cases v
    change φ.satisfies Env.empty ↔ _
    constructor
    · intro t q
      exact (congrArg (fun ρ => φ.satisfies ρ) (e _)).mpr t
    · intro t
      exact (congrArg (fun ρ => φ.satisfies ρ) (e _)).mp
        (t (fun _ => zero_l (reduct_m (PureZFCModels.models h))))
  | succ n ih =>
    rw [omega_all_m, ih]
    constructor
    · intro t q
      have hw := (Formula.satisfies_forallFreeTop (ps_env (fun i => (q (i+1)).val))
        (.imp nat_here_m φ)).mp (t (fun i => q (i+1))) (q 0).val
      have r := hw ((nat_here_sat_m h _ _).mpr (q 0).property)
      rw [ps_push] at r
      have e : consSeq (q 0).val (fun i => (q (i+1)).val) = fun i => (q i).val := by
        funext i; cases i <;> rfl
      exact e ▸ r
    · intro t q
      apply (Formula.satisfies_forallFreeTop _ _).mpr
      intro a ha
      let b : omega_l (PureFinalTransfer.E h).model := ⟨a, (nat_here_sat_m h _ _).mp ha⟩
      have r := t (consSeq b q)
      have e : (fun i => (consSeq b q i).val) = consSeq a (fun i => (q i).val) := by
        funext i; cases i <;> rfl
      exact (ps_push (Γ := ps_ctx n) a _).symm ▸ (e ▸ r)

private noncomputable def obstruction_m {n : Nat} (θ : OpenFormula ℒ (ps_ctx (n+1)))
    (φ : OpenFormula σ₀ (ctx_n (n+1))) : Sentence ℒ :=
  omega_all_m (.imp (pure_form_m φ) (.neg θ))

private theorem obstruction_iff_m {n : Nat} (θ : OpenFormula ℒ (ps_ctx (n+1)))
    (φ : OpenFormula σ₀ (ctx_n (n+1))) :
    Derives PureModel.theory [] (obstruction_m θ φ) ↔
      ∀ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory)
        (q : Nat → num_l (reduct_m (PureZFCModels.models h))),
        θ.satisfies (ps_env (fun i => (q i).val)) → ¬ φ.satisfies (ar_env q) := by
  have sat {M : Structure.{0,0,0,0} ℒ} (h : Theory.Models M PureModel.theory)
      (q : Nat → num_l (reduct_m (PureZFCModels.models h))) :
      (pure_form_m φ).satisfies (ps_env (fun i => (q i).val)) ↔ φ.satisfies (ar_env q) :=
    ps_ar_env h (n+1) q ▸ pure_form_sat_m h φ (ar_env q)
  constructor
  · intro d M h q ht hf
    exact ((omega_all_sat_m h _).mp (d.semantically_entails M h) q) ((sat h q).mpr hf) ht
  · intro f
    apply Completeness.strong_completeness PureRosserSchedule.target
    intro M h
    apply (omega_all_sat_m h _).mpr
    intro q hf ht
    exact f M h q ht ((sat h q).mp hf)

/-- 对有限纯集合约束 θ，枚举其在 ω 上的算术必要条件 ¬φ。每项都由真实的 ZFC 证明检验。 -/
noncomputable def obstruction_enum_m {n : Nat} (θ : OpenFormula ℒ (ps_ctx (n+1))) (j : Nat) :
    OpenFormula σ₀ (ctx_n (n+1)) :=
  let p := Logic.Arithmetic.NatPairing.unpair_l j
  match TypeSyntax.decode_m [] (ctx_n (n+1)) p.1 with
  | none => .truth
  | some φ =>
    if ReducedProofTree.checked p.2 (PureSentenceTransfer.embed_m (obstruction_m θ φ)) then
      .neg φ
    else .truth

private theorem obstruction_enum_cases_m {n : Nat} (θ : OpenFormula ℒ (ps_ctx (n+1))) (j : Nat) :
    obstruction_enum_m θ j = .truth ∨
      ∃ φ, Derives PureModel.theory [] (obstruction_m θ φ) ∧ obstruction_enum_m θ j = .neg φ := by
  unfold obstruction_enum_m
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i φ _
    split
    · rename_i h
      exact .inr ⟨φ, (PureSentenceTransfer.derives_iff_m _).mp
        (ReducedProofTree.checked_sound h), rfl⟩
    · exact Or.inl rfl

private theorem obstruction_enum_complete_m {n : Nat} {θ : OpenFormula ℒ (ps_ctx (n+1))}
    {φ : OpenFormula σ₀ (ctx_n (n+1))} (d : Derives PureModel.theory [] (obstruction_m θ φ)) :
    ∃ j, obstruction_enum_m θ j = .neg φ := by
  obtain_dep ⟨c, hc⟩ := ReducedProofTree.checked_complete (PureSentenceTransfer.embed_derives_m d)
  refine ⟨Logic.Arithmetic.NatPairing.pair_l (TypeSyntax.encode_m φ) c, ?_⟩
  simp [obstruction_enum_m, Arithmetic.PrimitiveRecursive.unpair_pair_l, TypeSyntax.roundtrip_m, hc]

/-- 若反证类型的每个有限前缀可满足，则整个类型可满足。首槽放新点，其后是有限个参数。 -/
noncomputable def projection_sat_m (A : Structure.{0,0,0,u} σ₀) : Prop :=
  ∀ (n : Nat) (θ : OpenFormula ℒ (ps_ctx (n+1))) (q : Nat → num_l A),
    (∀ k, ∃ a, ∀ j < k, (obstruction_enum_m θ j).satisfies (ar_env (consSeq a q))) →
    ∃ a, ∀ j, (obstruction_enum_m θ j).satisfies (ar_env (consSeq a q))

private noncomputable def seq_join {α : Type u} (k : Nat) (p q : Nat → α) (i : Nat) : α :=
  if i < k then p i else q (i-k)

private theorem seq_join_succ {α : Type u} (k : Nat) (p q : Nat → α) :
    seq_join (k+1) p q = consSeq (p 0) (seq_join k (fun i => p (i+1)) q) := by
  funext i
  cases i with
  | zero => simp [seq_join, consSeq]
  | succ i =>
    have e : i+1-(k+1) = i-k := by omega
    simp [seq_join, consSeq, e]

private noncomputable def ps_close_ex {n : Nat} : (k : Nat) → OpenFormula ℒ (ps_ctx (n+k)) →
    OpenFormula ℒ (ps_ctx n)
  | 0, φ => φ
  | k+1, φ => ps_close_ex k (φ.existsFreeTop setS)

private theorem ps_close_ex_sat {M : Structure.{0,0,0,u} ℒ} {n : Nat} (k : Nat)
    (φ : OpenFormula ℒ (ps_ctx (n+k))) (p : Nat → PureModel.Carrier M) :
    (ps_close_ex k φ).satisfies (ps_env p) ↔
      ∃ q : Nat → PureModel.Carrier M, φ.satisfies (ps_env (seq_join k q p)) := by
  induction k with
  | zero =>
    have h (q : Nat → PureModel.Carrier M) : seq_join 0 q p = p := by
      funext j; simp [seq_join]
    simp only [ps_close_ex, h]
    exact ⟨fun t => ⟨p,t⟩, fun ⟨_,t⟩ => t⟩
  | succ k ih =>
    rw [ps_close_ex, ih]
    constructor
    · rintro ⟨q, h⟩
      obtain_dep ⟨a, ha⟩ := (Formula.satisfies_existsFreeTop _ _).mp h
      refine ⟨consSeq a q, ?_⟩
      rw [seq_join_succ]
      exact (ps_push (Γ := ps_ctx (n+k)) a _ ▸ ha)
    · rintro ⟨q, h⟩
      refine ⟨fun i => q (i+1), (Formula.satisfies_existsFreeTop _ _).mpr ⟨q 0, ?_⟩⟩
      rw [seq_join_succ] at h
      exact (ps_push (Γ := ps_ctx (n+k)) (q 0) _).symm ▸ h

private theorem ps_len (n : Nat) : (ps_ctx n).length = n := by
  simp only [List.length_map, ctx_m]
  exact ctx_n_length n

private noncomputable def ps_v {n : Nat} (i : Nat) (h : i < n) : Variable (ps_ctx n) setS :=
  PureSeparation.entryAt ⟨i, by rwa [ps_len]⟩

private theorem ps_v_index {n i : Nat} (h : i < n) : (ps_v i h).index = i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change Nat.succ (ps_v (n := n) i (Nat.lt_of_succ_lt_succ h)).index = i+1
      exact congrArg Nat.succ (ih _)

private noncomputable def named_idx (k j : Nat) : Nat ⊕ Nat → Nat
  | .inl i => k+1+i
  | .inr i => if i = j then k else i

private noncomputable def named_slots (n k j : Nat) (l : Nat ⊕ Nat) :
    Variable (ps_ctx (n+1+k)) setS :=
  if h : named_idx k j l < n+1+k then ps_v (named_idx k j l) h
  else ps_v 0 (by omega)

private theorem named_slot_index {n k j : Nat} {l : Nat ⊕ Nat}
    (h : named_idx k j l < n+1+k) :
    (named_slots n k j l).index = named_idx k j l := by
  simp only [named_slots, dite_eq_left h, ps_v_index]

private theorem name_bounds (L : List (Nat ⊕ Nat)) :
    ∃ n k : Nat, ∀ q ∈ L, Sum.elim (fun i => i < n) (fun i => i < k) q := by
  induction L with
  | nil => exact ⟨0, 0, by intro _ h; cases h⟩
  | cons q L ih =>
    obtain_dep ⟨n, k, h⟩ := ih
    cases q with
    | inl i =>
      refine ⟨max n (i+1), k, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · cases q with
        | inl z => exact Nat.lt_of_lt_of_le (h _ hq) (Nat.le_max_left _ _)
        | inr z => exact h _ hq
    | inr i =>
      refine ⟨n, max k (i+1), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · cases q with
        | inl z => exact h _ hq
        | inr z => exact Nat.lt_of_lt_of_le (h _ hq) (Nat.le_max_left _ _)

private noncomputable def witness_exp_m (N : Structure.{0,0,0,0} Hℒ) (q : Nat → N.Carrier setS) :
    Structure.{0,0,0,0} Kℒ where
  Carrier := N.Carrier
  nonempty := N.nonempty
  funcInterp f := match f with
    | .base g => N.funcInterp g
    | .witness s i => match s with | .set => fun _ => q i
  relInterp := N.relInterp

private theorem witness_red_m (N : Structure.{0,0,0,0} Hℒ) (q : Nat → N.Carrier setS) :
    henkinReduct (witness_exp_m N q) = N := by cases N; rfl

private theorem witness_rebuild_m (C : Structure.{0,0,0,0} Kℒ) :
    witness_exp_m (henkinReduct C) (fun i => NamedForm.value_l C (.inr i)) = C := by
  cases C with
  | mk D h f r =>
    apply congrArg (fun g => (⟨D, h, g, r⟩ : Structure Kℒ))
    funext g a
    cases g with
    | base => rfl
    | witness s i => cases s; cases a; rfl

private noncomputable def set_constraint_m (n k j : Nat) (Γ : Context Kℒ []) :
    OpenFormula ℒ (ps_ctx (n+1)) :=
  ps_close_ex k (NamedForm.open_m (named_slots n k j) (Formula.conjunctionList Γ))

private theorem constraint_sat_m (n k j : Nat) (Γ : Context Kℒ [])
    (bounds : ∀ l ∈ NamedForm.keys_m (Formula.conjunctionList Γ),
      Sum.elim (fun i => i < n) (fun i => i < k) l)
    (N : Structure.{0,0,0,0} Hℒ) (a : N.Carrier setS) :
    (set_constraint_m n k j Γ).satisfies (ps_env (M := henkinReduct N)
      (consSeq a (fun i => name_val N i))) ↔
      ∃ q : Nat → N.Carrier setS, ∀ φ ∈ Γ,
        φ.TrueIn (witness_exp_m N (fun i => if i = j then a else q i)) := by
  let p : Nat → PureModel.Carrier (henkinReduct N) := consSeq a (fun i => name_val N i)
  change (ps_close_ex k _).satisfies (ps_env (M := henkinReduct N) p) ↔ _
  rw [ps_close_ex_sat (M := henkinReduct N)]
  apply exists_congr
  intro q
  let C := witness_exp_m N (fun i => if i = j then a else q i)
  have spec (l : Nat ⊕ Nat) (hl : l ∈ NamedForm.keys_m (Formula.conjunctionList Γ)) :
      (ps_env (M := henkinReduct (henkinReduct C)) (seq_join k q p)).freeVal
        (named_slots n k j l) = NamedForm.value_l C l := by
    have t := bounds l hl
    cases l with
    | inl i =>
      change i < n at t
      have h : named_idx k j (.inl i) < n+1+k := by simp [named_idx]; omega
      change seq_join k q p (named_slots n k j (.inl i)).index = name_val N i
      rw [named_slot_index h]
      have e : ¬k+1+i < k := by omega
      have d : k+1+i-k = i+1 := by omega
      simp [named_idx, seq_join, e, d, p, consSeq]
    | inr i =>
      change i < k at t
      by_cases hj : i = j
      · have h : named_idx k j (.inr i) < n+1+k := by simp [named_idx, hj]
        change seq_join k q p (named_slots n k j (.inr i)).index = if i = j then a else q i
        rw [named_slot_index h]
        simp [named_idx, seq_join, p, consSeq, hj] <;> rfl
      · have h : named_idx k j (.inr i) < n+1+k := by simp [named_idx, hj]; omega
        change seq_join k q p (named_slots n k j (.inr i)).index = if i = j then a else q i
        rw [named_slot_index h]
        simp [named_idx, seq_join, hj, t]
  have sat := NamedForm.sentence_sat_m (C := C) (ps_env (seq_join k q p))
    (named_slots n k j) (Formula.conjunctionList Γ) spec
  exact sat.trans (Formula.satisfies_conjunctionList_iff (Env.empty : Env C [] []) Γ)

private theorem ar_push_m {A : Structure.{0,0,0,u} σ₀} {Γ : SortContext σ₀}
    (a : num_l A) (q : Nat → num_l A) :
    (ar_env (Γ := Γ) q).pushFree a = ar_env (consSeq a q) := by
  apply Env.ext
  · intro s v; cases v
  · intro s v
    cases v with
    | here => rfl
    | there v => cases s; rfl

private noncomputable def ar_close_ex_m {n : Nat} : (k : Nat) → OpenFormula σ₀ (ctx_n (n+k)) →
    OpenFormula σ₀ (ctx_n n)
  | 0, φ => φ
  | k+1, φ => ar_close_ex_m k (φ.existsFreeTop .num)

private theorem ar_close_ex_sat_m {A : Structure.{0,0,0,u} σ₀} {n : Nat} (k : Nat)
    (φ : OpenFormula σ₀ (ctx_n (n+k))) (p : Nat → num_l A) :
    (ar_close_ex_m k φ).satisfies (ar_env p) ↔
      ∃ q : Nat → num_l A, φ.satisfies (ar_env (seq_join k q p)) := by
  induction k with
  | zero =>
    have h (q : Nat → num_l A) : seq_join 0 q p = p := by
      funext j; simp [seq_join]
    simp only [ar_close_ex_m, h]
    exact ⟨fun t => ⟨p,t⟩, fun ⟨_,t⟩ => t⟩
  | succ k ih =>
    rw [ar_close_ex_m, ih]
    constructor
    · rintro ⟨q, h⟩
      obtain_dep ⟨a, ha⟩ := (Formula.satisfies_existsFreeTop _ _).mp h
      refine ⟨consSeq a q, ?_⟩
      rw [seq_join_succ]
      exact ar_push_m (Γ := ctx_n (n+k)) a _ ▸ ha
    · rintro ⟨q, h⟩
      refine ⟨fun i => q (i+1), (Formula.satisfies_existsFreeTop _ _).mpr ⟨q 0, ?_⟩⟩
      rw [seq_join_succ] at h
      exact (ar_push_m (Γ := ctx_n (n+k)) (q 0) _).symm ▸ h

private noncomputable def arg_idx (n k i j : Nat) : Nat :=
  if j < n then k+1+j else if j = i then k else j-n

private noncomputable def arg_ren_m {n m i : Nat} (k : Nat) (hm : m ≤ n+k) {s : Logic.Arithmetic.sort_m}
    (v : Variable (ctx_n m) s) : Variable (ctx_n (n+1+k)) s := by
  cases s
  have hv : v.index < m := (congrArg (fun z => v.index < z) (ctx_n_length m)).mp (idx_lt v)
  apply num_v (arg_idx n k i v.index)
  unfold arg_idx
  split <;> first | omega | split <;> omega

private noncomputable def diag_seq_m {α : Type u} (n i : Nat) (x : α) (p q : Nat → α) (j : Nat) : α :=
  if j < n then p j else if j = i then x else q (j-n)

private noncomputable def ar_projection_m {n m i : Nat} (k : Nat) (hm : m ≤ n+k)
    (χ : OpenFormula σ₀ (ctx_n m)) : OpenFormula σ₀ (ctx_n (n+1)) :=
  ar_close_ex_m k (χ.renameFree (@arg_ren_m n m i k hm))

private theorem ar_projection_sat_m {n m i : Nat} (k : Nat) (hm : m ≤ n+k)
    (χ : OpenFormula σ₀ (ctx_n m)) {B : Structure.{0,0,0,u} σ₀}
    (x : num_l B) (p : Nat → num_l B) :
    (ar_projection_m (i := i) k hm χ).satisfies (ar_env (consSeq x p)) ↔
      ∃ q : Nat → num_l B, χ.satisfies (ar_env (diag_seq_m n i x p q)) := by
  let v := @arg_ren_m n m i k hm
  change (ar_close_ex_m k (χ.renameFree v)).satisfies _ ↔ _
  rw [ar_close_ex_sat_m]
  apply exists_congr
  intro q
  change (χ.rename (.map VariableRenaming.id v)).satisfies (ar_env (seq_join k q (consSeq x p))) ↔ _
  rw [Formula.satisfies_rename]
  have e : (ar_env (seq_join k q (consSeq x p))).pullbackRenaming (.map VariableRenaming.id v) =
      ar_env (diag_seq_m n i x p q) := by
    apply Env.ext
    · intro s a; cases a
    · intro s a
      cases s
      change seq_join k q (consSeq x p) (num_v (arg_idx n k i a.index) _).index =
        diag_seq_m n i x p q a.index
      rw [index_num_v]
      have ha : a.index < m := (congrArg (fun z => a.index < z) (ctx_n_length m)).mp (idx_lt a)
      by_cases hn : a.index < n
      · have h₀ : ¬k+1+a.index < k := by omega
        have h₁ : k+1+a.index-k = a.index+1 := by omega
        simp [arg_idx, diag_seq_m, hn, seq_join, h₀, h₁, consSeq]
      · by_cases he : a.index = i
        · simp only [arg_idx, diag_seq_m, ite_eq_right hn, ite_eq_left he, seq_join, Nat.lt_irrefl,
            ite_false, Nat.sub_self, consSeq]
        · have hk : a.index - n < k := by omega
          simp [arg_idx, diag_seq_m, hn, he, seq_join, hk]
  rw [e]

private theorem lift_finite_m {A : Structure.{0,0,0,u} σ₀} {p : Nat → num_l A}
    (Δ : List (Sentence Kℒ)) (h : ∀ φ ∈ Δ, liftTheory (diagram_m p) φ) :
    ∃ F : List (Fact p), ∀ φ ∈ Δ, ∃ ψ : Sentence Hℒ, φ = liftFormula ψ ∧
      (liftTheory PureModel.theory ψ ∨ (∃ i, ψ = named_m (fun _ => i) ps_nat) ∨
        ∃ f ∈ F, ψ = named_m id (pure_form_m f.body)) := by
  have pre : ∃ L : List (Sentence Hℒ), (∀ ψ ∈ L, diagram_m p ψ) ∧
      ∀ φ ∈ Δ, ∃ ψ ∈ L, φ = liftFormula ψ := by
    induction Δ with
    | nil => exact ⟨.nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons φ Δ ih =>
      obtain_dep ⟨ψ, hp, e⟩ := h φ List.mem_cons_self
      obtain_dep ⟨L, hL, ht⟩ := ih (fun χ hc => h χ (List.mem_cons_of_mem φ hc))
      refine ⟨ψ :: L, fun χ hc => (List.mem_cons.mp hc).elim (fun t => t.symm ▸ hp) (hL χ), ?_⟩
      intro χ hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨ψ, List.mem_cons_self, e.symm⟩
      · obtain_dep ⟨θ, hm, t⟩ := ht χ hc
        exact ⟨θ, List.mem_cons_of_mem ψ hm, t⟩
  obtain_dep ⟨L, hL, ht⟩ := pre
  obtain_dep ⟨F, hF⟩ := diagram_finite L hL
  exact ⟨F, fun φ hp => by
    obtain_dep ⟨ψ, hm, e⟩ := ht φ hp
    exact ⟨ψ, e, hF ψ hm⟩⟩

private theorem context_model_m {T : Theory Kℒ} (B : Background T) (Γ : Context Kℒ [])
    (hc : Derives.Consistent T Γ) :
    ∃ C : Structure.{0,0,0,0} Kℒ, Theory.Models C T ∧ ∀ φ ∈ Γ, φ.TrueIn C := by
  classical
  let s := Automation.SyntaxNatCoding.schedule PureRosserSchedule.targetSymbols.henkin
  let r := Construction.result (Stage.seed B Γ hc) s
  exact ⟨CanonicalModel.model r, CanonicalModel.models_background r,
    fun φ hp => (CanonicalModel.truth_lemma r φ).mpr (Construction.candidate_of_initial hp)⟩

private theorem ps_prefix_eq_m {M : Structure.{0,0,0,0} ℒ} {n : Nat}
    (p q : Nat → PureModel.Carrier M) (h : ∀ j < n, p j = q j) :
    (ps_env (Γ := ps_ctx n) p) = ps_env q := by
  apply Env.ext
  · intro s v; cases v
  · intro s v
    cases s
    exact h v.index ((congrArg (fun z => v.index < z) (ps_len n)).mp (idx_lt v))

private theorem ps_sat_exp_m {M : Structure.{0,0,0,0} ℒ} (p q : Nat → PureModel.Carrier M)
    {Δ : SortContext ℒ} (φ : OpenFormula ℒ Δ) :
    φ.satisfies (ps_env (M := M) q) ↔
      φ.satisfies (ps_env (M := henkinReduct (named_exp M p)) q) := by
  have e := (named_emb M p).formula_iff (fun _ a => ⟨a, rfl⟩) φ (ps_env q)
  have t : (ps_env (Γ := Δ) q).map (named_emb M p).map =
      ps_env (M := henkinReduct (named_exp M p)) q := by
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases s; rfl
  exact t ▸ e

/-- 在有限一致上下文中消去一个可能的新自然数。 -/
private theorem dense_names_m {A : Structure.{0,0,0,u} σ₀} (S : projection_sat_m A)
    (p : Nat → num_l A) (names : ∀ a n, ∃ i, n ≤ i ∧ p i = a)
    (B : Background (liftTheory (diagram_m p))) (j : Nat) (Γ : Context Kℒ [])
    (hΓ : Derives.Consistent (liftTheory (diagram_m p)) Γ) :
    ∃ d, Derives.Consistent (liftTheory (diagram_m p)) (omega_choice_m j d :: Γ) := by
  classical
  let W := omega_tm_m (new_tm_m j)
  let g := Stage.seed B Γ hΓ
  rcases g.wf.wf_extend_or_neg W with positive | negative
  · obtain_dep ⟨C, hC, hγ⟩ := context_model_m B (W :: Γ) (Stage.of_insert g positive).consistent
    let N := henkinReduct C
    obtain_dep ⟨h, q, hq, same⟩ := from_diagram_m (models_henkinReduct hC)
    let x : omega_l (PureFinalTransfer.E h).model :=
      ⟨(new_tm_m j).eval (Env.empty : Env C [] []), (omega_tm_sat_m h _).mp (hγ W List.mem_cons_self)⟩
    obtain_dep ⟨n, k, bd⟩ := name_bounds (NamedForm.keys_m (Formula.conjunctionList Γ))
    -- 保留旧参数与待定项，对其余新名字作存在闭包。
    let θ := set_constraint_m n k j Γ
    have hθ : θ.satisfies (ps_env (M := henkinReduct N) (fun i => (consSeq x q i).val)) := by
      have e : (fun i => (consSeq x q i).val) = consSeq x.val (fun i => name_val N i) := by
        funext i; cases i with | zero => rfl | succ i => exact hq i
      rw [e]
      let a : N.Carrier setS := x.val
      apply (constraint_sat_m n k j Γ bd N a).mpr
      refine ⟨fun i => NamedForm.value_l C (.inr i), ?_⟩
      have ht : (fun i => if i=j then a else NamedForm.value_l C (.inr i)) =
          fun i => NamedForm.value_l C (.inr i) := by
        funext i
        by_cases hi : i=j
        · subst i; exact (ite_eq_left rfl).trans rfl
        · exact ite_eq_right hi
      have H := (congrArg (witness_exp_m N) ht).trans (witness_rebuild_m C)
      exact fun φ hφ => (congrArg (fun K => φ.TrueIn K) H).mpr (hγ φ (List.mem_cons_of_mem W hφ))
    -- 当前新数满足每项必要条件，任意有限前缀的存在性由初等图反射到 A。
    have finite (m : Nat) :
        ∃ a, ∀ l < m, (obstruction_enum_m θ l).satisfies (ar_env (consSeq a p)) := by
      let L := (List.range m).map (obstruction_enum_m θ)
      let χ := Formula.conjunctionList L
      have t : χ.satisfies (ar_env (consSeq x q)) :=
        (Formula.satisfies_conjunctionList_iff _ L).mpr (by
          intro φ hf
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
          rcases obstruction_enum_cases_m θ l with e | ⟨ψ, d, e⟩
          · rw [e]; trivial
          · rw [e]
            exact (obstruction_iff_m θ ψ).mp d _ h (consSeq x q) hθ)
      have e := (Formula.satisfies_existsFreeTop (ar_env q) χ).mpr ⟨x, (ar_push_m x q).symm ▸ t⟩
      obtain_dep ⟨a, ha⟩ := (Formula.satisfies_existsFreeTop (ar_env p) χ).mp ((same n _).mpr e)
      rw [ar_push_m] at ha
      exact ⟨a, fun l hl => (Formula.satisfies_conjunctionList_iff _ L).mp ha _
        (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩)⟩
    obtain_dep ⟨a, avoids⟩ := S n θ p finite
    obtain_dep ⟨i, ni, pi⟩ := names a n
    refine ⟨some i, ?_⟩
    intro d
    -- 若第 i 个旧名不可用，从反证抽出有限初等图。
    obtain ⟨ds⟩ := Derives.finiteTheorySupport d
    obtain_dep ⟨F, hF⟩ := lift_finite_m ds.sentences ds.subset
    obtain ⟨m₀, hm₀⟩ := bound_facts F
    let m := max m₀ (i+1)
    have hm (f : Fact p) (hf : f ∈ F) : f.n ≤ m :=
      Nat.le_trans (hm₀ f hf) (Nat.le_max_left _ _)
    let χ := facts_m F hm
    let ψ : OpenFormula σ₀ (ctx_n (n+1)) := ar_projection_m (i := i) m (Nat.le_add_left ..) χ
    have hp : ψ.satisfies (ar_env (consSeq a p)) := by
      apply (ar_projection_sat_m m (Nat.le_add_left ..) χ a p).mpr
      refine ⟨fun d => p (n+d), ?_⟩
      have e : diag_seq_m n i a p (fun d => p (n+d)) = p := by
        funext l
        by_cases hl : l < n
        · simp [diag_seq_m, hl]
        · by_cases hi : l=i
          · rw [diag_seq_m, ite_eq_right hl, ite_eq_left hi, hi, pi]
          · have e : n+(l-n)=l := by omega
            simp [diag_seq_m, hl, hi, e]
      rw [e]
      exact (facts_sat_m F hm p).mpr (fun f _ => f.holds)
    -- 若 θ 和 ψ 同时成立，两组尚未固定的名字可以同时赋值，违反 d 的可靠性。
    have bad : Derives PureModel.theory [] (obstruction_m θ ψ) := by
      apply (obstruction_iff_m θ ψ).mpr
      intro M hM v ht hv
      let y := v 0
      let t := fun l => v (l+1)
      have e : consSeq y t = v := by funext l; cases l <;> rfl
      obtain_dep ⟨r, hr⟩ := (ar_projection_sat_m m (Nat.le_add_left ..) χ y t).mp (e.symm ▸ hv)
      let v' := diag_seq_m n i y t r
      have eqi : v' i = y := by simp [v', diag_seq_m, Nat.not_lt.mpr ni]
      let p' (l : Nat) : PureModel.Carrier M := (v' l).val
      let D := named_exp M p'
      have hh : θ.satisfies (ps_env (M := M) (consSeq y.val p')) := by
        have eq := ps_prefix_eq_m (n := n+1) (M := M) (fun l => (v l).val) (consSeq y.val p') (by
          intro l hl
          cases l with
          | zero => rfl
          | succ l =>
            have hlt : l < n := by omega
            simp [consSeq, p', v', diag_seq_m, hlt, t])
        exact eq ▸ ht
      obtain_dep ⟨o, ho⟩ := (constraint_sat_m n k j Γ bd D y.val).mp ((ps_sat_exp_m p' _ θ).mp hh)
      let K := witness_exp_m D (fun l => if l=j then y.val else o l)
      have eqD : henkinReduct K = D := witness_red_m D _
      apply ds.derivation.sound (M := K) ?_ Env.empty ?_
      · intro φ hφ
        obtain ⟨ρ, rfl, hρ⟩ := hF φ hφ
        apply (trueIn_liftFormula ρ).mpr
        rw [eqD]
        exact fragment_true_m hM v' ((facts_sat_m F hm v').mp hr) hρ
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ
        · change (if j=j then y.val else o j) = (v' i).val
          simp [eqi]
        · exact ho φ hφ
    obtain_dep ⟨l, hl⟩ := obstruction_enum_complete_m bad
    have t := avoids l
    rw [hl] at t
    exact t hp
  · exact ⟨none, (Stage.of_insert g negative).consistent⟩

private theorem diagram_names_eq_m
    {A : Structure.{0,0,0,u} σ₀} {B : Structure.{0,0,0,0} σ₀}
    {p : Nat → num_l A} {q : Nat → num_l B}
    (h : ∀ n (φ : OpenFormula σ₀ (ctx_n n)), φ.satisfies (ar_env p) ↔ φ.satisfies (ar_env q))
    (i j : Nat) : p i = p j ↔ q i = q j := by
  let n := max i j + 1
  let a := num_v (n := n) i (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  let b := num_v (n := n) j (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  have t (M : Structure.{0,0,0,0} σ₀) (r : Nat → num_l M) :
      (Formula.equal (.fvar a) (.fvar b)).satisfies (ar_env r) ↔ r i = r j := by
    change r a.index = r b.index ↔ _
    rw [index_num_v, index_num_v]
  have s : (Formula.equal (.fvar a) (.fvar b)).satisfies (ar_env p) ↔ p i = p j := by
    change p a.index = p b.index ↔ _
    rw [index_num_v, index_num_v]
  exact s.symm.trans ((h n _).trans (t B q))

/-- 读出自然数闭项的旧名字。回到源模型后，初等图保证两端复合互逆。 -/
private theorem iso_of_dense_m {A : Structure.{0,0,0,u} σ₀} (hA : Theory.Models A consequences_m)
    (p : Nat → num_l A) (i : num_l A → Nat) (hi : ∀ a, p (i a) = a)
    (dense : ∀ j (Γ : Context Kℒ []), Derives.Consistent (liftTheory (diagram_m p)) Γ →
      ∃ d, Derives.Consistent (liftTheory (diagram_m p)) (omega_choice_m j d :: Γ)) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
      Nonempty (Str_iso A (reduct_m (PureZFCModels.models h))) := by
  classical
  let T := liftTheory (diagram_m p)
  let B : Background T :=
    ⟨fun d => diagram_consistent hA p (Derives.lowerHenkin d), fun h s i => liftTheory_avoids h s i⟩
  obtain_dep ⟨r, w, hit⟩ := exists_dense_result_m (B := B)
    (Automation.SyntaxNatCoding.schedule PureRosserSchedule.targetSymbols.henkin)
    omega_choice_m (fun j Γ => dense j Γ.sentences Γ.consistent)
  let C := CanonicalModel.model r
  let N := henkinReduct C
  obtain_dep ⟨h, q, hq, hsat⟩ := from_diagram_m (models_henkinReduct (CanonicalModel.models_background r))
  have hs {Γ Δ} (φ : Formula σ₀ Γ Δ) (ρ : Env A Γ Δ) :
      φ.satisfies ρ ↔ φ.satisfies (ρ.map (indexed_map i q)) := indexed_sat i hi hsat φ ρ
  let A' := reduct_m (PureZFCModels.models h)
  let e := embedding_of_sat (indexed_map i q) hs
  let val (t : NamedTerm) := t.eval (Env.empty : Env C [] [])
  let name (n : Nat) : C.Carrier setS := name_val N n
  have read (t : NamedTerm) : match name_idx_m w t with
      | none => ¬ (omega_tm_m t).TrueIn C
      | some n => val t = name n := by
    rcases named_term_cases t with ⟨n, rfl⟩ | ⟨j, rfl⟩
    · rfl
    · change match w j with
        | none => ¬ (omega_tm_m (new_tm_m j)).TrueIn C
        | some n => val (new_tm_m j) = name n
      have hv := (CanonicalModel.truth_lemma r _).mpr (hit j)
      cases hw : w j <;> rw [hw] at hv <;> exact hv
  have term_nat (t : NamedTerm) (a : num_l A') (hv : val t = a.val) : (omega_tm_m t).TrueIn C := by
    apply (omega_tm_sat_m h t).mpr
    change PureFinalArithmetic.mem (PureFinalTransfer.E h).model (val t) _
    exact hv.symm ▸ a.property
  have disjoint (t t' : NamedTerm) (n : Nat) (ht : name_idx_m w t = none)
      (ht' : name_idx_m w t' = some n) (eq : val t = val t') : False := by
    have nt := read t
    have v := read t'
    rw [ht] at nt
    rw [ht'] at v
    exact nt (term_nat t (q n) (eq.trans (v.trans (hq n).symm)))
  -- 同一个闭项商类的名字在初等图中相等，故逆映射直接下降到商。
  let f : CanonicalModel.Carrier r setS → Option (num_l A) :=
    Quotient.lift (fun t => (name_idx_m w t).map p) (by
      intro t t' he
      have v : val t = val t' :=
        (CanonicalModel.eval_eq_classOf r t).trans
          ((Quotient.sound he).trans (CanonicalModel.eval_eq_classOf r t').symm)
      cases ht : name_idx_m w t <;> cases ht' : name_idx_m w t' <;> simp only [Option.map]
      · exact (disjoint t t' _ ht ht' v).elim
      · exact (disjoint t' t _ ht' ht v.symm).elim
      · rename_i m n
        have v₁ := read t
        have v₂ := read t'
        rw [ht] at v₁
        rw [ht'] at v₂
        exact congrArg some ((diagram_names_eq_m hsat m n).mpr
          (Subtype.ext ((hq m).trans (v₁.symm.trans (v.trans (v₂.trans (hq n).symm)))))))
  let inv (a : num_l A') := (f a.val).getD (zero_l A)
  have hr (a : num_l A') : q (i (inv a)) = a := by
    obtain_dep ⟨t, ht⟩ := Quotient.exists_rep a.val
    have v : val t = a.val := (CanonicalModel.eval_eq_classOf r t).trans ht
    have r₀ := read t
    cases hn : name_idx_m w t with
    | none =>
      rw [hn] at r₀
      exact (r₀ (term_nat t a v)).elim
    | some n =>
      rw [hn] at r₀
      have ei : inv a = p n := by
        change (f a.val).getD _ = p n
        rw [← ht]
        change ((name_idx_m w t).map p).getD _ = p n
        rw [hn]; rfl
      rw [ei]
      exact ((diagram_names_eq_m hsat _ _).mp (hi (p n))).trans
        (Subtype.ext ((hq n).trans (r₀.symm.trans v)))
  refine ⟨henkinReduct N, h, ⟨{
    toStr_emb := e
    inverse := fun s => match s with | .num => inv
    left_inv := ?_
    right_inv := ?_
  }⟩⟩
  · intro s a; cases s
    exact e.map_injective .num (hr (e.map .num a))
  · intro s a; cases s
    exact hr a

/-- 满足 ZFC 算术后果及反证类型饱和的给定可数数域，就是某个纯 ZFC 模型的整个内部数域。 -/
theorem exists_omega_iso_m {A : Structure.{0,0,0,u} σ₀}
    (hA : Theory.Models A consequences_m) (S : projection_sat_m A)
    (p : Nat → num_l A) (i : num_l A → Nat) (hi : ∀ a, p (i a) = a) :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
      Nonempty (Str_iso A (reduct_m (PureZFCModels.models h))) := by
  classical
  let q (n : Nat) := p (Logic.Arithmetic.NatPairing.unpair_l n).1
  let s (a : num_l A) := Logic.Arithmetic.NatPairing.pair_l (i a) 0
  have name (a : num_l A) (k : Nat) :
      q (Logic.Arithmetic.NatPairing.pair_l (i a) k) = a := by
    simp [q, Arithmetic.PrimitiveRecursive.unpair_pair_l, hi a]
  have many (a : num_l A) (n : Nat) : ∃ j, n ≤ j ∧ q j = a := by
    let k := n + i a + 1
    refine ⟨Logic.Arithmetic.NatPairing.pair_l (i a) k, ?_, name a k⟩
    have t : i a < k := by dsimp [k]; omega
    rw [Logic.Arithmetic.NatPairing.pair_l, ite_eq_left t]
    have h₀ : n ≤ k := by dsimp [k]; omega
    exact Nat.le_trans h₀ (Nat.le_trans (Nat.le_mul_self k) (Nat.le_add_right _ _))
  let B : Background (liftTheory (diagram_m q)) :=
    ⟨fun d => diagram_consistent hA q (Derives.lowerHenkin d), fun h t k => liftTheory_avoids h t k⟩
  exact iso_of_dense_m hA q s (fun a => name a 0) (dense_names_m S q many B)

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
