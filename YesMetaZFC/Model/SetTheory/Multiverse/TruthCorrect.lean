import YesMetaZFC.Model.SetTheory.Multiverse.TruthAssignments

/-! # 标准公式的满足绝对性

对原公式作结构归纳。一个标准公式有实际内部真值行，而且任何合格表的该行
都按同一个外部满足关系读取。量词沿同一个内部赋值空间增添绑定变量。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal Descriptive
open Logic FirstOrder Automation.SyntaxNatCoding
universe u
variable {H : SetTheory.Structure.{u}} {I : kpair_convention_l.Interpretation H}
variable {M : Mv_code_m I} {g : Fin 4 → H.Domain} {v : Nat → H.Domain} {E f ω : H.Domain}
local notation "N" => native_l M
local notation "enc" => formula_encode pure_symbols_l
local notation "row" => Row_d I g M.carrier M.rel E (v 0) f

attribute [local irreducible] GhSyntax.tag GhSyntax.rest

private def Tracks_d {Γ Δ : SortContext ℒ} (p : Assignment N Δ) (φ : FirstOrder.Formula ℒ Γ Δ) : Prop :=
  (∃ S, row (v (enc φ)) S) ∧
  ∀ S, row (v (enc φ)) S → ∀ b, H.mem b E → ∀ a : Assignment N Γ, Assigned_d M v a b →
    (H.mem b S ↔ φ.satisfies ⟨a, p⟩)

private theorem tracks_step_l (Z : H.Models ZF) (D : Decode_d I g v)
    {Γ Δ : SortContext ℒ} {p : Assignment N Δ} {φ : FirstOrder.Formula ℒ Γ Δ} {k : Nat}
    (tag : GhSyntax.tag (enc φ) = k) (hk : k < 11)
    (child : ∃ A B, k < 4 ∨ row (v (GhSyntax.left (enc φ))) A ∧ row (v (GhSyntax.right (enc φ))) B)
    (read : ∀ A B, (k < 4 ∨ row (v (GhSyntax.left (enc φ))) A ∧ row (v (GhSyntax.right (enc φ))) B) →
      ∀ b, H.mem b E → ∀ a : Assignment N Γ, Assigned_d M v a b →
        (Test_d I k g M.carrier M.rel E (v 0) f (v (GhSyntax.left (enc φ)))
          (v (GhSyntax.right (enc φ))) A B b ↔ φ.satisfies ⟨a, p⟩)) :
    Tracks_d (g := g) (v := v) (E := E) (f := f) p φ := by
  obtain ⟨A, B, good⟩ := child
  refine ⟨row_exists_l Z D tag hk good, fun S hs b hb a ab => ?_⟩
  obtain ⟨A, B, child, eq⟩ := (row_step_l Z D tag hk).mp hs
  exact (eq b hb).trans (read A B child b hb a ab)

private theorem tracks_leaf_l (Z : H.Models ZF) (D : Decode_d I g v)
    {Γ Δ : SortContext ℒ} {p : Assignment N Δ} {φ : FirstOrder.Formula ℒ Γ Δ} {k : Nat}
    (tag : GhSyntax.tag (enc φ) = k) (hk : k < 4)
    (read : ∀ A B b, H.mem b E → ∀ a : Assignment N Γ, Assigned_d M v a b →
        (Test_d I k g M.carrier M.rel E (v 0) f (v (GhSyntax.left (enc φ)))
          (v (GhSyntax.right (enc φ))) A B b ↔ φ.satisfies ⟨a, p⟩)) :
    Tracks_d (g := g) (v := v) (E := E) (f := f) p φ :=
  tracks_step_l Z D tag (by omega) ⟨E, E, .inl hk⟩ (fun A B _ => read A B)

private theorem tracks_bool_l (Z : H.Models ZF) (D : Decode_d I g v)
    {Γ Δ : SortContext ℒ} {p : Assignment N Δ} {φ α β : FirstOrder.Formula ℒ Γ Δ} {k : Nat}
    (tag : GhSyntax.tag (enc φ) = k) (hk : k < 11) (hn : ¬ k < 4)
    (lh : GhSyntax.left (enc φ) = enc α) (rh : GhSyntax.right (enc φ) = enc β)
    (a : Tracks_d (g := g) (v := v) (E := E) (f := f) p α)
    (b : Tracks_d (g := g) (v := v) (E := E) (f := f) p β)
    (F : Prop → Prop → Prop)
    (test : ∀ A B s, Test_d I k g M.carrier M.rel E (v 0) f
      (v (enc α)) (v (enc β)) A B s ↔ F (H.mem s A) (H.mem s B))
    (sem : ∀ η : FirstOrder.Env N Γ Δ, φ.satisfies η ↔ F (α.satisfies η) (β.satisfies η)) :
    Tracks_d (g := g) (v := v) (E := E) (f := f) p φ := by
  obtain ⟨A, ha⟩ := a.1
  obtain ⟨B, hb⟩ := b.1
  refine tracks_step_l Z D tag hk ⟨A, B, .inr ⟨lh.symm ▸ ha, rh.symm ▸ hb⟩⟩ ?_
  intro C D h s hs ρ reads
  obtain ⟨c, d⟩ := h.resolve_left hn
  have ca := propext (a.2 C (lh ▸ c) s hs ρ reads)
  have cb := propext (b.2 D (rh ▸ d) s hs ρ reads)
  rw [lh, rh, test, ca, cb]
  exact (sem _).symm

local macro "decode_code" : tactic =>
  `(tactic| simp [formula_encode, arguments_encode, pure_symbols_l, GhSyntax.left, GhSyntax.right])

theorem formula_rows_l (Z : H.Models ZF) (D : Decode_d I g v) (hw : H.IsOmega ω)
    (space : H.IsFunctionSpace I E ω M.carrier) (hf : H.mem f E)
    {Γ Δ : SortContext ℒ} {p : Assignment N Δ} (fr : Assigned_d M v p f)
    (φ : FirstOrder.Formula ℒ Γ Δ) : Tracks_d (g := g) (v := v) (E := E) (f := f) p φ := by
  induction φ with
  | falsum =>
    exact tracks_leaf_l Z D (k := 0) (by decode_code) (by decide)
      (fun _ _ _ _ _ _ => ⟨fun h => h rfl, False.elim⟩)
  | truth =>
    exact tracks_leaf_l Z D (k := 1) (by decode_code) (by decide)
      (fun _ _ _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩)
  | @equal Γ Δ s t u =>
    cases s
    refine tracks_leaf_l Z D (k := 3) (by decode_code) (by decide) ?_
    intro _ _ b hb a ba
    have t' := term_read_l Z D space ⟨a, p⟩ hf hb fr ba t
    have u' := term_read_l Z D space ⟨a, p⟩ hf hb fr ba u
    have eq : GhSyntax.left (enc (.equal t u)) = GhSyntax.rest (term_encode pure_symbols_l t) ∧
        GhSyntax.right (enc (.equal t u)) = GhSyntax.rest (term_encode pure_symbols_l u) := by decode_code
    rw [eq.1, eq.2]
    change (∃ x, Var_d I g f b _ x ∧ Var_d I g f b _ x) ↔
      t.eval ⟨a,p⟩ = u.eval ⟨a,p⟩
    constructor
    · rintro ⟨x, tx, ux⟩
      exact Subtype.ext ((t' x).mp tx |>.symm.trans ((u' x).mp ux))
    · intro h
      exact ⟨(t.eval ⟨a,p⟩).val, (t' _).mpr rfl, (u' _).mpr (congrArg Subtype.val h)⟩
  | rel r ts =>
    cases r
    match ts with
    | .cons t (.cons u .nil) =>
      refine tracks_leaf_l Z D (k := 2) (by decode_code) (by decide) ?_
      intro _ _ b hb a ba
      have t' := term_read_l Z D space ⟨a, p⟩ hf hb fr ba t
      have u' := term_read_l Z D space ⟨a, p⟩ hf hb fr ba u
      let θ := FirstOrder.Formula.rel RelationSymbol.membership (.cons t (.cons u .nil))
      have eq : GhSyntax.left (enc θ) = GhSyntax.rest (term_encode pure_symbols_l t) ∧
          GhSyntax.right (enc θ) = GhSyntax.rest (term_encode pure_symbols_l u) := by
        dsimp only [θ]
        decode_code
      rw [eq.1, eq.2]
      change (∃ x y, Var_d I g f b _ x ∧ Var_d I g f b _ y ∧ H.PairMember I x y M.rel) ↔
        H.PairMember I (t.eval ⟨a,p⟩).val (u.eval ⟨a,p⟩).val M.rel
      constructor
      · rintro ⟨x, y, tx, uy, h⟩
        rw [(t' x).mp tx, (u' y).mp uy] at h
        exact h
      · intro h
        exact ⟨_, _, (t' _).mpr rfl, (u' _).mpr rfl, h⟩
  | neg φ ih =>
    exact tracks_bool_l Z D (k := 4) (by decode_code) (by decide) (by decide)
      (by decode_code) (by decode_code) (ih fr) (ih fr) (fun P _ => ¬ P) (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  | conj φ ψ ih jh =>
    exact tracks_bool_l Z D (k := 5) (by decode_code) (by decide) (by decide)
      (by decode_code) (by decode_code) (ih fr) (jh fr) And (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  | disj φ ψ ih jh =>
    exact tracks_bool_l Z D (k := 6) (by decode_code) (by decide) (by decide)
      (by decode_code) (by decode_code) (ih fr) (jh fr) Or (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  | imp φ ψ ih jh =>
    exact tracks_bool_l Z D (k := 7) (by decode_code) (by decide) (by decide)
      (by decode_code) (by decode_code) (ih fr) (jh fr) (fun P Q => P → Q) (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  | iff φ ψ ih jh =>
    exact tracks_bool_l Z D (k := 8) (by decode_code) (by decide) (by decide)
      (by decode_code) (by decode_code) (ih fr) (jh fr) Iff (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  | forallE s φ ih =>
    cases s
    have hφ : Tracks_d (g := g) (v := v) (E := E) (f := f) p φ := ih fr
    obtain ⟨A, hA⟩ := hφ.1
    have l : GhSyntax.left (enc (.forallE .set φ)) = enc φ := by decode_code
    have r : GhSyntax.right (enc (.forallE .set φ)) = enc φ := by decode_code
    refine tracks_step_l Z D (k := 9) (by decode_code) (by decide) ⟨A, A, .inr ⟨l.symm ▸ hA, r.symm ▸ hA⟩⟩ ?_
    intro B _ tr b hb a ba
    have rb := l ▸ (tr.resolve_left (by decide)).1
    change (∀ x, H.mem x M.carrier → ∀ c, H.mem c E → Cons_d I (v 0) x b c → H.mem c B) ↔
      ∀ x : (N).Carrier .set, φ.satisfies ((FirstOrder.Env.mk a p).pushBound x)
    constructor
    · intro h x
      obtain ⟨c, fc, hc⟩ := cons_omega_l I Z hw (D.numeral 0) x.property ((space b).mp hb)
      have ce := (space c).mpr fc
      exact (hφ.2 B rb c ce _ (assign_push_l Z hw D.numeral ba x hc)).mp (h x.val x.property c ce hc)
    · intro h x hx c ce hc
      let a' : (N).Carrier .set := ⟨x,hx⟩
      exact (hφ.2 B rb c ce _ (assign_push_l Z hw D.numeral ba a' hc)).mpr (h a')
  | existsE s φ ih =>
    cases s
    have hφ : Tracks_d (g := g) (v := v) (E := E) (f := f) p φ := ih fr
    obtain ⟨A, hA⟩ := hφ.1
    have l : GhSyntax.left (enc (.existsE .set φ)) = enc φ := by decode_code
    have r : GhSyntax.right (enc (.existsE .set φ)) = enc φ := by decode_code
    refine tracks_step_l Z D (k := 10) (by decode_code) (by decide) ⟨A, A, .inr ⟨l.symm ▸ hA, r.symm ▸ hA⟩⟩ ?_
    intro B _ tr b hb a ba
    have rb := l ▸ (tr.resolve_left (by decide)).1
    change (∃ x, H.mem x M.carrier ∧ ∃ c, H.mem c E ∧ Cons_d I (v 0) x b c ∧ H.mem c B) ↔
      ∃ x : (N).Carrier .set, φ.satisfies ((FirstOrder.Env.mk a p).pushBound x)
    constructor
    · rintro ⟨x, hx, c, ce, hc, cb⟩
      let a' : (N).Carrier .set := ⟨x,hx⟩
      exact ⟨a', (hφ.2 B rb c ce _ (assign_push_l Z hw D.numeral ba a' hc)).mp cb⟩
    · rintro ⟨x, h⟩
      obtain ⟨c, fc, hc⟩ := cons_omega_l I Z hw (D.numeral 0) x.property ((space b).mp hb)
      have ce := (space c).mpr fc
      exact ⟨x.val, x.property, c, ce, hc, (hφ.2 B rb c ce _ (assign_push_l Z hw D.numeral ba x hc)).mpr h⟩

theorem truth_read_l (Z : H.Models ZF) (D : Decode_d I g v) (hw : H.IsOmega ω)
    (space : H.IsFunctionSpace I E ω M.carrier) {b : H.Domain} (hb : H.mem b E) (hf : H.mem f E)
    {Γ Δ : SortContext ℒ} (a : FirstOrder.Env N Γ Δ) (br : Assigned_d M v a.boundVal b)
    (fr : Assigned_d M v a.freeVal f) (φ : FirstOrder.Formula ℒ Γ Δ) :
    True_d I g M.carrier M.rel E (v 0) f (v (enc φ)) b ↔ φ.satisfies a := by
  have rows := formula_rows_l Z D hw space hf fr φ
  constructor
  · rintro ⟨S, h, bs⟩
    exact (rows.2 S h b hb a.boundVal br).mp bs
  · intro h
    obtain ⟨S, hs⟩ := rows.1
    exact ⟨S, hs, (rows.2 S hs b hb a.boundVal br).mpr h⟩

end YesMetaZFC.SetTheory.Multiverse.GhTruth
