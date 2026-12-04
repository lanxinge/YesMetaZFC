import YesMetaZFC.Model.SetTheory.Multiverse.TruthTable
import YesMetaZFC.Model.SetTheory.Multiverse.Code
import YesMetaZFC.Model.SetTheory.ProjectSoundness

/-! # 内部函数读取标准有限赋值 -/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal Descriptive
open Logic FirstOrder Automation.SyntaxNatCoding
universe u
variable {H : SetTheory.Structure.{u}} {I : kpair_convention_l.Interpretation H}

abbrev native_l (M : Mv_code_m I) := FirstOrderSemantics.model_l M.native_l

def Assigned_d (M : Mv_code_m I) (v : Nat → H.Domain) {Γ : SortContext ℒ}
    (a : Assignment (native_l M) Γ) (b : H.Domain) : Prop :=
  ∀ {s} (i : Variable Γ s), H.PairMember I (v i.index) (a i).val b

theorem assign_push_l (Z : H.Models ZF) {ω : H.Domain} (hw : H.IsOmega ω)
    {v : Nat → H.Domain} (num : ∀ k, Num_d k (v k)) {M : Mv_code_m I}
    {Γ : SortContext ℒ} {s} {a : Assignment (native_l M) Γ} {b g : H.Domain}
    (h : Assigned_d M v a b) (c : (native_l M).Carrier s)
    (cons : Cons_d I (v 0) c.val b g) : Assigned_d M v (Assignment.push c a) g := by
  intro t i
  cases i with
  | here => exact (cons.2 _ _).mpr (.inl ⟨rfl, rfl⟩)
  | there j =>
    obtain ⟨n, nn, succ⟩ := num (j.index+1)
    have eq := num_unique_l Z.1 nn (num j.index)
    subst n
    exact (Cons_d.successor_l I Z hw (num 0) (num_mem_l Z.1 hw (num j.index)) succ cons).mpr (h j)

theorem assign_exists_l (Z : H.Models ZF) {ω : H.Domain} (hw : H.IsOmega ω)
    {v : Nat → H.Domain} (num : ∀ k, Num_d k (v k)) {M : Mv_code_m I} {E : H.Domain}
    (space : H.IsFunctionSpace I E ω M.carrier) {Γ : SortContext ℒ}
    (a : Assignment (native_l M) Γ) : ∃ f, H.mem f E ∧ Assigned_d M v a f := by
  induction Γ with
  | nil =>
    obtain ⟨x, hx⟩ := M.spec.2.1
    obtain ⟨f, ff, _⟩ := ZF.exists_constantFunction Z I (source := ω) hx
    exact ⟨f, (space f).mpr ff, fun i => nomatch i⟩
  | cons s Γ ih =>
    obtain ⟨b, hb, read⟩ := ih (fun i => a (.there i))
    obtain ⟨g, fg, cons⟩ := cons_omega_l I Z hw (num 0) (a .here).property ((space b).mp hb)
    have more : Assigned_d M v (Assignment.push (a .here) (fun i => a (.there i))) g :=
      assign_push_l Z hw num read (a .here) cons
    refine ⟨g, (space g).mpr fg, ?_⟩
    intro t i
    cases i with
    | here => exact more .here
    | there j => exact more (.there j)

private theorem var_slot_l (Z : H.Models ZF) {v g} (D : Decode_d I g v) (j i : Nat) (f b x : H.Domain) :
    Var_d I g f b (v (FirstOrder.NatPairing.pair j i)) x ↔
      (j = 0 ∧ H.PairMember I (v i) x b) ∨ (j = 1 ∧ H.PairMember I (v i) x f) := by
  have k : ∀ o, H.PairMember I (v (FirstOrder.NatPairing.pair j i)) o (g 0) ↔ o = v j := by
    intro o
    rw [D.read_l 0]
    change (o = v (GhSyntax.tag (FirstOrder.NatPairing.pair j i))) ↔ _
    rw [GhSyntax.tag_pair]
  have n : ∀ o, H.PairMember I (v (FirstOrder.NatPairing.pair j i)) o (g 3) ↔ o = v i := by
    intro o
    rw [D.read_l 3]
    change (o = v (GhSyntax.rest (FirstOrder.NatPairing.pair j i))) ↔ _
    rw [GhSyntax.rest_pair]
  have num (r : Nat) : Num_d r (v j) ↔ j = r :=
    ⟨fun hr => num_injective_l (ZF.modelsKP Z) (D.numeral j) hr, fun eq => eq ▸ D.numeral r⟩
  constructor
  · rintro ⟨o, m, ho, hm, h⟩
    rw [(k o).mp ho, (n m).mp hm] at h
    exact h.elim (fun t => .inl ⟨(num 0).mp t.1, t.2⟩) (fun t => .inr ⟨(num 1).mp t.1, t.2⟩)
  · intro h
    exact ⟨v j, v i, (k _).mpr rfl, (n _).mpr rfl,
      h.elim (fun t => .inl ⟨(num 0).mpr t.1, t.2⟩) (fun t => .inr ⟨(num 1).mpr t.1, t.2⟩)⟩

/-- 标准项没有函数分支，原始变量位置按绑定列和自由列读出。 -/
theorem term_read_l (Z : H.Models ZF) {v g} (D : Decode_d I g v) {ω E : H.Domain}
    {M : Mv_code_m I} (space : H.IsFunctionSpace I E ω M.carrier)
    {Γ Δ : SortContext ℒ} (a : FirstOrder.Env (native_l M) Γ Δ) {f b : H.Domain}
    (hf : H.mem f E) (hb : H.mem b E) (fr : Assigned_d M v a.freeVal f) (br : Assigned_d M v a.boundVal b)
    {s : SetSort} (t : FirstOrder.Term ℒ Γ Δ s) (x : H.Domain) :
    Var_d I g f b (v (GhSyntax.rest (term_encode pure_symbols_l t))) x ↔ x = (t.eval a).val := by
  match t with
  | .app c _ => exact nomatch c
  | .bvar j =>
    change Var_d I g f b (v (GhSyntax.rest (FirstOrder.NatPairing.pair 0 (FirstOrder.NatPairing.pair 0 j.index)))) x ↔
      x = (a.boundVal j).val
    rw [GhSyntax.rest_pair, var_slot_l Z D]
    simpa only [true_and, Nat.zero_ne_one, false_and, or_false] using
      (show H.PairMember I (v j.index) x b ↔ x = (a.boundVal j).val from
        ⟨fun h => ((space b).mp hb).1.2 _ _ _ h (br j), fun h => h ▸ br j⟩)
  | .fvar j =>
    change Var_d I g f b (v (GhSyntax.rest (FirstOrder.NatPairing.pair 0 (FirstOrder.NatPairing.pair 1 j.index)))) x ↔
      x = (a.freeVal j).val
    rw [GhSyntax.rest_pair, var_slot_l Z D]
    simpa only [true_and, Nat.one_ne_zero, false_and, false_or] using
      (show H.PairMember I (v j.index) x f ↔ x = (a.freeVal j).val from
        ⟨fun h => ((space f).mp hf).1.2 _ _ _ h (fr j), fun h => h ▸ fr j⟩)

end YesMetaZFC.SetTheory.Multiverse.GhTruth
