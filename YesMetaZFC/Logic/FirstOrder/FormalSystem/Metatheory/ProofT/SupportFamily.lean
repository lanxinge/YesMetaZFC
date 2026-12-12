import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.AxiomFamily
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SupportBasisTemplate

/-! # 单个闭模板生成的参数公理族

原公理以逐项存在量化给出，证书逐项携带依赖对。沿同一列排序归纳，
将这些存在量词与类型化的参数列对应，并保留原来的每层标签及终止叶。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportAssembly
open Nonlogical.BasicSetTheory SupportParameters NatPacket
set_option autoImplicit false
variable {s : SetContext}

private noncomputable def family : (ss : SetContext) →
    (Arguments signature [] s ss → SetSentence) → SetTheory
  | .nil, p => Theory.singleton (p .nil)
  | .set :: ss, p => fun φ => ∃ t : SetOpenTerm s, family ss (fun a => p (.cons t a)) φ

private theorem family_iff (ss : SetContext) (p : Arguments signature [] s ss → SetSentence)
    (φ : SetSentence) : family ss p φ ↔ ∃ a, p a = φ := by
  induction ss with
  | nil =>
    constructor
    · intro h
      exact ⟨.nil, Eq.symm h⟩
    · rintro ⟨a, h⟩
      cases a
      exact h.symm
  | cons r ss ih =>
    cases r
    constructor
    · rintro ⟨t, h⟩
      obtain ⟨a, e⟩ := (ih (fun a => p (.cons t a))).mp h
      exact ⟨.cons t a, e⟩
    · rintro ⟨a, h⟩
      cases a with
      | cons t a => exact ⟨t, (ih (fun a => p (.cons t a))).mpr ⟨a, h⟩⟩

private noncomputable def fields : (ss : SetContext) →
    (p : Arguments signature [] s ss → SetSentence) → Ax_code (family ss p)
  | .nil, p => .singleton (p .nil)
  | .set :: ss, p =>
    Ax_code.indexed (F := fun t : SetOpenTerm s => family ss (fun a => p (.cons t a)))
      (SyntaxDecode.term [] s) SyntaxEncode.term SyntaxEncode.term_roundtrip
      (fun t => fields ss (fun a => p (.cons t a)))

/-- 对全部输入比较解码结果，包括坏标签、不合法的项和多余的尾字段。 -/
private theorem fields_read (ss : SetContext) (p : Arguments signature [] s ss → SetSentence)
    (t : Tree) : (fields ss p).read t = (SyntaxParameters.terms s ss t).map p := by
  induction ss generalizing t with
  | nil =>
    rw [SyntaxParameters.terms.eq_def]
    cases t with
    | node k xs => cases k <;> cases xs <;> rfl
  | cons r ss ih =>
    cases r
    rw [SyntaxParameters.terms.eq_def]
    match t with
    | .node 0 [x,y] =>
      erw [fields, Ax_code.read_indexed]
      simp [ih, Function.comp_def]
      apply congrArg (Option.bind (SyntaxDecode.term [] s x))
      funext a
      cases SyntaxParameters.terms s ss y <;> rfl
    | .node 0 [] | .node 0 [_] | .node 0 (_ :: _ :: _ :: _) | .node (_+1) _ => rfl

noncomputable def separation (k : Kind) : SetTheory :=
  fun φ => ∃ s : SetContext, family (List.replicate k.arity SetSort.set)
    (fun a => sentence k ⟨s,a⟩) φ

theorem separation_iff (k : Kind) (φ : SetSentence) : parameterTheory k φ ↔ separation k φ := by
  unfold separation
  simp only [family_iff]
  exact ⟨fun ⟨⟨s,a⟩,e⟩ => ⟨s,a,e⟩, fun ⟨s,a,e⟩ => ⟨⟨s,a⟩,e⟩⟩

/-- 上下文外层和逐项内层共享同一个公理正文，有限基仅需它的全称闭包。 -/
noncomputable def parameter (k : Kind) : Ax (separation k) where
  raw := Ax_code.indexed (F := fun s => family (List.replicate k.arity SetSort.set)
    (fun a => sentence k ⟨s,a⟩)) SyntaxDecode.context SyntaxEncode.context SyntaxEncode.context_roundtrip
    (fun s => fields _ (fun a => sentence k ⟨s,a⟩))
  basis := (parameterBasis k).congr (separation_iff k)

theorem parameter_read (k : Kind) (t : Tree) :
    (parameter k).raw.read t = (SyntaxParameters.decode k.arity t).map (sentence k) := by
  match t with
  | .node 0 [x,y] =>
    dsimp only [parameter, SyntaxParameters.decode]
    erw [Ax_code.read_indexed]
    simp [fields_read, Function.comp_def]
    apply congrArg (Option.bind (SyntaxDecode.context x))
    funext s
    cases SyntaxParameters.terms s (List.replicate k.arity SetSort.set) y <;> rfl
  | .node 0 [] | .node 0 [_] | .node 0 (_ :: _ :: _ :: _) | .node (_+1) _ => rfl

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportAssembly
